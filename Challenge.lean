module

public import Mathlib

/-!
# Positive correlation of bond energies in the O(N) model: the statements

The O(N) model on a finite simple graph `G = (V, E)` with couplings `J : Sym2 V → ℝ`: spins `σ_x` on the unit sphere
`S^{N-1}` of `ℝ^N`, each with the rotation-invariant probability measure `omega N`, Gibbs weight
`exp (∑_{e ∈ E} J_e s_e)`, where `s_e = σ_x · σ_y` is the bond energy of the edge `e = {x, y}`. `gibbsCov N G J F H` is the
covariance of two observables under the Gibbs measure, and `G2pair N G J e f` says that `0 ≤ gibbsCov N G J s_e s_f`.

The statements below formalize results of the paper "Positive correlation of bond energies in the O(3) and O(4)
models" (version 5, doi:10.5281/zenodo.24652409) for finite simple graphs:

* `G2Kernel.cactus_thm_full`, `G2Kernel.cactus_strict_full` (Theorem 1.1): for every `N ≥ 2`, on every finite simple
  graph whose blocks are cycles or single edges, with couplings `J_e ≥ 0`, `Cov(s_e, s_f) ≥ 0` for any two distinct
  edges, with strict inequality for two edges of a common cycle whose couplings are all positive;
* `G2S3.thm12b` (Theorem 1.2(b)): at `N = 4`, on every finite simple graph with couplings `J_e ≥ 0`,
  `Cov(s_e, s_f) ≥ 0` for two distinct edges that share a vertex or form a 2-edge cut;
* `G2S3.thm37` (Theorem 3.7, at `N = 3`) and `G2S3.thm37_all` (its extension to every `N ≥ 2`): with couplings
  `J_e ≥ 0`, for a 2-edge cut `{e, f}`, the law of the common label is nonnegative, `Cov(s_e, s_f) ≥ 0`, and
  `Cov(s_e, s_f) > 0` when `J_e, J_f > 0` and some cycle through `e` and `f` has all its couplings positive;
* `G2S3.commonLaw_hasSum`: for every `N ≥ 2`, with couplings `J_e ≥ 0`, the law of the common label of a 2-edge cut
  sums to `1`;
* `G2S3.cor38_full` (Corollary 3.8, at `N = 3` and `N = 4`): at a vertex `v` of degree two with edges `e = vx`, `f = vy`
  and a path from `x` to `y` that avoids `v`, with couplings `J ≥ 0`, positive on `e`, `f` and the path, the law `qLabel` of the
  common label is a probability law that charges `0` and `1`, `Cov(s_e, s_f)` is the covariance under that law of the
  rates `r_c(J_e)`, `r_c(J_f)`, and `Cov(s_e, s_f) > 0`;
* `G2S3.qLabel_eq_commonLaw`: for every `N ≥ 2` and any couplings, at a vertex `v` of degree two with neighbours `x ≠ y`,
  `qLabel` is the law of the common label under the signed label weight `p` of Section 2.2, as in Lemma 2.4.

The definitions are copied verbatim from the modules that the solution uses, except that two of their docstrings are
shortened here; the docstrings of the statements are edited. The definitions come from `G2Kernel/Defs.lean`,
`G2Kernel/Chebyshev.lean`, `G2Kernel/Cactus.lean`, `G2S1/Zonal.lean`, `G2S1/Labels.lean`, `G2S1/Prop21.lean`,
`G2S0/BlocksA.lean`, `G2S3/CutGraph.lean`, `G2S3/CornerFact.lean`, `G2S3/Cor38.lean` and `G2S3/LawP.lean`. The statements
are copied from `G2S1/TopFull.lean`, `G2S3/Thm37.lean`, `G2S3/Cor38Pos.lean` and `G2S3/LawP.lean`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Real

namespace G2Kernel

/-- The ambient space `ℝ^N`. -/
abbrev Amb (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The unit sphere `S^{N-1} ⊂ ℝ^N`. -/
abbrev Sph (N : ℕ) := Metric.sphere (0 : Amb N) 1

/-- The rotation-invariant probability measure `ω` on `S^{N-1}`: the cone measure of Lebesgue
measure, divided by its total mass (paper, Section 1.1). -/
def omega (N : ℕ) : Measure (Sph N) :=
  (((volume : Measure (Amb N)).toSphere) Set.univ)⁻¹ • (volume : Measure (Amb N)).toSphere

/-- The scalar product `σ · τ` of two spins. -/
def dot {N : ℕ} (x y : Sph N) : ℝ := @inner ℝ (Amb N) _ (x : Amb N) (y : Amb N)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spin configurations `σ : V → S^{N-1}`. -/
abbrev Config (N : ℕ) (V : Type*) := V → Sph N

/-- The product measure `∏_x ω(dσ_x)`. -/
def freeMeasure (N : ℕ) (V : Type*) [Fintype V] : Measure (Config N V) :=
  Measure.pi (fun _ : V => omega N)

/-- The scalar product of the spins at two vertices, `σ_a · σ_b`. -/
def pairDot {N : ℕ} (a b : V) (σ : Config N V) : ℝ := dot (σ a) (σ b)

/-- The bond energy `s_e = σ_x · σ_y` of an edge `e = s(x, y)`. -/
def bond {N : ℕ} (e : Sym2 V) (σ : Config N V) : ℝ :=
  Sym2.lift ⟨fun x y => dot (σ x) (σ y), fun x y => by simp only [dot, real_inner_comm]⟩ e

/-- The exponent `∑_{e ∈ E} J_e s_e` of the Gibbs weight. -/
def energy {N : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ)
    (σ : Config N V) : ℝ :=
  ∑ e ∈ G.edgeFinset, J e * bond e σ

/-- The partition function `Z_{G,J}`. -/
def partition (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ) : ℝ :=
  ∫ σ, Real.exp (energy G J σ) ∂(freeMeasure N V)

/-- The Gibbs expectation of an observable. -/
def gibbsExp (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ)
    (F : Config N V → ℝ) : ℝ :=
  (∫ σ, F σ * Real.exp (energy G J σ) ∂(freeMeasure N V)) / partition N G J

/-- The Gibbs covariance `Cov_{G,J}(F, H)`. -/
def gibbsCov (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ)
    (F H : Config N V → ℝ) : ℝ :=
  gibbsExp N G J (fun σ => F σ * H σ) - gibbsExp N G J F * gibbsExp N G J H

/-- Ferromagnetic couplings: `J_e ≥ 0` on every edge. -/
def Ferro (G : SimpleGraph V) (J : Sym2 V → ℝ) : Prop := ∀ e ∈ G.edgeSet, 0 ≤ J e

/-- The predicate of display (1) for a pair of edges. -/
def G2pair (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ)
    (e f : Sym2 V) : Prop :=
  0 ≤ gibbsCov N G J (bond e) (bond f)

/-! ### The paper's concrete data (moved here from `G2S0.KData` for the Palomar release) -/

/-- the paper's coefficient, verbatim (Section 2.1, after display (3)):
k_ℓ(J) = Γ(N/2) Σ_{m ≥ 0} (J/2)^{ℓ+2m} / (m! Γ(ℓ+m+N/2)) -/
def kConc (N : ℕ) (l : ℕ) (J : ℝ) : ℝ :=
  Real.Gamma ((N : ℝ) / 2) *
    ∑' m : ℕ, (J / 2) ^ (l + 2 * m) / ((m.factorial : ℝ) * Real.Gamma ((l : ℝ) + m + (N : ℝ) / 2))

/-- d_ℓ = dim H_ℓ, the dimension of the spherical harmonics of degree ℓ on S^{N-1}:
C(ℓ + N - 1, ℓ) - C(ℓ + N - 3, ℓ - 2), the second term only for ℓ ≥ 2 -/
def dConc (N : ℕ) (l : ℕ) : ℝ :=
  (Nat.choose (l + N - 1) l : ℝ) - (if 2 ≤ l then (Nat.choose (l + N - 3) (l - 2) : ℝ) else 0)

/-- C̃_ℓ: C̃_0 = 1, C̃_1(t) = t, and the normalized three-term recurrence of C^λ_ℓ with 2λ = N - 2,
C̃_{n+1}(t) = ((2n + N - 2) t C̃_n(t) - n C̃_{n-1}(t)) / (n + N - 2) for n ≥ 1 (N = 2: the Chebyshev polynomial T_ℓ) -/
def CConc (N : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n + 2, t => ((2 * ((n : ℝ) + 1) + ((N : ℝ) - 2)) * t * CConc N (n + 1) t - ((n : ℝ) + 1) * CConc N n t) /
      (((n : ℝ) + 1) + ((N : ℝ) - 2))

end G2Kernel

end

namespace G2Kernel

/-- Covariance of `f` and `g` under the weight `p` on ℕ. -/
noncomputable def covW (p f g : ℕ → ℝ) : ℝ :=
  (∑' n, p n * (f n * g n)) - (∑' n, p n * f n) * (∑' n, p n * g n)

end G2Kernel

noncomputable section

namespace G2Kernel

/-- A block of a cactus: a single edge, or the cycle through `φ 0, φ 1, …, φ (n - 1)`. -/
inductive CactusBlock (α : Type*) where
  | edge (e : Sym2 α)
  | cycle (n : ℕ) (φ : Fin n → α)

variable {V : Type*}

namespace CactusBlock

/-- The edges of a block: `{e}`, or the images under `φ` of the edges of the cycle graph `C_n`. -/
def edges : CactusBlock V → Set (Sym2 V)
  | edge e => {e}
  | cycle n φ => Sym2.map φ '' (SimpleGraph.cycleGraph n).edgeSet

end CactusBlock

end G2Kernel

end

noncomputable section
open Real Finset MeasureTheory

namespace G2Kernel

/-- Π_ℓ(σ, τ) = d_ℓ C̃_ℓ(σ · τ) -/
def zonal (N l : ℕ) (x y : Sph N) : ℝ := dConc N l * CConc N l (dot x y)

end G2Kernel

end

noncomputable section
open Real Finset MeasureTheory

namespace G2Kernel

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in

/-- W(ℓ) = ∫ ∏_{xy ∈ E} Π_{ℓ_xy}(σ_x, σ_y) ∏_x ω(dσ_x) -/
def labelWeight (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : G.edgeFinset → ℕ) : ℝ :=
  ∫ σ, ∏ e : G.edgeFinset, (dConc N (ℓ e) * CConc N (ℓ e) (bond (e : Sym2 V) σ)) ∂(freeMeasure N V)

end G2Kernel

end

noncomputable section
open Real Finset MeasureTheory Filter Topology

namespace G2Kernel

variable {V : Type} [Fintype V] [DecidableEq V]

/-- the signed label weight p(ℓ) = W(ℓ) ∏_e k_{ℓ_e}(J_e) / Z_{G,J} -/
def labelLaw (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ) (ℓ : G.edgeFinset → ℕ) : ℝ :=
  labelWeight N G ℓ * (∏ e : G.edgeFinset, kConc N (ℓ e) (J e)) / partition N G J

/-- r_ℓ(J) = ∂_J log k_ℓ(J) -/
def rRate (N l : ℕ) (J : ℝ) : ℝ := deriv (kConc N l) J / kConc N l J

end G2Kernel

end

namespace G2Kernel

open SimpleGraph Fin.NatCast

variable {V : Type*}

/-- the vertices that carry an edge of H -/
def vsupp (H : SimpleGraph V) : Set V := {x | ∃ y, H.Adj x y}

/-- H with the vertex v deleted -/
def delV (H : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => H.irrefl h.1⟩

/-- connected (on its vertices) and without a cut vertex -/
def ConnNoCut (H : SimpleGraph V) : Prop :=
  (∀ x ∈ vsupp H, ∀ y ∈ vsupp H, H.Reachable x y) ∧
  (∀ v, ∀ x ∈ vsupp H, ∀ y ∈ vsupp H, x ≠ v → y ≠ v → (delV H v).Reachable x y)

/-- a block of G: a maximal subgraph with an edge that is connected and has no cut vertex -/
def IsBlock (G B : SimpleGraph V) : Prop :=
  B ≤ G ∧ (∃ x y, B.Adj x y) ∧ ConnNoCut B ∧ ∀ B' : SimpleGraph V, B ≤ B' → B' ≤ G → ConnNoCut B' → B' = B

/-- B is a cycle: the image of C_n, n ≥ 3, under an injective map -/
def IsCycleSG (B : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (φ : Fin n → V), 3 ≤ n ∧ Function.Injective φ ∧
    ∀ x y, B.Adj x y ↔ ∃ a b, (SimpleGraph.cycleGraph n).Adj a b ∧ x = φ a ∧ y = φ b

/-- B is a single edge -/
def IsEdgeSG (B : SimpleGraph V) : Prop := ∃ u w, u ≠ w ∧ ∀ x y, B.Adj x y ↔ s(x, y) = s(u, w)

/-- the hypothesis of Theorem 1.1: every block of G is a cycle or a single edge -/
def BlocksCycleOrEdge (G : SimpleGraph V) : Prop := ∀ B, IsBlock G B → IsCycleSG B ∨ IsEdgeSG B

end G2Kernel

namespace G2S3

open SimpleGraph

/-- **2-edge cut**, in the paper's equivalent form (the definition before Theorem 1.2) -/
def IsTwoEdgeCut {V : Type*} (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧ (∃ a ∈ e, ∃ b ∈ f, G.Reachable a b) ∧ ¬ G.IsBridge e ∧ ¬ G.IsBridge f ∧
    ∃ u v, (∃ a ∈ e, G.Reachable a u) ∧ G.Reachable u v ∧ ¬ (G.deleteEdges {e, f}).Reachable u v

end G2S3

noncomputable section
open MeasureTheory Real

namespace G2S3

open G2Kernel

section Corner

variable {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- the weight of the common label: u_c = ∫ Π_c(σ_x, σ_y) e^{H}, H the energy with J_e = J_f = 0 -/
def uCorner (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ) (e f : Sym2 V) (x y : V) (c : ℕ) : ℝ :=
  ∫ σ, zonal N c (σ x) (σ y) * Real.exp (energy G (Function.update (Function.update J e 0) f 0) σ) ∂(freeMeasure N V)

end Corner

end G2S3

end

noncomputable section
open MeasureTheory Real

namespace G2S3

open G2Kernel

section Cor

variable {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- the weight `u_c k_c(J_e) k_c(J_f) / Z` of the label `c` at the edges `e = vx` and `f = vy`; it is the law of their
common label when `v` has degree two with neighbours `x ≠ y` (`qLabel_eq_commonLaw`) -/
def qLabel (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ) (v x y : V) (c : ℕ) : ℝ :=
  uCorner N G J s(v, x) s(v, y) x y c * kConc N c (J s(v, x)) * kConc N c (J s(v, y)) / partition N G J

end Cor

end G2S3

end

noncomputable section
open MeasureTheory Real

namespace G2S3

open G2Kernel

section LawP

variable {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- the law of the common label c = ℓ_e = ℓ_f under p (Lemma 2.4) -/
def commonLaw (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ) (e f : G.edgeFinset) (c : ℕ) : ℝ :=
  ∑' ℓ : G.edgeFinset → ℕ, if ℓ e = c ∧ ℓ f = c then labelLaw N G J ℓ else 0

/-- For `N ≥ 2` and any couplings, at a vertex `v` of degree two with neighbours `x ≠ y`, `qLabel` equals `commonLaw`,
the law of the common label under the signed label weight `p` (Section 2.2, as in Lemma 2.4). -/
theorem qLabel_eq_commonLaw (hN : 2 ≤ N) (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ) {v x y : V}
    (hnb : G.neighborFinset v = {x, y}) (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y) (c : ℕ) :
    qLabel N G J v x y c
      = commonLaw N G J ⟨s(v, x), G.mem_edgeFinset.mpr hvx⟩ ⟨s(v, y), G.mem_edgeFinset.mpr hvy⟩ c := by
  sorry

end LawP

end G2S3

end

noncomputable section

namespace G2Kernel

/-- **Theorem 1.1** (nonstrict part): for N ≥ 2, on every finite simple graph whose blocks are cycles or single
edges, with couplings J_e ≥ 0, any two distinct edges have Cov(s_e, s_f) ≥ 0. -/
theorem cactus_thm_full (N : ℕ) (hN : 2 ≤ N) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], BlocksCycleOrEdge G →
      ∀ J : Sym2 V → ℝ, Ferro G J → ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → G2pair N G J e f := by
  sorry

/-- **Theorem 1.1** (strict part): for N ≥ 2, on every finite simple graph whose blocks are cycles or single
edges, with couplings J_e ≥ 0, two distinct edges of a common cycle whose couplings are all positive have
Cov(s_e, s_f) > 0. -/
theorem cactus_strict_full (N : ℕ) (hN : 2 ≤ N) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], BlocksCycleOrEdge G →
      ∀ J : Sym2 V → ℝ, Ferro G J →
      ∀ (n : ℕ) (φ : Fin n → V), 3 ≤ n → Function.Injective φ →
        (∀ a b, (SimpleGraph.cycleGraph n).Adj a b → G.Adj (φ a) (φ b)) →
        (∀ g ∈ (CactusBlock.cycle n φ).edges, 0 < J g) →
        ∀ e ∈ (CactusBlock.cycle n φ).edges, ∀ f ∈ (CactusBlock.cycle n φ).edges, e ≠ f →
          0 < gibbsCov N G J (bond e) (bond f) := by
  sorry

end G2Kernel

open MeasureTheory Real

namespace G2S3

open G2Kernel

/-- For `N ≥ 2` and couplings `J_e ≥ 0`, the law of the common label at a 2-edge cut sums to `1`. -/
theorem commonLaw_hasSum {N : ℕ} {V : Type} [Fintype V] [DecidableEq V] (hN : 2 ≤ N) (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : Sym2 V → ℝ) (hJ : Ferro G J) (e f : G.edgeFinset)
    (hcut : IsTwoEdgeCut G (e : Sym2 V) (f : Sym2 V)) : HasSum (commonLaw N G J e f) 1 := by
  sorry

/-- **Theorem 3.7, every N ≥ 2** -/
theorem thm37_all {N : ℕ} {V : Type} [Fintype V] [DecidableEq V] (hN : 2 ≤ N) (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : Sym2 V → ℝ) (hJ : Ferro G J) (e f : G.edgeFinset)
    (hcut : IsTwoEdgeCut G (e : Sym2 V) (f : Sym2 V)) :
    (∀ c, 0 ≤ commonLaw N G J e f c) ∧ 0 ≤ gibbsCov N G J (bond (e : Sym2 V)) (bond (f : Sym2 V)) ∧
      (0 < J e → 0 < J f → (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (e : Sym2 V) ∈ c.edges ∧ (f : Sym2 V) ∈ c.edges ∧
          ∀ g ∈ c.edges, 0 < J g) → 0 < gibbsCov N G J (bond (e : Sym2 V)) (bond (f : Sym2 V))) := by
  sorry

/-- **Theorem 3.7**: N = 3 -/
theorem thm37 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ)
    (hJ : Ferro G J) (e f : G.edgeFinset) (hcut : IsTwoEdgeCut G (e : Sym2 V) (f : Sym2 V)) :
    (∀ c, 0 ≤ commonLaw 3 G J e f c) ∧ 0 ≤ gibbsCov 3 G J (bond (e : Sym2 V)) (bond (f : Sym2 V)) ∧
      (0 < J e → 0 < J f → (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (e : Sym2 V) ∈ c.edges ∧ (f : Sym2 V) ∈ c.edges ∧
          ∀ g ∈ c.edges, 0 < J g) → 0 < gibbsCov 3 G J (bond (e : Sym2 V)) (bond (f : Sym2 V))) := by
  sorry

/-- **Theorem 1.2(b)**: N = 4, every finite simple graph -/
theorem thm12b {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (J : Sym2 V → ℝ)
    (hJ : Ferro G J) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    ((∃ v, v ∈ e ∧ v ∈ f) ∨ IsTwoEdgeCut G e f) → 0 ≤ gibbsCov 4 G J (bond e) (bond f) := by
  sorry

/-- **Corollary 3.8** (N = 3 or N = 4) -/
theorem cor38_full {N : ℕ} {V : Type} [Fintype V] [DecidableEq V] (hN : N = 3 ∨ N = 4) (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : Sym2 V → ℝ) (hJ : Ferro G J) {v x y : V} (hnb : G.neighborFinset v = {x, y})
    (hxy : x ≠ y) (hJe : 0 < J s(v, x)) (hJf : 0 < J s(v, y)) (p : G.Walk x y) (hp : p.IsPath)
    (hv : v ∉ p.support) (hpos : ∀ g ∈ p.edges, 0 < J g) :
    (∀ c, 0 ≤ qLabel N G J v x y c) ∧ HasSum (qLabel N G J v x y) 1 ∧
      0 < qLabel N G J v x y 0 ∧ 0 < qLabel N G J v x y 1 ∧
      gibbsCov N G J (bond s(v, x)) (bond s(v, y))
        = covW (qLabel N G J v x y) (fun c => rRate N c (J s(v, x))) (fun c => rRate N c (J s(v, y))) ∧
      0 < gibbsCov N G J (bond s(v, x)) (bond s(v, y)) := by
  sorry

end G2S3

end
