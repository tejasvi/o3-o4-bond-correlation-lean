# Positive correlation of bond energies in the O(N) model on finite simple graphs, in Lean

This repository is a Lean 4 and Mathlib proof, for finite simple graphs, of Theorems 1.1, 1.2(b) and 3.7 and of
Corollary 3.8 of the paper *Positive correlation of bond energies in the O(3) and O(4) models*, version 5
([doi:10.5281/zenodo.24652409](https://doi.org/10.5281/zenodo.24652409); concept DOI of all versions
[10.5281/zenodo.24410343](https://doi.org/10.5281/zenodo.24410343)). Version 5 keeps the numbering of version 4, which
version 3 of the paper's software record cites.

The O(N) model on a finite graph `G = (V, E)` with couplings `J_e ≥ 0` is the probability measure
`Z⁻¹ exp(∑_{xy ∈ E} J_xy σ_x · σ_y) ∏_x ω(dσ_x)` on configurations `σ : V → S^{N−1}`, where `ω` is the
rotation-invariant probability measure on the unit sphere of `ℝ^N`. The bond energy of an edge `e = xy` is
`s_e = σ_x · σ_y`. The paper asks whether `Cov(σ_a · σ_b, σ_c · σ_d) ≥ 0` for all vertices `a, b, c, d` (a form of
Griffiths' second inequality for scalar products of spins); for a fixed graph it states its results as
`Cov(s_e, s_f) ≥ 0` for pairs of distinct edges `e`, `f`. The inequality holds for `N = 1` by Griffiths' theorem and for
`N = 2` by Ginibre's; for `N ≥ 3` it is a well-known open problem (the paper cites, among others, Problem 5C of Simon's
*Fifteen problems in mathematical physics*). The compared theorems are:

- **Theorem 1.1** (`G2Kernel.cactus_thm_full`, `G2Kernel.cactus_strict_full`). Let `N ≥ 2` and let every block of `G`
  be a cycle or a single edge. Then `Cov(s_e, s_f) ≥ 0` for every pair of distinct edges and all couplings `J ≥ 0`, and
  the inequality is strict when `e` and `f` lie on a common cycle whose couplings are all positive.
- **Theorem 1.2(b)** (`G2S3.thm12b`). Let `N = 4` and `J ≥ 0`. On every finite simple graph, `Cov(s_e, s_f) ≥ 0`
  whenever the distinct edges `e` and `f` share a vertex, and whenever `{e, f}` is a 2-edge cut.
- **Theorem 3.7** (`G2S3.thm37` at `N = 3`, as in the paper, and the extension `G2S3.thm37_all` to every `N ≥ 2`).
  Let `J ≥ 0` and let `{e, f}` be a 2-edge cut. Then the law of the common label (Lemma 2.4 of the paper) is
  nonnegative and `Cov(s_e, s_f) ≥ 0`; if `J_e, J_f > 0` and `e`, `f` lie on a cycle whose couplings are all positive,
  then `Cov(s_e, s_f) > 0`. The compared theorem `G2S3.commonLaw_hasSum` adds that for every `N ≥ 2` and `J ≥ 0` this law
  sums to `1`.
- **Corollary 3.8** (`G2S3.cor38_full`). Let `v` be a vertex of degree two with edges `e = vx` and `f = vy`, let all
  couplings be `≥ 0` with `J_e, J_f > 0`, and suppose that `G − v` contains a path from `x` to `y` with positive
  couplings. Then, at `N = 3` and at `N = 4`, the law `q` of the common label of `e` and `f` is a probability law that
  charges the labels `0` and `1`, and `Cov(s_e, s_f) = Cov_q(r_c(J_e), r_c(J_f)) > 0`. In Lean the law is `qLabel`,
  defined from the factorization weights of the common label. The compared theorem `G2S3.qLabel_eq_commonLaw` shows that
  for every `N ≥ 2` and any couplings, at a vertex `v` of degree two with neighbours `x ≠ y`, `qLabel` equals the law
  `commonLaw` of the common label under the signed label weight `p` of Section 2.2 of the paper.

The statements use Mathlib's `SimpleGraph`, so they cover finite simple graphs. The paper's graphs may have parallel
edges, and its Section 3.3 reduces such graphs to simple graphs; this reduction is not formalized (the paper itself
states Theorem 3.7 and Corollary 3.8 for simple graphs). Apart from the restriction to
simple graphs, the statements carry no hypotheses beyond those of the paper's theorems, and Lean's kernel checks the proofs, which use only Lean's three
standard axioms. The paper is a preprint and has not been peer reviewed. The Lean proofs were written with the help of
generative AI tools (publicly available models). The author is responsible for the statements in `Challenge.lean` and
for their correspondence with the paper.

## Main statements

`Challenge.lean` copies the definitions that the statements use (verbatim, except that two of the definitions' docstrings
are edited: `IsTwoEdgeCut` and `commonLaw` lose line numbers of the paper's TeX source, and the first instead names the
definition before Theorem 1.2) and states the eight theorems with `sorry`; the docstrings of the statements are edited. `Solution.lean`
imports the proofs of the eight theorems, and `comparator.json` lists the theorems.

| Lean | paper | file |
|---|---|---|
| `G2Kernel.cactus_thm_full` | Theorem 1.1, `Cov ≥ 0` | `G2S1/TopFull.lean` |
| `G2Kernel.cactus_strict_full` | Theorem 1.1, the strict inequality | `G2S1/TopFull.lean` |
| `G2S3.thm12b` | Theorem 1.2(b) | `G2S3/Thm37.lean` |
| `G2S3.thm37` | Theorem 3.7 (`N = 3`) | `G2S3/Thm37.lean` |
| `G2S3.thm37_all` | Theorem 3.7, extended to every `N ≥ 2` | `G2S3/Thm37.lean` |
| `G2S3.commonLaw_hasSum` | the law of the common label at a 2-edge cut sums to `1` | `G2S3/Thm37.lean` |
| `G2S3.cor38_full` | Corollary 3.8 | `G2S3/Cor38Pos.lean` |
| `G2S3.qLabel_eq_commonLaw` | the law in Corollary 3.8 is the law of the common label | `G2S3/LawP.lean` |

The main definitions (all in `Challenge.lean`, copied from the modules named there):

- `omega N`, the rotation-invariant probability measure on `S^{N−1}`: Lebesgue measure's cone measure on the sphere,
  divided by its total mass; `freeMeasure N V`, the product measure on configurations `V → S^{N−1}`;
- `bond e σ = σ_x · σ_y` for `e = s(x, y)`, `energy G J σ = ∑_{e ∈ E} J_e s_e`, the partition function `partition`, the
  Gibbs expectation `gibbsExp` and covariance `gibbsCov`, `G2pair N G J e f := 0 ≤ gibbsCov N G J (bond e) (bond f)`,
  and `Ferro G J`, `J_e ≥ 0` on every edge;
- `BlocksCycleOrEdge G`: every block of `G` is a cycle or a single edge (a block is a maximal subgraph that has an edge,
  is connected and has no cut vertex); `CactusBlock.cycle n φ`, the cycle through `φ 0, …, φ (n − 1)`, with its edges;
- `IsTwoEdgeCut G e f`, the paper's equivalent form of a 2-edge cut: `e` and `f` are distinct edges of one component,
  neither is a bridge, and removing both disconnects that component;
- the paper's data `kConc N ℓ J = k_ℓ(J)`, `dConc N ℓ = d_ℓ` and `CConc N ℓ = C̃_ℓ` (Section 2.1), the zonal function
  `zonal`, the weight `labelWeight` = `W(ℓ)` of a labelling and the signed label weight `labelLaw` = `p(ℓ)` of
  Section 2.2, the law `commonLaw` of the common label, the factorization weights `uCorner` and their law `qLabel`, the
  rate `rRate N ℓ J = ∂_J log k_ℓ(J)` and the covariance `covW` of two functions under a weight on `ℕ`.

## Proof outline

The proofs follow Sections 2 and 3 of the paper. The expansion of every edge's Gibbs weight in zonal spherical
harmonics,
`e^{J σ·σ'} = ∑_ℓ k_ℓ(J) Π_ℓ(σ, σ')` with `Π_ℓ(σ, σ') = d_ℓ C̃_ℓ(σ · σ')` (display (3)), writes the partition function as
a sum over labellings of the edges, and when `J_e, J_f > 0`, `Cov(s_e, s_f)` is a covariance of the rates
`r_ℓ = ∂_J log k_ℓ` under the label weight (Proposition 2.1); for `J > 0` the rates are strictly increasing in `ℓ`
(Lemma 2.2). On a cycle all labels are equal, the law of the common label is a probability law, and Chebyshev's sum
inequality gives `Cov ≥ 0`; Lemma 2.3 reduces a graph whose blocks are cycles or edges to its blocks (Theorem 1.1). At a
2-edge cut the label weight vanishes unless the two labels agree, and the covariance is a covariance under the law of
the common label (Lemma 2.4). For Theorem 3.7 and Corollary 3.8 the formalization proves that this law is nonnegative
for every `N ≥ 2` by integrating out vertices one at a time (`G2S3/GramElim.lean`, `G2S3/GramExp.lean`), in place of
the paper's route through Lemma 3.5 and Proposition 3.6 at `N = 3` and through Lemma 4.1 at `N = 4`; so Theorem 3.7 is
also proved for every `N ≥ 2`. For two edges with a common vertex, Theorem 3.2 applies Dunlop's correlation
inequalities after conditioning on that vertex; `G2S3/Dunlop.lean` proves this two-edge case of Theorem 3.2 at `N = 3` and `N = 4`, and at `N = 4`
Theorem 3.2 gives, with the 2-edge-cut part, Theorem 1.2(b). The formalization also proves the analytic facts that these steps
use: the rotation invariance of `ω` (`G2S0/SphereIso.lean`), the expansion (3) with the projection identity (2)
(`G2S1/Expand.lean`), the positivity and regularity of `k_ℓ` (`G2S0/KData.lean`), Lemma 2.2 (`G2S2/Ratio.lean`, through
a Wronskian identity in place of the paper's bounds on ratios of Bessel functions), and the partition function of a
cycle (`G2S1/CycleZ.lean`).

## Trust base

Lean's kernel, Lean 4 `v4.35.0-rc3` and Mathlib at commit `c55e6e786f49471c72fbddbec5415808896aec1e` (see
`lean-toolchain` and `lake-manifest.json`); the definitions and statements in `Challenge.lean`; and the comparator's check that the
solution's statements and definitions are the same. The only `sorry` terms are the proofs
of the eight theorems in `Challenge.lean`, and no Lean file of the repository declares an `axiom` or uses `native_decide` or
`implemented_by` outside comments. `Axioms.lean` prints the axioms of the eight theorems.

## Building

```sh
lake exe cache get     # Mathlib's prebuilt files
lake build             # about 2 minutes on 16 CPUs once Mathlib is in place
lake env lean Axioms.lean
```

Each of the eight theorems depends on `propext`, `Classical.choice` and `Quot.sound` only. In a build of the project's 80 modules from
scratch on 16 CPUs, with Mathlib's prebuilt files in place (2 min 11 s), the largest process used 3.2 GB, and all processes of the build together peaked at about
7.0 GB (summed proportional set sizes, which count shared pages once and were sampled every 2 seconds).

## Comparator

`lake comparator` (with `comparator.json`) builds and exports `Challenge` and `Solution`. It checks
that the statements and the definitions that they use are identical and that only the permitted axioms occur, and it
replays the Solution export through nanoda and Lean's kernel. On 16 CPUs, with the project's modules already built,
`lake comparator` printed "Your solution is okay!" after 3 min 12 s. With `--paranoid` it also ran Lean's paranoid kernel,
lean4lean, con-leche and con-ron, and every checker accepted the export (6 min 50 s).

## Negative controls

`lake comparator` rejects a Solution whose imported proof of `cactus_thm_full` in `G2S1/TopFull.lean` is replaced by
`sorry` ("Illegal axiom detected: 'sorryAx'"), a Challenge in which `thm12b` states the inequality at `N = 3` instead of
`N = 4` ("Challenge and solution theorem statement do not match: 'G2S3.thm12b'"), and a Challenge whose copy of `Ferro`
reads `0 < J e` instead of `0 ≤ J e` ("Const does not match between challenge and target 'G2Kernel.Ferro'").

## Provenance

This repository is derived from the Lean sources in version 3 of the paper's software record
([doi:10.5281/zenodo.24641019](https://doi.org/10.5281/zenodo.24641019), archive `release_N.tar.gz`): the 80 modules
that the compared theorems import, from the trees `lean/G2Kernel_Lb_p13` (modules `G2Kernel.*`), `lean/StripIII_v2`
(`StripIII.*`), `leanfull/s0` (`G2S0.*`), `leanfull/s1` (`G2S1.*`, `G2S2.*`) and `leanfull/s3` (`G2S3.*`), with the modules placed in
one Lake project under their module names. The record's other modules, which these theorems do not import, are left out.
The import closure also contains, uncompared, modules of the record's conditional deductions for Theorem 1.4(ii) and
Theorem 6.34 from named hypotheses (among them `G2Kernel/Assembly.lean`, `G2Kernel/Strip300.lean` and the modules
`StripIII.*`), because modules that the compared theorems use import them. Theorem 1.4 is not stated here; its part
(ii) is formalized in full in the separate record
[doi:10.5281/zenodo.24641021](https://doi.org/10.5281/zenodo.24641021), with 599 checks evaluated by `native_decide`,
each of which enters that proof as an axiom.
Some comments in the sources cite version 1 of the paper
([doi:10.5281/zenodo.24410344](https://doi.org/10.5281/zenodo.24410344)).

For the Palomar registry:

- every source file was ported to Lean's module system: each file starts with a `module` header after its leading comment,
  imports modules with `public import` and opens an `@[expose] public section`;
- the definitions `kConc`, `dConc` and `CConc` were moved from `G2S0/KData.lean` to `G2Kernel/Defs.lean`, after
  `G2pair` (so that `Challenge.lean` can repeat them in the same order as the modules that the solution imports), with
  unchanged bodies; in the docstring of `kConc` "the line after display (3)" became "after display (3)", a heading
  comment marks the moved definitions, and the header comments of the two files were updated;
- the docstrings of `qLabel` (`G2S3/Cor38.lean`) and `commonLaw_hasSum` (`G2S3/Thm37.lean`) were corrected;
- nothing else in the proofs changed; the other header comments of the record's sources are kept as they are,
  including stale remarks such as "Not compiled yet";
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Challenge.lean`, `Solution.lean`, `comparator.json`,
  `Axioms.lean`, `formalization.yaml`, `CITATION.cff`, `.gitignore`, `.github/workflows/palomar-preflight.yml` and this
  README were written or generated for this repository, and `LICENSE` is the software record's `LICENSE` file (the
  Apache License 2.0, under which the record places its code and Lean files; its texts are under CC BY 4.0 in
  `LICENSE-TEXT`, and none of them is included here).

## Citation and licence

Please cite the paper (T. S. Tomar, *Positive correlation of bond energies in the O(3) and O(4) models*, Zenodo,
[doi:10.5281/zenodo.24410343](https://doi.org/10.5281/zenodo.24410343)). The repository is licensed under the Apache
License 2.0 (`LICENSE`), the licence of the software record.
