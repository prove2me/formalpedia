-- Prove2me | Definitions.hex_9f.hex_c4.Def_RPLib_FX_Lisse2D_017
-- name    : RPLib_FX_Lisse2D_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:50:05.548708+00:00
-- url     : https://prove2.me/theorems/9fc43dd8-d33c-55e6-8eca-66dd92f74273
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 017
-- statement:
--   File 017 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
--   * `S4.Def_RP_CoreA_Basis`: S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group
--   * `S4.Def_RP_CoreA_Grow`: S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`
--   * `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
--   * `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_JacSymA_C`: S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
--   * `S4.Def_RP_JacLaw_LinAlg`: S4-JacLaw, file O3: linear algebra for the negation step
--   * `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
--   * `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
--   * `S4.Def_RP_JacLaw_Sep`: S4-JacLaw, file O9 (part Sep): Lagrange elements, separating elements, reduced quotients
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
--   * `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
--   * `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
--   * `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
--   * `S4.Def_RP_JacAlg_Defs`: Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)
--   * `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
--   * `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
--   * `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
--   * `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
--   * `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
--   * `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
--   * `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
--   * `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
--   * `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
--   * `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
--   * `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
--   * `S4.Def_RP_IntersectB_Add`: S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)
--   * `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
--   * `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
--   * `S4.Def_RP_JacDivisors_F`: S4-JacDivisors F (O8: finite free resolutions)
--   * `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
--   * `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
--   * `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
--   * `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
--   * `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
--   * `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_Sep`: S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity
--   * `S4.Def_RP_IsogDegB_DomB`: S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)
--   * `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Alg`: Unit S4-ThetaCube, file Alg: pure algebra for numerical classes (obligation T6, algebra part)
--   * `S4.Def_RP_JacSymB_Coord`: S4-JacSymB, file D: a coordinate that is étale at finitely many points
--   * `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
--   * `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
--   * `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_CdOne_C1`: S4-PD (3)(iii), part C: the field `E₀` generated by the constants is C1 (Tsen)
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
--   * `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
--   * `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
--   * `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
--   * `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_Cone_E4SRes`: S4-PD E4S, part 2: the residue map on the top term of the cone
--   * `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
--   * `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
--   * `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
--   * `S4.Def_RP_Cone_ResCard`: S4-PD (4), E4B part 3a: residue field cardinalities at a level
--   * `S4.Def_RP_Cone_ResStab`: S4-PD E4S arithmetic ResA, part 1: stabilisers in `π₁^geo` and Kummer characters under conjugation
--   * `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
--   * `S4.Def_RP_EtLpsi_BrPt`: S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point
--   * `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
--   * `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
--   * `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--   * `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
--   * `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
--   * `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_GOS_B_Shf`: S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)
--   * `S4.Def_RP_GOS_B_Lvl`: S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)
--   * `S4.Def_RP_GOS_B_Fer`: S4-GOS-B, part Fer: Fermat congruence for characters over `𝔽_l`
--   * `S4.Def_RP_GOS_B_Bij`: S4-GOS-B, part Bij: the Frobenius of the perfect complex is bijective
--   * `S4.Def_RP_GOS_C_B1a`: S4-GOS-C, part B1a: idempotents of `End(Y)[C]` and traces on projective modules (abelian `C`)
--   * `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
--   * `S4.Def_RP_LisseDuality_Exact`: S4-CurveDuality O7b: exactness of `H¹_c` and `H¹` in the coefficients, and the dévissage chase
--   * `S4.Def_RP_EtOrth_LConst`: S4-EtOrth, part 7: `L_psi` of a constant on `A^1_K`
--   * `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_9b.hex_ee.Def_RPLib_FX_Lisse2D_014
import Definitions.hex_db.hex_ba.Def_RPLib_FX_Lisse2D_015

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 017

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
* `S4.Def_RP_CoreA_Basis`: S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group
* `S4.Def_RP_CoreA_Grow`: S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`
* `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
* `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_JacSymA_C`: S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
* `S4.Def_RP_JacLaw_LinAlg`: S4-JacLaw, file O3: linear algebra for the negation step
* `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
* `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
* `S4.Def_RP_JacLaw_Sep`: S4-JacLaw, file O9 (part Sep): Lagrange elements, separating elements, reduced quotients
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
* `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
* `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
* `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
* `S4.Def_RP_JacAlg_Defs`: Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)
* `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
* `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
* `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
* `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
* `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
* `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
* `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
* `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
* `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
* `S4.Def_RP_IntersectB_Add`: S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)
* `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
* `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
* `S4.Def_RP_JacDivisors_F`: S4-JacDivisors F (O8: finite free resolutions)
* `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
* `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
* `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
* `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
* `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
* `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_Sep`: S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity
* `S4.Def_RP_IsogDegB_DomB`: S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)
* `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Alg`: Unit S4-ThetaCube, file Alg: pure algebra for numerical classes (obligation T6, algebra part)
* `S4.Def_RP_JacSymB_Coord`: S4-JacSymB, file D: a coordinate that is étale at finitely many points
* `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
* `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
* `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_CdOne_C1`: S4-PD (3)(iii), part C: the field `E₀` generated by the constants is C1 (Tsen)
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
* `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
* `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
* `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
* `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_Cone_E4SRes`: S4-PD E4S, part 2: the residue map on the top term of the cone
* `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
* `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
* `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
* `S4.Def_RP_Cone_ResCard`: S4-PD (4), E4B part 3a: residue field cardinalities at a level
* `S4.Def_RP_Cone_ResStab`: S4-PD E4S arithmetic ResA, part 1: stabilisers in `π₁^geo` and Kummer characters under conjugation
* `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
* `S4.Def_RP_EtLpsi_BrPt`: S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point
* `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
* `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
* `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
* `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
* `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
* `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_GOS_B_Shf`: S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)
* `S4.Def_RP_GOS_B_Lvl`: S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)
* `S4.Def_RP_GOS_B_Fer`: S4-GOS-B, part Fer: Fermat congruence for characters over `𝔽_l`
* `S4.Def_RP_GOS_B_Bij`: S4-GOS-B, part Bij: the Frobenius of the perfect complex is bijective
* `S4.Def_RP_GOS_C_B1a`: S4-GOS-C, part B1a: idempotents of `End(Y)[C]` and traces on projective modules (abelian `C`)
* `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
* `S4.Def_RP_LisseDuality_Exact`: S4-CurveDuality O7b: exactness of `H¹_c` and `H¹` in the coefficients, and the dévissage chase
* `S4.Def_RP_EtOrth_LConst`: S4-EtOrth, part 7: `L_psi` of a constant on `A^1_K`
* `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
-/

set_option autoImplicit false

-- ===== S3.Places_A =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs -/

section CardQuot

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

theorem mem_Oinf_iff' {f : RatFunc Fq} (hf : f ≠ 0) : f ∈ Oinf Fq ↔ f.intDegree ≤ 0 := by
  rw [mem_Oinf_iff, inftyValuation_eq_exp Fq hf, ← WithZero.exp_zero, WithZero.exp_le_exp]

theorem algebraMap_mem_Oinf (c : Fq) : algebraMap Fq (RatFunc Fq) c ∈ Oinf Fq := by
  rw [mem_Oinf_iff]
  by_cases hc : c = 0
  · simp [hc]
  · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C Fq hc]

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S4.Def_RP_GalCover =====
section

/-!
# S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

namespace GalCover

/-! ## Constants, the geometric subgroup, Frobenius on constants -/

section Constants

end Constants

/-! ## Morphisms of covers -/

/-! ## Etale Galois extensions have trivial inertia (bridge `ofEtale`) -/

section Etale

end Etale

end GalCover

/-! ## The etale fundamental group and the finite-quotient bridge -/

section Pi1

section Bridge

end Bridge

end Pi1

/-! ## Charts over other base rings: the infinity chart and boundary places (review R5) -/

namespace GalCover

section Charts

end Charts

/-! ### The two charts of a base curve inside `𝔸¹`: finite (`Fq[X]`) and infinity (`O_∞`) -/

section CurveCharts

open Polynomial

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable (L : Type) [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]

/-- A boundary place at infinity: a nonzero prime of the infinity chart. -/
def IsInfBoundary (P : Ideal (infChart Fq L)) : Prop := P.IsPrime ∧ P ≠ ⊥

end CurveCharts

end GalCover

end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Pair =====
section

/-!
# S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)

Setting (S4_DESIGN section 3, reviews R2/R5/R19):
* a topological group `G` (later `π₁(U)`), a normal subgroup `Γ` (later `π₁(U ⊗ F̄)`, the geometric fundamental
  group), a representation `ρ` of `G` on `M` over ANY commutative ring `k` (review END-2, decision R19), and a family
  `I : S → Subgroup G` (later the inertia groups at the geometric boundary points `s ∈ X̄ \ Ū`, review R5).

Definitions:
* `H0 = M^Γ`;
* `H1` = LOCALLY CONSTANT (continuous, `M` discrete) 1-cocycles on `Γ` modulo coboundaries; part 2 shows it is the
  colimit of the finite-level `H¹` over open normal subgroups (covers);
* `H1c` = `H¹` of the mapping cone of `C^*(Γ, M) → ⊕_s C^*(I_s ∩ Γ, M)`: pairs `(c, b)` of a cocycle `c` and boundary
  trivialisations `b_s` with `c g = g • b_s - b_s` on `I_s ∩ Γ`, modulo `(d m, (m)_s)`;
* `H2c` = the coinvariants `M_Γ` (definition kept by review R2; the Tate twist `(-1)` enters the Frobenius as a scalar);
* the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0`, `H¹_par = ker (H¹ → ⊕_s H¹(I_s ∩ Γ))`;
* the operators `T_ψ` (`ψ ∈ G`): `(T_ψ c)(g) = ρ(ψ) c(ψ⁻¹ g ψ)`. The GEOMETRIC Frobenius is `F = T_{φ⁻¹}` for an
  arithmetic Frobenius lift `φ`; on `H2c` it is `q • ρ(φ⁻¹)` (geometric Frobenius acts on `ℤ/lⁿ(-1)` by `q`).
  All operators commute with the maps of the exact sequence.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G)

/-! ## Degree 0 and degree 1 -/

/-! ## The cone: compactly supported `H¹` -/

variable {S : Type} (I : S → Subgroup G)

/-- `H¹_par = ker (H¹(Γ, M) → ⊕_s H¹(I_s ∩ Γ, M))`, as the image of `Z1par`. -/
noncomputable def H1par : Submodule k (H1 ρ Γ) :=
  ((Z1par ρ Γ I).comap (Z1 ρ Γ).subtype).map (H1.mk ρ Γ)

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-! ## Frobenius operators -/

section Frob

variable [IsTopologicalGroup G] [hΓ : Γ.Normal]

theorem twist_mem_B1 (ψ : G) {c : Γ → M} (hc : c ∈ B1 ρ Γ) : twist ρ Γ ψ c ∈ B1 ρ Γ := by
  obtain ⟨hcZ, m, hm⟩ := hc
  refine ⟨twist_mem_Z1 ρ Γ ψ hcZ, ρ ψ m, fun g => ?_⟩
  rw [twist_apply, hm, map_sub, rho_conj]

/-! ### Frobenius commutes with the exact sequence -/

end Frob

/-! ## Sanity: constant coefficients -/

section Constant

end Constant

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_H1 =====
section

/-!
# S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action

Setting of part 1 (`Def_RP_Kummer_Gal`): fields `K ⊆ E` with `E/K` integral, `Γ ≤ Gal(E/K)`, a primitive `N`-th root
of unity `ζ` fixed by `Γ`. Cohomology is the locally constant cohomology of `Def_RP_CurveCoh_Pair` with TRIVIAL
coefficients `ZMod N` (`triv K E N`).

* `B1_triv_eq_bot`, `H1mk_triv_injective`: with trivial coefficients there are no coboundaries;
* `kclass hζ hζΓ hα : H1 (triv K E N) Γ`: the class of the Kummer character of a radical `α`;
* `kummerEquiv`: **Kummer theory**, `rad Γ N / (Γ-fixed units) ≃* H¹(Γ, ZMod N)`;
* `frobH1_kclass`: for `ψ` with `ψ ζ = ζ ^ w'` (and `Γ` normal), `T_ψ [kchar α] = w • [kchar (ψ α)]` when `w w' = 1`;
* `geomFrob_kclass`: for an ARITHMETIC Frobenius `φ ζ = ζ ^ q`, the GEOMETRIC Frobenius `F = T_{φ⁻¹}` acts by
  `F [kchar α] = q • [kchar (φ⁻¹ α)]`: on `H¹(Γ, ZMod N) = (Kummer group) ⊗ μ_N^{⊗ -1}` the twist is the scalar `q`
  (review R4: eigenvalues `q / ω_i`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh

noncomputable section

section Triv

end Triv

section Classes

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] {N : ℕ} [NeZero N]
  {Γ : Subgroup (E ≃ₐ[K] E)} {ζ : E} (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ)

include hζ hζΓ

/-- The Kummer class `[kchar α] ∈ H¹(Γ, ZMod N)` of a radical `α`. -/
def kclass {α : Eˣ} (hα : α ∈ rad Γ N) : H1 (triv K E N) Γ :=
  H1.mk (triv K E N) Γ ⟨kchar hζ α, kchar_mem_Z1 hζ hζΓ hα⟩

theorem kclass_mul {α β : Eˣ} (hα : α ∈ rad Γ N) (hβ : β ∈ rad Γ N) :
    kclass hζ hζΓ ((rad Γ N).mul_mem hα hβ) = kclass hζ hζΓ hα + kclass hζ hζΓ hβ := by
  rw [kclass, kclass, kclass, ← map_add]
  congr 1
  apply Subtype.ext
  funext σ
  show kchar hζ (α * β) σ = kchar hζ α σ + kchar hζ β σ
  exact kchar_mul_left hζ hα hβ σ

theorem kclass_eq_zero_iff {α : Eˣ} (hα : α ∈ rad Γ N) : kclass hζ hζΓ hα = 0 ↔ α ∈ fixUnits Γ := by
  rw [kclass, map_eq_zero_iff _ (H1mk_triv_injective N Γ), Submodule.mk_eq_zero, funext_iff]
  exact kchar_eq_zero_iff hζ hα

/-- Every class is a Kummer class (Hilbert 90, `exists_kchar_eq`). -/
theorem kclass_surjective (x : H1 (triv K E N) Γ) : ∃ α : Eˣ, ∃ hα : α ∈ rad Γ N, kclass hζ hζΓ hα = x := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨α, hα, h⟩ := exists_kchar_eq hζ hζΓ c ((mem_Z1_triv N Γ c).1 hc).1 ((mem_Z1_triv N Γ c).1 hc).2
  refine ⟨α, hα, ?_⟩
  rw [kclass, H1.mk]
  congr 1
  apply Subtype.ext
  funext σ
  exact h σ

end Classes

section Frob

end Frob

end

end Kummer
end RamanujanPetersson


end

-- ===== S3.RR_A =====
section

/-!
# Riemann-Roch, part A: the abstract repartition (adele) calculus

Weil's proof of Riemann-Roch (Stichtenoth, *Algebraic Function Fields and Codes*, ch. 1) with
repartitions whose entries lie in `F` itself (no completions).  Everything here is ABSTRACT:
a field `F` over a finite field `Fq` with a family `v : ι → Valuation F ℤᵐ⁰` of valuations
(the places) and degrees `deg : ι → ℕ`.  The axioms used are collected in `Data.Axioms`;
part C discharges them for function fields (`RamanujanPetersson.Places`).

All index bookkeeping is done with `AddSubgroup.relIndex` (unconditionally multiplicative,
`0` encodes an infinite index) and converted to `Module.finrank` only for `L(D)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

/-! ### Group-theoretic index lemmas -/

section Index

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

theorem degD_neg (D : ι →₀ ℤ) : d.degD (-D) = -d.degD D := by
  unfold degD
  rw [Finsupp.sum_neg_index (fun _ => by ring), Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem degD_single (i : ι) (n : ℤ) : d.degD (Finsupp.single i n) = n * d.deg i := by
  unfold degD; rw [Finsupp.sum_single_index (by ring)]

@[simp] theorem degD_zero : d.degD 0 = 0 := by simp [degD]

theorem degD_nonneg {E : ι →₀ ℤ} (hE : 0 ≤ E) : 0 ≤ d.degD E := by
  unfold degD
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hE i) (Nat.cast_nonneg _)

/-- With positive degrees, an effective divisor of degree `0` is zero. -/
theorem eq_zero_of_degD_eq_zero (hdeg : ∀ i, 0 < d.deg i) {E : ι →₀ ℤ} (hE : 0 ≤ E)
    (h0 : d.degD E = 0) : E = 0 := by
  unfold degD Finsupp.sum at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hE i) (Nat.cast_nonneg _))] at h0
  ext i
  by_cases hi : i ∈ E.support
  · rcases mul_eq_zero.1 (h0 i hi) with h | h
    · exact h
    · have := hdeg i; omega
  · simpa using hi

/-! #### Balls, adeles and Riemann-Roch spaces -/

/-- The ball `{f | v_i f ≤ exp n}` (functions with a pole of order at most `n` at `i`). -/
def ball (i : ι) (n : ℤ) : Submodule Fq F where
  carrier := {f | d.v i f ≤ exp n}
  add_mem' {a b} ha hb := ((d.v i).map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c f hf := by
    by_cases hc : c = 0
    · simp [hc]
    · show d.v i (c • f) ≤ exp n
      rw [d.v_smul i hc]; exact hf

/-- The principal repartitions. -/
def Fs : Submodule Fq (ι → F) := LinearMap.range d.const

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

end Data

end RamanujanPetersson.RR


end

-- ===== S3.ExpSum =====
section

/-!
# Exponential polynomials: uniqueness, growth and sign lemmas

Unit S3-ExpSum of the Ramanujan-Petersson project. Import Mathlib only.

For `s : Finset ℂ` and `c : ℂ → ℂ` the exponential polynomial is `m ↦ ∑ z ∈ s, c z * z ^ m`.

* (a) `expSum_coeff_eq_zero` (the exact statement of S4_DESIGN.md §6 (III)),
  `expSum_coeff_eq_zero_of_ne_zero` (0 allowed in `s`), arithmetic-progression form
  `expSum_ap_coeff_eq_zero` (grouped coefficients).
* (b) `norm_le_of_expSum_isBigO`, its converse `expSum_comp_isBigO`, the iff `expSum_isBigO_iff`,
  arithmetic-progression form `norm_le_of_expSum_isBigO_ap` (grouped coefficients; the ungrouped
  single-residue form is false, see `sanity_ap_cancel`).
* (c) multisets: `powerSum_eq_sum_count`, `count_eq_of_powerSum_eq`, `multiset_eq_of_powerSum_eq`,
  signed integer form `count_sub_eq_of_trace_identity` (`n(λ) - e(λ) = h1(λ) - h2(λ)`).
* (d) sign forms: `coeff_eq_zero_of_nonneg(_ap)`, `sign_form(_ap)`, `sign_form_int`,
  `multiset_norm_le_of_powerSum_isBigO(_ap)`, and the N4 matching conclusion
  `multiset_norm_le_of_trace_identity(_ap)` (S4_DESIGN.md §6 (IV), both k ≥ 3 and k = 2).

Method: the isolation polynomial `∏_{w ∈ s, w ≠ z₀} (X - w)` (the Vandermonde argument in
polynomial form) turns a finite combination of shifts of the sequence into `c z₀ P(z₀) z₀ ^ m`.
-/

set_option autoImplicit false

open Filter Asymptotics Polynomial

namespace RamanujanPetersson.ExpSum

/-! ### The isolation polynomial -/

/-! ### (a) Vanishing -/

/-- **(a)**, `0 ∈ s` allowed: an exponential polynomial vanishing for all `m ≥ 1` has zero
coefficients at all nonzero bases. -/
theorem expSum_coeff_eq_zero_of_ne_zero (s : Finset ℂ) (c : ℂ → ℂ)
    (h : ∀ m : ℕ, 1 ≤ m → ∑ z ∈ s, c z * z ^ m = 0) : ∀ z ∈ s, z ≠ 0 → c z = 0 := by
  intro z₀ hz₀ hne
  have key := isolate s c hz₀ 1
  have hzero : ∑ k ∈ Finset.range ((isoPoly s z₀).natDegree + 1),
      (isoPoly s z₀).coeff k * ∑ z ∈ s, c z * z ^ (1 + k) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h (1 + k) (by omega), mul_zero]
  rw [hzero] at key
  rcases mul_eq_zero.1 key with h1 | h1
  · exact (mul_eq_zero.1 h1).resolve_right (isoPoly_eval_self_ne_zero s z₀)
  · exact absurd (by simpa using h1) hne

/-! ### (b) Growth -/

/-- **(b)** Growth: if the exponential polynomial is `O(R ^ m)`, every base with a nonzero
coefficient has modulus at most `R`. -/
theorem norm_le_of_expSum_isBigO (s : Finset ℂ) (c : ℂ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (h : (fun m : ℕ => ∑ z ∈ s, c z * z ^ m) =O[atTop] (fun m : ℕ => R ^ m)) :
    ∀ z ∈ s, c z ≠ 0 → ‖z‖ ≤ R := by
  intro z₀ hz₀ hc
  have hshift : ∀ k : ℕ,
      (fun m : ℕ => ∑ z ∈ s, c z * z ^ (m + k)) =O[atTop] (fun m : ℕ => R ^ m) := by
    intro k
    have h1 : (fun m : ℕ => ∑ z ∈ s, c z * z ^ (m + k)) =O[atTop] (fun m : ℕ => R ^ (m + k)) :=
      h.comp_tendsto (tendsto_add_atTop_nat k)
    have h2 : (fun m : ℕ => R ^ (m + k)) =O[atTop] (fun m : ℕ => R ^ m) :=
      ((isBigO_refl (fun m : ℕ => R ^ m) atTop).const_mul_left (R ^ k)).congr_left
        fun m => by ring
    exact h1.trans h2
  have hsum : (fun m : ℕ => ∑ k ∈ Finset.range ((isoPoly s z₀).natDegree + 1),
      (isoPoly s z₀).coeff k * ∑ z ∈ s, c z * z ^ (m + k)) =O[atTop] (fun m : ℕ => R ^ m) :=
    IsBigO.fun_sum fun k _ => (hshift k).const_mul_left _
  have hK : c z₀ * (isoPoly s z₀).eval z₀ ≠ 0 := mul_ne_zero hc (isoPoly_eval_self_ne_zero s z₀)
  have hpow : (fun m : ℕ => z₀ ^ m) =O[atTop] (fun m : ℕ => R ^ m) :=
    ((hsum.congr_left fun m => (isolate s c hz₀ m).symm).const_mul_left
      (c z₀ * (isoPoly s z₀).eval z₀)⁻¹).congr_left fun m => by
        rw [← mul_assoc, inv_mul_cancel₀ hK, one_mul]
  exact norm_le_of_pow_isBigO hR hpow

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

/-! ### Sanity checks -/

end RamanujanPetersson.ExpSum


end

-- ===== S4.Def_RP_PicDescent_A =====
section

/-!
# S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`

* `Pic Fq F := Divisor Fq F ⧸ princ Fq F`, `degPic`, `Pic0 Fq F := ker degPic`.
* `exists_deg_one` (**F. K. Schmidt**, from S3-ZetaSB's `delta_eq_one`): with full constant field there is a
  divisor of degree `1`.
* `finite_Pic0`, `card_Pic0_eq_hcl`: `Pic⁰` is finite and its order is the number of classes of any degree
  `N ≥ 2g - 1`; `card_Pic0_mul`: `A_N (q - 1) = h (q ^ (N + 1 - g) - 1)` with `h = #Pic⁰`.
* `prod_eq_of_newton` (abstract power-series lemma) and **`classNumber_eq_prod`**: for EVERY multiset `c ⊆ ℂ` with
  `N_m = 1 + q^m - Σ_i c_i^m` for all `m ≥ 1`, `#Pic⁰(F) = Π_i (1 - c_i)`, i.e. `h = L(1)`.
* `classNumber_zeta`: the same together with S3-ZetaSB's `zeta_shape` (`#c ≤ 2g`, `‖c_i‖ ≤ √q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places RR ZetaSB

section PS

open PowerSeries

/-- **Abstract class-number lemma.** Let `a 0 = 1`, `(k+1) a_{k+1} = Σ_{j ≤ k} b_{j+1} a_{k-j}` (Newton),
`b_k = 1 + Q^k - Σ_i c_i^k` for `k ≥ 1`, and `a_{n+1} - Q a_n = h` for `n ≥ M`. Then `Π_i (1 - c_i) = h`. -/
theorem prod_eq_of_newton (a b : ℕ → ℂ) (Q h : ℂ) (c : Multiset ℂ) (M : ℕ) (ha0 : a 0 = 1)
    (hnewt : ∀ k : ℕ, ((k : ℂ) + 1) * a (k + 1) = ∑ j ∈ Finset.range (k + 1), b (j + 1) * a (k - j))
    (hb : ∀ k : ℕ, b (k + 1) = 1 + Q ^ (k + 1) - (c.map (· ^ (k + 1))).sum)
    (hh : ∀ n : ℕ, M ≤ n → a (n + 1) - Q * a n = h) :
    (c.map fun z => 1 - z).prod = h := by
  obtain ⟨Z, hZ⟩ : ∃ Z : PowerSeries ℂ, Z = PowerSeries.mk a := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries ℂ, G = PowerSeries.mk fun i => b (i + 1) := ⟨_, rfl⟩
  have hdZ : derivative ℂ Z = G * Z := by
    ext n
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hZ, coeff_mk]
    simp only [hG, coeff_mk]
    linear_combination hnewt n
  have hG' : G = PowerSeries.mk (fun i => (1 : ℂ) ^ (i + 1)) + PowerSeries.mk (fun i => Q ^ (i + 1)) -
      psumSeries c := by
    ext n
    simp only [hG, psumSeries, map_add, map_sub, coeff_mk, hb, one_pow]
  obtain ⟨V, hV⟩ : ∃ V : PowerSeries ℂ, V = (1 - C Q * X) * Z := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : PowerSeries ℂ, W = (1 - C 1 * X) * V := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : PowerSeries ℂ, P = (c.map fun r => 1 - C r * X).prod := ⟨_, rfl⟩
  have hWd : derivative ℂ W = W * -psumSeries c := by
    have g1 := one_sub_mul_geom 1
    have gQ := one_sub_mul_geom Q
    rw [hW, hV, Derivation.leibniz, Derivation.leibniz, hdZ, deriv_one_sub, deriv_one_sub, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [hG']
    linear_combination ((1 - C Q * X) * Z) * g1 + ((1 - C 1 * X) * Z) * gQ
  have hPd : derivative ℂ P = P * -psumSeries c := by
    rw [hP, deriv_prod]
    ring
  have hV0 : coeff 0 V = a 0 := by rw [hV, coeff_zero_one_sub_mul, hZ, coeff_mk]
  have hW0 : coeff 0 W = 1 := by rw [hW, coeff_zero_one_sub_mul, hV0, ha0]
  have hWP : W = P := eq_of_derivative_eq_mul W P _ hWd hPd (by rw [hW0, hP, coeff_zero_prod_one_sub])
  have hVs : ∀ n, coeff (n + 1) V = a (n + 1) - Q * a n := by
    intro n
    rw [hV, coeff_succ_one_sub_mul, hZ, coeff_mk, coeff_mk]
  have hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), coeff i W = coeff n V := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_one, hW, coeff_zero_one_sub_mul]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hW, coeff_succ_one_sub_mul]
      ring
  set p : Polynomial ℂ := (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod with hpdef
  have hpP : (p : PowerSeries ℂ) = P := by rw [hpdef, coe_prod_one_sub, hP]
  have hev : (c.map fun z => 1 - z).prod = p.eval 1 := by
    rw [hpdef, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  set N := M + Multiset.card c with hN
  have hlt : p.natDegree < N + 1 + 1 := by
    have := natDegree_prod_one_sub_le c
    rw [← hpdef] at this
    omega
  rw [hev, Polynomial.eval_eq_sum_range' hlt]
  have hcoef : ∀ i, p.coeff i * (1 : ℂ) ^ i = coeff i W := by
    intro i
    rw [one_pow, mul_one, hWP, ← hpP, Polynomial.coeff_coe]
  rw [Finset.sum_congr rfl fun i _ => hcoef i, hsum, hVs]
  exact hh N (by omega)

end PS

section Pic

end Pic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_B4 =====
section

/-!
# S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field

`Ω` any field over the finite field `Fq` (`q = #Fq`).
* `frobPow Fq Ω n`: the `n`-th power of the arithmetic (`q`-power) Frobenius, `x ↦ x ^ q ^ n`.
* `Lc Fq Ω n`: its fixed field `{x | x ^ q ^ n = x}`; finite for `n ≠ 0`; when `Ω` is algebraically closed it has
  `q ^ n` elements and `[L_n : Fq] = n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

section Frob

variable (Fq : Type*) [Field Fq] [Fintype Fq] (Ω : Type*) [Field Ω] [Algebra Fq Ω]

theorem galPoly_ne_zero {n : ℕ} (hn : n ≠ 0) : galPoly Fq n ≠ 0 := by
  intro h
  have := natDegree_galPoly Fq hn
  rw [h, natDegree_zero] at this
  exact (pow_pos Fintype.card_pos n).ne this

end Frob

section Ext

section FF

end FF

end Ext

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_SpInv =====
section

/-!
# S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`

* `sepE A : Ω_η ≃+* Ω_genS`: the `IsSepClosure.equiv` underlying `etaS` (`eS_inv_left`).
* `conj A σ : Ω_genS ≃ₐ[A] Ω_genS` for `σ ∈ Gal(Ω_η/κ(η))`, `conjHom` (a group homomorphism).
* `stabPP A t`: the stabilizer of the prime `PP A t` over `t`; `II A t := (stabPP A t).comap (conjHom A)`.
* `autHom_etaS`: conjugation across `etaS`; `autHom_spEta`; **`sheafFiber_spEta_fixed`**, `galRep_spEta`:
  the image of the specialization map `F_t̄ → F_η̄` is fixed by `galRep σ` for every `σ ∈ II A t`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

theorem etaS_eq : etaS A = (ptIso (eS A)).inv := rfl

theorem eS_inv_left : (eS A).inv.left =
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) := rfl

theorem sepE_algebraMap (r : (Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) :
    sepE A (algebraMap _ (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))) r) =
      algebraMap (κ0 A) (SeparableClosure (κ0 A)) ((ptResidueIso (GenBr.genPt A)).hom.hom r) :=
  letI : Algebra ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ((ptResidueIso (GenBr.genPt A)).hom ≫
      CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))).hom.toAlgebra
  haveI : IsSepClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ⟨inferInstance, sep_gen A⟩
  (IsSepClosure.equiv ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
    (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))
      (SeparableClosure (κ0 A))).commutes r

end Conj

section Stab

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInj =====
section

/-!
# S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective

`j : U ⟶ Spec A` an open immersion (`U` nonempty), `G` a locally constant sheaf on `U`.

* `openPtIso j u0 : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0)` (residue fields agree along `j`).
* **`push_eq_zero`**: a section of `j_* G` over `W` whose germs at all lifts of `geomPtAt (j u0)` vanish is zero
  (`u0` generic in `U`): through `pushFib` these are germs of `G` at lifts of `geomPtAt u0`, then
  `GenUniq.eq_zero_of_germ`.
* `exists_gen_open`: the generic point of `Spec A` is `j u0` for a generic point `u0` of `U`.
* `exists_chart_lift` (chart with one generic prime + lifted fibre point), `spEta_nat` (naturality of `spEta` on
  fibre points), `germ_spEta_restr`, `restr_zero_of_uniq`, `exists_restr_zero`.
* **`spEta_injective`**: a germ `y` at `(W, a)` with zero specialized germ: shrink `W` to a chart with one generic
  point (`Chart.exists_chart`); all lifts of `η̄` through it are one `Gal(η)`-orbit (`exists_galAct_eq_of_pt`), so all
  generic germs vanish (`Trans.galRep_germ`), so `y = 0` there (`push_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GPtIso

section Push

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U)

variable {Λ : Type u} [CommRing Λ]

/-- **Generic germs detect zero in `j_* G`** for `G` locally constant and `u0` generic in `U`. -/
theorem push_eq_zero (hgen : ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O) {G : EtSh Λ U} (hG : IsLocConst Λ G)
    (W : X.Etale) (y : ((push j Λ).obj G).obj.obj (op W))
    (h : ∀ b : (geomPtAt (j u0)).point.fiber.obj W,
      ((geomPtAt (j u0)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = 0) : y = 0 := by
  refine GenUniq.eq_zero_of_germ u0 hgen hG ((etPull j).obj W) y fun a => ?_
  let a' : (comapPt j (geomPtAt u0)).fiber.obj W := a
  let e := openPtIso j u0
  have hb : e.inv.hom.app W (e.hom.hom.app W a') = a' := by
    have h0 : (e.inv ≫ e.hom).hom.app W a' = a' := by
      rw [e.inv_hom_id]
      try rfl
    exact h0
  have h2 : (geomPtAt (j u0)).point.toPresheafFiber W (e.hom.hom.app W a') ((push j Λ).obj G).obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) e.inv).app ((push j Λ).obj G).obj =
      (comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, hb]
  have h3 : ((comapPt j (geomPtAt u0)).toPresheafFiber W a' ((push j Λ).obj G).obj).hom y = 0 :=
    (congrArg (fun φ => φ.hom y) h2).symm.trans
      ((congrArg ((GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) e.inv).app
        ((push j Λ).obj G).obj).hom (h (e.hom.hom.app W a'))).trans (map_zero _))
  have h1 := congrArg (fun φ => φ.hom y) (germ_pushFib Λ j (geomPtAt u0) G W a')
  exact h1.symm.trans ((congrArg (pushFib Λ j (geomPtAt u0) G).hom h3).trans (map_zero _))

end Push

section Orbit

end Orbit

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U) (G : EtSh Λ U)

theorem eInv_hom (W : X.Etale) (a : (comapPt j (geomPtAt u0)).fiber.obj W) :
    (openPtIso j u0).inv.hom.app W ((openPtIso j u0).hom.hom.app W a) = a := by
  have h0 : ((openPtIso j u0).inv ≫ (openPtIso j u0).hom).hom.app W a = a := by
    rw [Iso.inv_hom_id]
    try rfl
  exact h0

end Push

section Spec

end Spec

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_CP4a_Bdry =====
section

/-!
# S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)

* `trueTau D ψ`, `trueH D ψ`, `trueTau_spec` (`ψ⁻¹ • P s = h_s • P (τ s)`), `trueCompat`: the boundary permutation of
  `ψ` WITH its defining property (`BdryData.frobTau` is a bare choice without it).
* `sres D s := bres (P s)`: injective (`sres_injective`); `sres (τ s) = (sres s)^q` for `ψ = φ⁻¹` (`sres_trueTau`).
* `iterate_trueTau_eq_iff`: `τ^m s = s ↔ sres s` has values in `𝔽_{q^m}`.
* `levelField k0 M m` (`x^{q^m} = x`), `card_levelField`, `finrank_levelField` (`= m`).
* `card_fix_eq`: `#{s | τ^m s = s} = #Hom_{k0}(R0, 𝔽_{q^m})`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section True

end True

section Level

variable (k0 M : Type) [Field k0] [Fintype k0] [Field M] [Algebra k0 M]

variable {k0 M}

theorem card_levelField {m : ℕ} (hm : 0 < m) {ζ : M} (hζ : IsPrimitiveRoot ζ (Fintype.card k0 ^ m - 1)) :
    Nat.card (levelField k0 M m) = Fintype.card k0 ^ m := by
  classical
  have hq1 : 1 < Fintype.card k0 ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hn : 0 < Fintype.card k0 ^ m - 1 := by omega
  have hset : ((levelField k0 M m : Set M)) =
      ↑(insert 0 (nthRootsFinset (Fintype.card k0 ^ m - 1) (1 : M))) := by
    ext x
    simp only [SetLike.mem_coe, Finset.coe_insert, Set.mem_insert_iff, mem_nthRootsFinset hn,
      mem_levelField]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · exact Or.inl h0
      · exact Or.inr (pow_pred_eq_one hq1.le hx h0)
    · rintro (h0 | h1)
      · rw [h0, zero_pow (by omega)]
      · calc x ^ Fintype.card k0 ^ m = x ^ (Fintype.card k0 ^ m - 1) * x := by
              rw [← pow_succ, Nat.sub_add_cancel hq1.le]
          _ = x := by rw [h1, one_mul]
  have h0 : (0 : M) ∉ nthRootsFinset (Fintype.card k0 ^ m - 1) (1 : M) := by
    rw [mem_nthRootsFinset hn, zero_pow (by omega)]
    exact zero_ne_one
  have hc : Nat.card (levelField k0 M m) = Nat.card ((levelField k0 M m : Set M)) := rfl
  rw [hc, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem h0,
    IsPrimitiveRoot.card_nthRootsFinset hζ]
  omega

end Level

section Sres

end Sres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CoreA_ZInt =====
section

/-!
# S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function

For a function field `F / Fq` with full constant field, `q = #Fq`, `g = genusF Fq F`, `A_n = numEff Fq F n`, and
ANY multiset `c ⊆ ℂ` with `N_m = 1 + q^m - Σ_i c_i^m` (`m ≥ 1`):
* `prod_eq_zeta_F` (Z1): `Π_i (1 - c_i X) = (1 - X)(1 - q X) Σ_n A_n X^n` in `ℂ⟦X⟧`;
* `exists_int_poly` (Z1): `Π_i (1 - c_i X)` has integer coefficients;
* `numEff_top'` (Z2): `(q - 1) A_{2g-2} = h (q^(g-1) - 1) + q^g - q^(g-1)` (`g ≥ 1`, `h = #Pic⁰`), from Riemann-Roch:
  a class of degree `2g - 2` has `ℓ = g` if it is canonical and `ℓ = g - 1` otherwise;
* **`card_eq_two_genus`** (Z2): if moreover `#c ≤ 2g`, then `#c = 2g`, `Π_i c_i = q^g`, and `Π_i (1 - c_i X)` is the
  image of an integer polynomial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.CoreA

open Places RR ZetaSB PicDescent

section PS

open PowerSeries

/-- Z1, abstract: Newton's identity and `b_k = 1 + Q^k - Σ c_i^k` force `Π (1 - c_i X) = (1 - X)(1 - Q X) Σ a_k X^k`. -/
theorem prod_eq_zeta (a b : ℕ → ℂ) (Q : ℂ) (c : Multiset ℂ) (ha0 : a 0 = 1)
    (hnewt : ∀ k : ℕ, ((k : ℂ) + 1) * a (k + 1) = ∑ j ∈ Finset.range (k + 1), b (j + 1) * a (k - j))
    (hb : ∀ k : ℕ, b (k + 1) = 1 + Q ^ (k + 1) - (c.map (· ^ (k + 1))).sum) :
    (c.map fun r => 1 - C r * X).prod = (1 - C 1 * X) * ((1 - C Q * X) * PowerSeries.mk a) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : PowerSeries ℂ, Z = PowerSeries.mk a := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries ℂ, G = PowerSeries.mk fun i => b (i + 1) := ⟨_, rfl⟩
  have hdZ : derivative ℂ Z = G * Z := by
    ext n
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hZ, coeff_mk]
    simp only [hG, coeff_mk]
    linear_combination hnewt n
  have hG' : G = PowerSeries.mk (fun i => (1 : ℂ) ^ (i + 1)) + PowerSeries.mk (fun i => Q ^ (i + 1)) -
      psumSeries c := by
    ext n
    simp only [hG, psumSeries, map_add, map_sub, coeff_mk, hb, one_pow]
  obtain ⟨V, hV⟩ : ∃ V : PowerSeries ℂ, V = (1 - C Q * X) * Z := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : PowerSeries ℂ, W = (1 - C 1 * X) * V := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : PowerSeries ℂ, P = (c.map fun r => 1 - C r * X).prod := ⟨_, rfl⟩
  have hWd : derivative ℂ W = W * -psumSeries c := by
    have g1 := one_sub_mul_geom 1
    have gQ := one_sub_mul_geom Q
    rw [hW, hV, Derivation.leibniz, Derivation.leibniz, hdZ, deriv_one_sub, deriv_one_sub, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [hG']
    linear_combination ((1 - C Q * X) * Z) * g1 + ((1 - C 1 * X) * Z) * gQ
  have hPd : derivative ℂ P = P * -psumSeries c := by
    rw [hP, deriv_prod]
    ring
  have hV0 : coeff 0 V = a 0 := by rw [hV, coeff_zero_one_sub_mul, hZ, coeff_mk]
  have hW0 : coeff 0 W = 1 := by rw [hW, coeff_zero_one_sub_mul, hV0, ha0]
  have hWP : W = P := eq_of_derivative_eq_mul W P _ hWd hPd (by rw [hW0, hP, coeff_zero_prod_one_sub])
  rw [← hP, ← hWP, hW, hV, hZ]

end PS

section Concrete

end Concrete

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Val =====
section

/-!
# S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field

`K` a normed field with an ultrametric norm, `l` prime with `0 < ‖l‖ < 1`.
* `norm_pow_sub_one_eq`: `‖x - 1‖ < ‖n‖ → ‖x ^ n - 1‖ = ‖n‖ ‖x - 1‖`.
* `exists_norm_pow_sub_one_eq`: for `β` with no `β ^ N = 1` (`N ≥ 1`) and some `‖β ^ M - 1‖ < 1`, there are
  `d0 ≥ 1`, `r > 0` with `‖β ^ (d0 n) - 1‖ = r ‖n‖` for all `n ≥ 1` and `r ‖N‖ ≤ ‖β ^ N - 1‖` for all `N ≥ 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

open Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_pow_prime_pow_sub_one {l : ℕ} {z : K} (hz : ‖z - 1‖ < ‖(l : K)‖) (a : ℕ) :
    ‖z ^ (l ^ a) - 1‖ = ‖(l : K)‖ ^ a * ‖z - 1‖ := by
  have hl1 : ‖(l : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K l
  induction a with
  | zero => simp
  | succ a ih =>
    have hlt : ‖z ^ (l ^ a) - 1‖ < ‖(l : K)‖ := by
      rw [ih]
      calc ‖(l : K)‖ ^ a * ‖z - 1‖ ≤ 1 * ‖z - 1‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hl1) (norm_nonneg _)
        _ < ‖(l : K)‖ := by rw [one_mul]; exact hz
    rw [pow_succ l a, pow_mul, norm_pow_sub_one_eq hlt, ih, pow_succ ‖(l : K)‖ a]
    ring

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Basis =====
section

/-!
# S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group

`G` divisible by `l` with `#G[l] = l ^ s`. A basis `b1` of `G[l]` (integer coordinates) lifts to compatible
families `tateBasis N` (`l • tateBasis (N+1) = tateBasis N`, `tateBasis 0 = 0`, `tateBasis 1 = b1`), and
`c ↦ ∑ c i • tateBasis N i` maps `ℤ ^ s` onto `G[l^N]` with kernel `l^N ℤ ^ s`. Also: compatible integer
sequences have `l`-adic limits.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

section Lift

end Lift

variable {G : Type*} [AddCommGroup G] {l : ℕ}

section Basis

variable (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G)

theorem tateBasis_pow_smul_self (hb1 : ∀ i, l • b1 i = 0) (N : ℕ) (i : Fin s) :
    l ^ N • tateBasis hdiv b1 N i = 0 := by
  have := tateBasis_pow_smul hdiv b1 hb1 N 0 i
  rw [add_zero] at this
  rw [this]; rfl

variable (hb1 : ∀ i, l • b1 i = 0)
  (h1inj : ∀ d : Fin s → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i)
  (h1span : ∀ x : G, l • x = 0 → ∃ d : Fin s → ℤ, ∑ i, d i • b1 i = x)

include hb1 h1inj in
/-- Kernel of the integer coordinates at level `N` is `l^N ℤ^s`. -/
theorem dvd_of_sum_tateBasis_eq_zero (N : ℕ) (c : Fin s → ℤ)
    (hc : ∑ i, c i • tateBasis hdiv b1 N i = 0) (i : Fin s) : ((l ^ N : ℕ) : ℤ) ∣ c i := by
  induction N generalizing c i with
  | zero => simp
  | succ N ih =>
    have h0 : ∑ i, c i • tateBasis hdiv b1 N i = 0 := by
      rw [← smul_sum_tateBasis_succ hdiv b1 hb1, hc, smul_zero]
    have hd : ∀ j, ∃ d : ℤ, c j = ((l ^ N : ℕ) : ℤ) * d := fun j => ih c h0 j
    choose d hd using hd
    have h1 : ∑ i, d i • b1 i = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hd j, mul_comm, mul_smul, natCast_zsmul, show N + 1 = N + 1 from rfl,
        tateBasis_pow_smul hdiv b1 hb1 N 1 j, tateBasis_one]
    obtain ⟨e, he⟩ := h1inj d h1 i
    rw [hd i, he, pow_succ]
    exact ⟨e, by push_cast; ring⟩

include hb1 h1span in
/-- The integer coordinates at level `N` reach all of `G[l^N]`. -/
theorem exists_sum_tateBasis_eq (N : ℕ) (x : G) (hx : l ^ N • x = 0) :
    ∃ c : Fin s → ℤ, ∑ i, c i • tateBasis hdiv b1 N i = x := by
  induction N generalizing x with
  | zero =>
    rw [pow_zero, one_smul] at hx
    exact ⟨0, by simp [hx]⟩
  | succ N ih =>
    obtain ⟨c, hc⟩ := ih (l • x) (by rw [smul_smul, ← pow_succ]; exact hx)
    obtain ⟨d, hd⟩ := h1span (x - ∑ i, c i • tateBasis hdiv b1 (N + 1) i)
      (by rw [smul_sub, smul_sum_tateBasis_succ hdiv b1 hb1, hc, sub_self])
    refine ⟨fun i => c i + ((l ^ N : ℕ) : ℤ) * d i, ?_⟩
    have e : ∀ i, (c i + ((l ^ N : ℕ) : ℤ) * d i) • tateBasis hdiv b1 (N + 1) i =
        c i • tateBasis hdiv b1 (N + 1) i + d i • b1 i := by
      intro i
      rw [add_smul, mul_comm, mul_smul, natCast_zsmul, tateBasis_pow_smul hdiv b1 hb1 N 1 i, tateBasis_one]
    simp only [e, Finset.sum_add_distrib, hd]
    abel

end Basis

/-- A basis of `G[l]` in integer coordinates. -/
theorem exists_level_one_basis [hl : Fact l.Prime] {s : ℕ} (hs : Nat.card (smulHom G l).ker = l ^ s) :
    ∃ b1 : Fin s → G, (∀ i, l • b1 i = 0) ∧
      (∀ d : Fin s → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i) ∧
      (∀ x : G, l • x = 0 → ∃ d : Fin s → ℤ, ∑ i, d i • b1 i = x) := by
  classical
  have hmemT : ∀ x : G, x ∈ (smulHom G l).ker ↔ l • x = 0 := fun x => by
    rw [AddMonoidHom.mem_ker, smulHom_apply]
  have hT : ∀ x : (smulHom G l).ker, l • x = 0 := fun x => Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact (hmemT _).mp x.2)
  have : Finite (smulHom G l).ker :=
    Nat.finite_of_card_ne_zero (by rw [hs]; exact pow_ne_zero _ hl.out.ne_zero)
  let _ : Module (ZMod l) (smulHom G l).ker := AddCommGroup.zmodModule hT
  obtain ⟨b, hinj, hspan⟩ := exists_basis_aux hs
  have hcoe : ∀ d : Fin s → ℤ, ((∑ i, d i • b i : (smulHom G l).ker) : G) = ∑ i, d i • (b i : G) := by
    intro d
    rw [AddSubgroup.val_finsetSum]
    exact Finset.sum_congr rfl (fun i _ => AddSubgroup.coe_zsmul _ _ _)
  refine ⟨fun i => (b i : G), fun i => (hmemT _).mp (b i).2, fun d hd i => ?_, fun x hx => ?_⟩
  · exact hinj d (Subtype.ext (by rw [hcoe]; exact hd)) i
  · obtain ⟨d, hd⟩ := hspan ⟨x, (hmemT x).mpr hx⟩
    exact ⟨d, by rw [← hcoe, hd]⟩

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Grow =====
section

/-!
# S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`

In any ring, `X = 1 + l^2 • F` gives `X ^ (l^j) - 1 = (l^j • (1 + l • U)) * (X - 1)` (geometric sums only, no
binomial theorem). For matrices over `ℤ_[l]` this yields
`v det (1 - X ^ (l^j)) = v det (1 - X) + s * j`.
-/

set_option autoImplicit false

open scoped Matrix

open Finset

namespace RamanujanPetersson.CoreA

section Ring

variable {R : Type*} [Ring R] (l : ℕ)

theorem pow_prime_pow_sub_one {X F : R} (hX : X = 1 + (l ^ 2) • F) (j : ℕ) :
    ∃ U : R, X ^ (l ^ j) - 1 = (l ^ j • (1 + l • U)) * (X - 1) ∧
      ∃ Fj : R, X ^ (l ^ j) = 1 + l ^ (j + 2) • Fj := by
  induction j with
  | zero => exact ⟨0, by simp, F, by simpa using hX⟩
  | succ j ih =>
    obtain ⟨U, hU, Fj, hFj⟩ := ih
    obtain ⟨U', hU'⟩ := geom_sum_eq_nsmul l hFj
    have hpow : X ^ (l ^ (j + 1)) = (X ^ (l ^ j)) ^ l := by rw [pow_succ, pow_mul]
    have key : (1 + l • U') * (1 + l • U) = 1 + l • (U + U' + U' * (l • U)) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, smul_add]
      abel
    have key2 : (l • (1 + l • U')) * (l ^ j • (1 + l • U)) =
        l ^ (j + 1) • (1 + l • (U + U' + U' * (l • U))) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, key, pow_succ, mul_comm (l ^ j) l]
    refine ⟨U + U' + U' * (l • U), ?_, (1 + l • U') * Fj, ?_⟩
    · rw [hpow, ← geom_sum_mul, hU', hU, ← mul_assoc, key2]
    · have h1 : (X ^ l ^ j) ^ l - 1 = l ^ (j + 1 + 2) • ((1 + l • U') * Fj) := by
        rw [← geom_sum_mul, hU', hFj, add_sub_cancel_left, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        ring
      rw [hpow, ← h1]
      abel

end Ring

section Matrix

end Matrix

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Rank =====
section

/-!
# S4-CoreA part Rank: helpers for the main assembly

`D = n • A` with the restriction `endD pi n` of `pi`; fixed points of `pi ^ m` on `D` versus `A`
(`#Fix_D ≤ #Fix_A ≤ #Fix_D * #A[n]`); the `l`-rank of an elementary abelian group; a common period
killing `A[l^k]`; and the rank identity `s = e` from the growth of fixed-point counts.
-/

set_option autoImplicit false

open scoped Matrix

namespace RamanujanPetersson.CoreA

variable {A : Type*} [AddCommGroup A]

theorem endD_pow_apply (pi : A →+ A) (n m : ℕ) (x : (smulHom A n).range) :
    ((endD pi n ^ m) x : A) = pi^[m] (x : A) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact ih (endD pi n x)

theorem exists_card_ker_eq_pow {l : ℕ} [Fact l.Prime] (hfin : {x : A | l • x = 0}.Finite) (n : ℕ) :
    Finite (smulHom (smulHom A n).range l).ker ∧ ∃ s, Nat.card (smulHom (smulHom A n).range l).ker = l ^ s := by
  have : Finite {y : A // l • y = 0} := hfin.to_subtype
  have hK : Finite (smulHom (smulHom A n).range l).ker := Finite.of_injective _ (kerToTors_injective n l)
  refine ⟨hK, exists_card_eq_pow (fun x => Subtype.ext ?_)⟩
  have h := x.2
  rw [AddMonoidHom.mem_ker, smulHom_apply] at h
  rw [AddSubgroup.coe_nsmul, h, AddSubgroup.coe_zero]

section Mat

end Mat

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_PicDescent_E3 =====
section

/-!
# S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers

`X̄ = F̄ ⊗ K` is modelled inside `Ω` (algebraically closed) as the union of the constant field extensions
`F_n = Fc Fq F Ω n`; the levels `lev j = (j+1)!` are cofinal for divisibility.
* `PicBar Ω hk`: the direct limit of `Pic(F_{lev j})` along the conorm maps `tr` (= `conNN`), i.e. `Pic(X̄)`;
* `piBar`: the arithmetic Frobenius `π` (`x ↦ x ^ q` on the constants) acting on `Pic(X̄)`;
* `degBar`, `PicBar0 = ker degBar` (`Pic⁰(X̄)`);
* `toBar m : Pic(F_m) →+ Pic(X̄)`, injective, with image `fixedBar m = Pic(X̄)^(π^m)`:
  **`picBarEquiv m : Pic(F_m) ≃+ Pic(X̄)^(π^m)`**, **`pic0BarEquiv m : Pic⁰(F_m) ≃+ Pic⁰(X̄)^(π^m)`**;
* the base level: `picBaseEquiv : Pic(F) ≃+ Pic(X̄)^π`, `pic0BaseEquiv : Pic⁰(F) ≃+ Pic⁰(X̄)^π`;
* `classNumber_bar`: `#Pic⁰(X̄)^(π^m) = h_m = L_m(1) = Π (1 - ω_i ^ m)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

theorem lev_dvd {i j : ℕ} (h : i ≤ j) : lev i ∣ lev j :=
  Nat.factorial_dvd_factorial (Nat.succ_le_succ h)

theorem dvd_lev {m j : ℕ} (hm : 0 < m) (h : m ≤ j) : m ∣ lev j :=
  Nat.dvd_factorial hm (Nat.le_succ_of_le h)

section Bar

/-! ### The arithmetic Frobenius on `Pic(X̄)` -/

/-! ### Degree and `Pic⁰(X̄)` -/

/-! ### `Pic(F_m) → Pic(X̄)` and descent -/

section Descent

/-! ### The base level `m = 1` and class numbers -/

end Descent

end Bar

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_PicMap =====
section

/-!
# S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

Session 10 (compiled). `Psi hk N α = [div(α ^ N) / N]`; parabolic radicals have `N ∣ ord` everywhere
(`dvd_ord_of_par`: finite places by Lev, infinite places by InfMain); `Psi_mul`, `Psi_congr` (depends only on the class),
`Psi_mem`, `mem_fixUnits_of_Psi_eq_zero` (kernel), `exists_Psi_eq` (surjective), `exists_kummerPicEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

theorem kclass_congr {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] {N : ℕ} [NeZero N]
    {Γ : Subgroup (E ≃ₐ[K] E)} {ζ : E} (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ) {α β : Eˣ}
    (h : α = β) (hα : α ∈ rad Γ N) (hβ : β ∈ rad Γ N) : kclass hζ hζΓ hα = kclass hζ hζΓ hβ := by
  subst h
  rfl

end Generic

section Curve

section PsiMap

end PsiMap

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_JacSymA_C =====
section

/-!
# S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)

For `B` of finite type over an algebraically closed field `k`, the `k`-points of `Spec B` are its maximal ideals
(Nullstellensatz). If `B` is a Dedekind domain that is not a field (an affine chart of a smooth curve), these are the
height-one primes, i.e. the prime divisors supported on the chart. Combined with `symPtsEquiv` (file B): the
`k`-points of `Sym^g = Spec (⨂ B)^(S_g)` are the effective divisors of degree `g` supported on the chart.
-/

set_option autoImplicit false

open IsDedekindDomain

namespace RamanujanPetersson.JacSym

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- `k`-points of `Spec B` are the maximal ideals of `B` (`B` of finite type over algebraically closed `k`). -/
noncomputable def ptMaxEquiv [IsAlgClosed k] [Algebra.FiniteType k B] : (B →ₐ[k] k) ≃ MaximalSpectrum B :=
  Equiv.ofBijective (fun φ => ⟨RingHom.ker φ, ker_isMaximal φ⟩)
    ⟨fun φ φ' h => algHom_eq_of_ker_eq (congrArg MaximalSpectrum.asIdeal h), fun m => by
      have := m.isMaximal
      obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq (k := k) m.asIdeal
      exact ⟨φ, MaximalSpectrum.ext hφ⟩⟩

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymA_D =====
section

/-!
# S4-JacSymA, file D: `X^g` is integral

For `k` algebraically closed and `B` a finitely generated `k`-algebra that is a domain (an affine chart of an
integral curve), the coordinate ring `XPow k B g = ⨂[k] B` of `X^g` is a domain. Proof: `B ⊗[k] A` is a domain for
every `k`-algebra domain `A` (coordinates in a `k`-basis of `A`, evaluation at `k`-points of `B` and the
Nullstellensatz), and `X^(n+1) → B ⊗ X^n` is injective (it has the left inverse `B ⊗ X^n → X^(n+1)`).
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section liftFam

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}
  {S : Type*} [CommRing S] [Algebra k S]

/-- The algebra map `X^n → S`, `b_1 ⊗ ... ⊗ b_n ↦ ∏ f_i (b_i)`, of a family of algebra maps `B → S`. -/
noncomputable def liftFam (f : Fin n → (B →ₐ[k] S)) : XPow k B n →ₐ[k] S :=
  PiTensorProduct.liftAlgHom (famML f) (by rw [famML_apply]; simp)
    (fun x y => by rw [famML_apply, famML_apply, famML_apply, ← Finset.prod_mul_distrib]; simp)

end liftFam

section cons

end cons

section domain

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B]

/-- Nullstellensatz: a function on `Spec B` vanishing at every `k`-point is zero. -/
theorem eq_zero_of_forall_pt (c : B) (hc : ∀ x : B →ₐ[k] k, x c = 0) : c = 0 := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hj : (⊥ : Ideal B).jacobson = ⊥ := IsJacobsonRing.out' ⊥ Ideal.isPrime_bot.isRadical
  have hc' : c ∈ (⊥ : Ideal B).jacobson := by
    refine Ideal.mem_sInf.2 ?_
    rintro m ⟨-, hm⟩
    have := hm
    obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq (k := k) m
    rw [← hφ, RingHom.mem_ker]
    exact hc φ
  rw [hj] at hc'
  exact (Submodule.mem_bot _).1 hc'

end domain

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Crit =====
section

/-!
# S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`

`R` reduced of finite type over an algebraically closed field `k`. A map `μ` from the `k`-points of `R` to the
`k`-points of `Sym^n(B)` comes from a (unique) `k`-algebra map `Sym^n(B) → R` as soon as the pullback of every
norm `N(w)` is a function in `R`. Reason: `R` embeds into functions on its `k`-points (Nullstellensatz), and the
norms span `Sym^n(B)` (file O1). Also: values of `N(w)` and of the generic polynomial `E(w)` at a point `symPt a`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Polynomial

section Crit

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]

/-- Nullstellensatz for reduced rings: a function vanishing at all `k`-points is zero. -/
theorem evPts_injective [IsAlgClosed k] [IsReduced R] [Algebra.FiniteType k R] :
    Function.Injective (evPts (k := k) (R := R)) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have hj : (⊥ : Ideal R).jacobson = ⊥ := IsJacobsonRing.out' ⊥ Ideal.isRadical_bot
  have hc' : c ∈ (⊥ : Ideal R).jacobson := by
    refine Ideal.mem_sInf.2 ?_
    rintro m ⟨-, hm⟩
    have := hm
    obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq (k := k) m
    rw [← hφ, RingHom.mem_ker]
    exact congr_fun hc φ
  rw [hj] at hc'
  exact (Submodule.mem_bot _).1 hc'

end Crit

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_LinAlg =====
section

/-!
# S4-JacLaw, file O3: linear algebra for the negation step

* `crossVec M`: the cofactor vector of an `m × (m+1)` matrix (`M *ᵥ crossVec M = 0`, entries are signed maximal
  minors, compatible with ring maps). Over a field, if `crossVec M' ≠ 0` for `M'` made of `m` rows of `M` and
  `ker M ≠ 0`, then `ker M = K ∙ crossVec M'` (Cramer's rule for the kernel line).
* `det_fromCols_eq`: if `V = Aα F + Z E` then `det [Aα | V] = det [Aα | Z] · det E` (block triangular).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Matrix

section Cross

variable {R : Type*} [CommRing R] {m : ℕ}

theorem mulVec_crossVec (M : Matrix (Fin m) (Fin (m + 1)) R) : M *ᵥ crossVec M = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← det_cons M (M i)]
  refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
  funext l
  simp

end Cross

section Field

end Field

section Block

end Block

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Gram =====
section

/-!
# S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line

For `χ : Fin d → B` and `h : Fin (d+1) → B` the trace matrix `M[m, l] = tr(χ_m h_l)` has entries in
`S_d = SymRing k B d`. At the point `a_1 + ... + a_d` it equals `Eᵀ F` with `E[i, m] = a_i(χ_m)`,
`F[i, l] = a_i(h_l)`, so its cofactor vector is `det E • crossVec F` (`symPt_kerVec`). The section
`sPt = Σ_l c_l(A) h_l` vanishes at every `a_i`, and when one cofactor is nonzero every combination of
the `h_l` vanishing at all `a_i` is a multiple of it (`exists_eq_smul_sPt`).
Also: Nullstellensatz units (`isUnit_of_forall_ne_zero`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Matrix

section CrossMul

end CrossMul

section Unit

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]

/-- Nullstellensatz: an element nonvanishing at every `k`-point is a unit. -/
theorem isUnit_of_forall_ne_zero [IsAlgClosed k] [Algebra.FiniteType k R] (r : R)
    (h : ∀ x : R →ₐ[k] k, x r ≠ 0) : IsUnit r := by
  by_contra hr
  obtain ⟨m, hm, hrm⟩ := Ideal.exists_le_maximal (Ideal.span {r}) (Ideal.span_singleton_ne_top hr)
  obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq (k := k) m
  refine h φ ?_
  rw [← RingHom.mem_ker, hφ]
  exact hrm (Ideal.subset_span (Set.mem_singleton r))

end Unit

section Trace

end Trace

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Diag =====
section

/-!
# S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element

`C` a commutative `k`-algebra of finite dimension `N`, `w : C`, and `N` eigenvectors `v i` of multiplication by `w`
with pairwise distinct eigenvalues `lam i`. Then `v` is a basis (`eigBasis`), every `c : C` acts diagonally
(`mul_eigen : c * v j = eigChar j c • v j`), the `eigChar j : C →ₐ[k] k` are the only `k`-points of `C`
(`exists_eq_eigChar`), they separate elements (`eq_zero_of_eigChar`), and
`charpoly (lmul c) = ∏ j, (X - C (eigChar j c))` (`charpoly_lmul_eq`).
`exists_eigen_of_separable`: over an algebraically closed field a separable `charpoly (lmul w)` gives such data,
indexed by its roots. `prod_divByMonic_image`: exact division of products of linear factors.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Polynomial Module

section Diag

variable {k : Type*} [Field k] {C : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : C} {lam : ι → k} {v : ι → C} (hlam : Function.Injective lam) (hv : ∀ i, v i ≠ 0)
  (hwv : ∀ i, w * v i = lam i • v i) (hcard : Fintype.card ι = finrank k C)

include hlam hv hwv hcard in
theorem repr_mul_w (y : C) (i : ι) :
    (eigBasis hlam hv hwv hcard).repr (w * y) i = lam i * (eigBasis hlam hv hwv hcard).repr y i := by
  have h := (eigBasis hlam hv hwv hcard).repr_sum_self (fun i => lam i * (eigBasis hlam hv hwv hcard).repr y i)
  rw [coe_eigBasis, ← mul_w_eq hlam hv hwv hcard] at h
  exact congrFun h i

end Diag

section Sep

end Sep

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkA_Trans =====
section

/-!
# Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk

* `TransData`: a generic "translation" situation: an open `Ω ⊆ P`, an open immersion `Φ : Ω ⟶ P`, a law
  `m : Ω ⟶ X`, a section `i : X ⟶ P` of a projection `π : P ⟶ X`, with `Φ` moving points of `i(X)` inside
  `i(X)` by `m`. It yields the isomorphism `trIso : i⁻¹Ω ≅ i⁻¹(range Φ)` (all identities exact, no points).
* `StrictChunk sX`: a strict group chunk on a `k`-scheme `X` (structure map `sX`).
* `StrictChunk.lam`, `StrictChunk.rho`: the left and right translations `λ_a`, `ρ_b` by closed points, as
  `Scheme.PartialIso X X` over `Spec k`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

section Generic

variable {X P : Scheme.{u}} {Ω : P.Opens} {Φ : Ω.toScheme ⟶ P} [IsOpenImmersion Φ]
  {m : Ω.toScheme ⟶ X} {i : X ⟶ P} {π : P ⟶ X}

/-- The backward translation `i⁻¹(range Φ) ⟶ i⁻¹Ω`, `y ↦ π(Φ⁻¹(i y))`. -/
noncomputable def TransData.bwdHom (H : TransData Ω Φ m i π) :
    (i ⁻¹ᵁ Φ.opensRange).toScheme ⟶ (i ⁻¹ᵁ Ω).toScheme :=
  liftO _ (trS i Φ ≫ Ω.ι ≫ π) (fun x => by
    have e := congrArg (fun f => f x) H.bwd_i
    have e' : i ((trS i Φ ≫ Ω.ι ≫ π) x) = Ω.ι (trS i Φ x) := e
    refine (Scheme.Hom.mem_preimage _).2 ?_
    rw [e']
    exact (trS i Φ x).2)

@[reassoc (attr := simp)]
lemma TransData.fwdHom_ι (H : TransData Ω Φ m i π) :
    H.fwdHom ≫ (i ⁻¹ᵁ Φ.opensRange).ι = trR i Ω ≫ m := liftO_ι _ _ _

lemma TransData.fwdHom_trS (H : TransData Ω Φ m i π) : H.fwdHom ≫ trS i Φ = trR i Ω := by
  rw [← cancel_mono Φ]
  simp only [Category.assoc, trS_Φ, H.fwdHom_ι_assoc, H.fwd_i]

end Generic

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [reassoc] StrictChunk.Φ_fst StrictChunk.Φ_snd StrictChunk.Ψ_fst StrictChunk.Ψ_snd

namespace StrictChunk

end StrictChunk

namespace StrictChunk

end StrictChunk

end Chunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacLaw_Sch =====
section

/-!
# S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`

* `kpt x`: the point of `Spec A` of a `K`-point `x : A →ₐ[K] K`; `comap_kpt`, `kpt_injective`, `isClosed_kpt`,
  `exists_kpt` (closed points are `kpt`s for `K` algebraically closed and `A` of finite type), `SpecMap_kpt`.
* `AffChunk K R`: a law `μ : R → (R ⊗ R)[1/ω]` with point-level inverse data for `Φ = (pr₁, m)` and `Ψ = (m, pr₂)`
  (the hypotheses of `isOpenImmersion_of_ptInv`), fibres and associativity at `K`-points.
* `AffChunk.toStrict`: the `StrictChunk` on `Spec R` (structure map `sR K R`), `Ω = D(ω) ⊆ Spec (R ⊗ R) ≅ X ×_K X`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory Limits AlgebraicGeometry RamanujanPetersson.JacSym RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Kpt

variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]

theorem kpt_injective : Function.Injective (kpt (K := K) (A := A)) := fun _ _ h =>
  algHom_eq_of_ker_eq (congrArg (fun p : Spec (.of A) => PrimeSpectrum.asIdeal (R := A) p) h)

theorem exists_kpt [IsAlgClosed K] [Algebra.FiniteType K A] (p : Spec (.of A))
    (hp : IsClosed ({p} : Set (Spec (.of A)))) : ∃ x : A →ₐ[K] K, kpt x = p := by
  have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := A) p).1 hp
  obtain ⟨x, hx⟩ := exists_algHom_ker_eq (k := K) (PrimeSpectrum.asIdeal (R := A) p)
  exact ⟨x, PrimeSpectrum.ext (R := A) hx⟩

end Kpt

section Sch

namespace AffChunk

end AffChunk

end Sch

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Sep =====
section

/-!
# S4-JacLaw, file O9 (part Sep): Lagrange elements, separating elements, reduced quotients

Pure algebra over a field `K` for a commutative `K`-algebra `B` and its `K`-points `B →ₐ[K] K`.

* `exists_sep_pair`, `exists_lagrange` (`e` with `φ e = 1`, `ψ e = 0` for the other points of `Z`), `exists_delta`.
* `exists_injOn` (`K` infinite): an element `w` taking distinct values on a finite set of points.
* `charpoly_eq_prod_of_card`: if `Z` consists of zeros of `s` and `#Z = dim B/(s)`, then multiplication by `w` on
  `B/(s)` has characteristic polynomial `∏_{φ ∈ Z} (X - φ w)`.
* `resultant_prod_ne_zero`: `Res(c ∏ (X - φ w0), its derivative)` (in degrees `#Z`, `#Z`) is nonzero when `w0` separates `Z`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

section Sep

variable {K : Type*} [Field K] {B : Type*} [CommRing B] [Algebra K B]

/-- Kronecker elements for an injective tuple of points. -/
theorem exists_delta {d : ℕ} (a : Fin d → (B →ₐ[K] K)) (ha : Function.Injective a) :
    ∃ χ : Fin d → B, ∀ i j, a j (χ i) = if j = i then 1 else 0 := by
  classical
  choose e he1 he0 using fun i => exists_lagrange (Finset.univ.image a) (a i)
  refine ⟨e, fun i j => ?_⟩
  split_ifs with hij
  · subst hij
    exact he1 j
  · exact he0 i (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j)) (fun h => hij (ha h))

/-- An element separating a finite set of points (`K` infinite). -/
theorem exists_injOn [Infinite K] (Z : Finset (B →ₐ[K] K)) :
    ∃ w : B, Set.InjOn (fun φ : B →ₐ[K] K => φ w) Z := by
  classical
  choose e he1 he0 using fun φ => exists_lagrange Z φ
  let c : ℕ ↪ K := Infinite.natEmbedding K
  let idx : (B →ₐ[K] K) → ℕ := fun φ => if h : φ ∈ Z then (Z.equivFin ⟨φ, h⟩ : ℕ) else 0
  refine ⟨∑ φ ∈ Z, algebraMap K B (c (idx φ)) * e φ, ?_⟩
  have key : ∀ ψ ∈ Z, ψ (∑ φ ∈ Z, algebraMap K B (c (idx φ)) * e φ) = c (idx ψ) := by
    intro ψ hψ
    rw [map_sum, Finset.sum_eq_single ψ]
    · simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, he1, mul_one]
    · intro φ _ hne
      simp only [map_mul, he0 φ ψ hψ (Ne.symm hne), mul_zero]
    · intro h
      exact absurd hψ h
  intro φ hφ ψ hψ h
  have hφ' : φ ∈ Z := Finset.mem_coe.mp hφ
  have hψ' : ψ ∈ Z := Finset.mem_coe.mp hψ
  have h' : c (idx φ) = c (idx ψ) := by
    rw [← key φ hφ', ← key ψ hψ']
    exact h
  have h2 := c.injective h'
  simp only [idx, dif_pos hφ', dif_pos hψ'] at h2
  have h3 := Z.equivFin.injective (Fin.ext h2)
  exact congrArg Subtype.val h3

/-- **Reduced quotient.** If `Z` consists of zeros of `s` and `#Z = dim_K B/(s)`, then multiplication by `w` on `B/(s)`
has characteristic polynomial `∏_{φ ∈ Z} (X - φ w)`. -/
theorem charpoly_eq_prod_of_card (s : B) (Z : Finset (B →ₐ[K] K)) (hZ : ∀ φ ∈ Z, φ s = 0)
    (hfin : Module.Finite K (B ⧸ Ideal.span {s})) (hcard : Z.card = finrank K (B ⧸ Ideal.span {s})) (w : B) :
    LinearMap.charpoly (Algebra.lmul K (B ⧸ Ideal.span {s}) (Ideal.Quotient.mkₐ K (Ideal.span {s}) w)) =
      ∏ φ ∈ Z, (X - C (φ w)) := by
  classical
  set I : Ideal B := Ideal.span {s} with hIdef
  let ev0 : B →ₐ[K] (Z → K) := Pi.algHom K (fun _ => K) fun φ => φ.1
  have hev0 : ∀ b (φ : Z), ev0 b φ = φ.1 b := fun _ _ => rfl
  have hI : ∀ b ∈ I, ev0 b = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    funext φ
    rw [hev0, map_mul, hZ φ.1 φ.2, mul_zero]
    rfl
  let ev : B ⧸ I →ₐ[K] (Z → K) := Ideal.Quotient.liftₐ I ev0 hI
  have hevmk : ∀ b, ev (Ideal.Quotient.mk I b) = ev0 b := fun b => rfl
  have hsurj : Function.Surjective ev := by
    intro f
    choose e he1 he0 using fun φ => exists_lagrange Z φ
    refine ⟨Ideal.Quotient.mk I (∑ φ : Z, algebraMap K B (f φ) * e φ.1), ?_⟩
    funext ψ
    rw [hevmk, hev0, map_sum, Finset.sum_eq_single ψ]
    · simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, he1, mul_one]
    · intro φ _ hne
      have : ψ.1 ≠ φ.1 := fun h => hne (Subtype.ext h).symm
      simp only [map_mul, he0 φ.1 ψ.1 ψ.2 this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ ψ) h
  have hdim : finrank K (B ⧸ I) = finrank K (Z → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
  have hinj : Function.Injective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ev.toLinearMap) hdim).mpr hsurj
  let e : (B ⧸ I) ≃ₗ[K] (Z → K) := LinearEquiv.ofBijective ev.toLinearMap ⟨hinj, hsurj⟩
  have he : ∀ x, e x = ev x := fun _ => rfl
  let g : Z → K := fun φ => φ.1 w
  have hconj : e.conj (Algebra.lmul K (B ⧸ I) (Ideal.Quotient.mkₐ K I w)) = Algebra.lmul K (Z → K) g := by
    apply LinearMap.ext
    intro f
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    show e (Ideal.Quotient.mkₐ K I w * e.symm f) = g * f
    rw [he, map_mul, ← he (e.symm f), LinearEquiv.apply_symm_apply]
    rfl
  rw [← LinearEquiv.charpoly_conj e, hconj, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun K Z)]
  have hmat : LinearMap.toMatrix (Pi.basisFun K Z) (Pi.basisFun K Z) (Algebra.lmul K (Z → K) g) =
      Matrix.diagonal g := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    show (g * (Pi.single j (1 : K) : Z → K)) i = Matrix.diagonal g i j
    rw [Matrix.diagonal_apply, Pi.mul_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hmat, Matrix.charpoly_diagonal]
  exact Finset.prod_coe_sort Z (fun φ => X - C (φ w))

end Sep

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenNu =====
section

/-!
# S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point

* `crossVec_ne_zero_of_finrank_ker`: an `m × (m+1)` matrix with kernel of dimension `≤ 1` has a nonzero cofactor vector.
* `crossVec_evMat_ne_zero`: if every element of `L` vanishing at `a_1..a_d` is a multiple of `s ≠ 0`, the evaluation
  matrix of a basis of `L` has a nonzero cofactor vector.
* `exists_dual_sep`, `exists_lift_li`: separating functionals, lifts of a basis of `B/(s)`.
* `NuData.good_ne_zero_of`: the four factors of `good` at `symPt a` from hyperplane, independence and separation data.
* `exists_nuData`: given `Hn ≥ 0` at infinity of degree `d + g`, `s` with exact pole divisor `Hn`, distinct points
  `a_1..a_d` such that `L(Hn) ∩ B` vanishing at them is the line of `s`, and the `d + g` zeros `Z` of `s`, there is
  `D : NuData` with `D.Hn = Hn`, `symPt a D.good ≠ 0` and `D.sec (symPt a) = c • s`, `c ≠ 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section AbsNu

variable {k : Type*} [Field k]

theorem crossVec_ne_zero_of_finrank_ker {m : ℕ} (M : Matrix (Fin m) (Fin (m + 1)) k)
    (hk : finrank k (LinearMap.ker M.mulVecLin) ≤ 1) : crossVec M ≠ 0 := by
  intro hc
  have hsing : ∀ v : Fin (m + 1) → k, ∃ x : Fin (m + 1) → k, x ≠ 0 ∧ x ∈ LinearMap.ker M.mulVecLin ∧
      v ⬝ᵥ x = 0 := by
    intro v
    have hdet : (Matrix.of (Fin.cons v (fun i => M i) : Fin (m + 1) → Fin (m + 1) → k)).det = 0 := by
      rw [det_cons, hc]
      simp
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨x, hx0, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext i
      have := congr_fun hx i.succ
      simpa [Matrix.mulVec] using this
    · have := congr_fun hx 0
      simpa [Matrix.mulVec] using this
  obtain ⟨x0, hx00, hx0k, -⟩ := hsing 0
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hk
  have hu0 : (u : Fin (m + 1) → k) ≠ 0 := by
    intro h0
    obtain ⟨c, hc'⟩ := hu ⟨x0, hx0k⟩
    apply hx00
    have := congrArg Subtype.val hc'
    simp only [Submodule.coe_smul, h0, smul_zero] at this
    exact this.symm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
  obtain ⟨x, hxne, hxk, hxv⟩ := hsing (Pi.single j 1)
  obtain ⟨c, hcx⟩ := hu ⟨x, hxk⟩
  have hx' : x = c • (u : Fin (m + 1) → k) := by
    have := congrArg Subtype.val hcx
    simpa using this.symm
  rw [hx', single_dotProduct, one_mul, Pi.smul_apply, smul_eq_mul] at hxv
  rcases mul_eq_zero.mp hxv with h | h
  · exact hxne (by rw [hx', h, zero_smul])
  · exact hj h

end AbsNu

section GenNu

namespace NuData

end NuData

end GenNu

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkA_Val =====
section

/-!
# Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid

* `restrict_hom_apply`, `mem_comp_domain`, `comp_hom_apply`, `id_hom_apply`: values of partial maps at points.
* `toRationalMap_eq_of_apply`: identity principle (two partial `k`-maps of a reduced lft separated `k`-scheme
  agreeing at the closed points of their common domain define the same rational map);
  `apply_eq_of_toRationalMap_eq`: values do not depend on the representative.
* `DomRat k X`: the monoid of dominant rational `k`-self-maps of `X` (`a * b = a ∘ b`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

section Values

end Values

section Identity

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- Identity principle on closed points for partial `k`-maps. -/
lemma toRationalMap_eq_of_apply {f g : X.PartialMap X} [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))]
    (h : ∀ x (hf : x ∈ f.domain) (hg : x ∈ g.domain), IsClosed {x} → f.hom ⟨x, hf⟩ = g.hom ⟨x, hg⟩) :
    f.toRationalMap = g.toRationalMap := by
  rw [Scheme.PartialMap.toRationalMap_eq_iff,
    Scheme.PartialMap.equiv_iff_of_isSeparated (S := Spec (.of k))]
  have hlft : LocallyOfFiniteType ((f.restrict _ (f.2.inter_of_isOpen_left g.2 f.domain.2)
      inf_le_left).hom ≫ X ↘ Spec (.of k)) := by
    rw [comp_over]
    exact lft_opens _
  refine ext_of_apply_eq (X ↘ Spec (.of k)) Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ ?_
  · intro x _ hx
    refine (restrict_hom_apply _ _ _ _ x).trans (Eq.trans ?_ (restrict_hom_apply _ _ _ _ x).symm)
    exact h _ _ _ (isClosed_val (k := k) _ x hx)
  · exact (HomIsOver.comp_over (f := (f.restrict _ (f.2.inter_of_isOpen_left g.2 f.domain.2)
      inf_le_left).hom) (S := Spec (.of k))).trans (HomIsOver.comp_over (f := (g.restrict _
      (f.2.inter_of_isOpen_left g.2 f.domain.2) inf_le_right).hom) (S := Spec (.of k))).symm

end Identity

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacSymB_Chart =====
section

/-!
# S4-JacSymB, file F1: the affine charts of a curve (L12)

Curve data: a field `F` over `k` with a transcendental `x`. For a finite set `A ⊆ k` the chart ring `B_A` is the integral
closure in `F` of `P_A = k[1/(x - c) : c ∈ A]` (functions regular away from the poles of `x - c`, `c ∈ A`, i.e. on the
preimage of `ℙ¹ ∖ A`). For `c0 ∈ A ⊆ A'` the element `w = ∏_{d ∈ A' \ A} (x - d)/(x - c0)` lies in `P_A`, is a unit of
`P_A'`, and every element of `B_A'` becomes an element of `B_A` after multiplying by a power of `w`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Chart

open Polynomial

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

theorem exists_pow_mul_mem_polyA [DecidableEq k] (hx : Transcendental k x) {A A' : Finset k} {c0 : k} (hc0 : c0 ∈ A)
    {y : F} (hy : y ∈ polyA x A') : ∃ n : ℕ, wt x c0 (A' \ A) ^ n * y ∈ polyA x A := by
  have hw := wt_mem hx hc0 (A' \ A)
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    by_cases hcA : c ∈ A
    · exact ⟨0, by rw [pow_zero, one_mul]; exact uc_mem_polyA x hcA⟩
    · refine ⟨1, ?_⟩
      rw [pow_one, mul_comm]
      exact uc_mul_wt_mem hx hc0 (Finset.mem_sdiff.mpr ⟨hc, hcA⟩)
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, ?_⟩
    rw [mul_add]
    exact Subalgebra.add_mem _ (pow_mul_mem_of_le hw (Nat.le_add_right m n) hm)
      (pow_mul_mem_of_le hw (Nat.le_add_left n m) hn)
  | mul y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact Subalgebra.mul_mem _ hm hn

end Chart

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_ChartDed =====
section

/-!
# S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)

Curve data as in file F1, plus: `F / k⟮x⟯` finite separable. Then `B_{c} = ` integral closure of `k[1/(x - c)] ≅ k[X]`
in `F` is a Dedekind domain, finite over `k[1/(x-c)]`, and not a field; every chart ring `B_A` is a finitely generated
`k`-algebra (`B_A = B_{c0}[1/w]`).
-/

set_option autoImplicit false

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace RamanujanPetersson.JacSym

section ChartDed

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

variable [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F]

theorem fg_chartRing_single (hx : Transcendental k x) (c : k) : (chartRing x {c}).FG := by
  classical
  have key : ∀ P : Subalgebra k F, P = Algebra.adjoin k {uc x c} → ((integralClosure P F).restrictScalars k).FG := by
    intro P hP
    subst hP
    have hfin := finite_integralClosure_uc hx c
    have hfg : (integralClosure (Algebra.adjoin k {uc x c}) F).FG :=
      Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.mp hfin)
    obtain ⟨t, ht⟩ := hfg
    refine ⟨insert (uc x c) t, ?_⟩
    rw [Finset.coe_insert, Set.insert_eq, Algebra.adjoin_union_eq_adjoin_adjoin, ht]
  exact key _ (polyA_singleton x c)

end ChartDed

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacComplete_Syn =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)

* `mobU K c = 1/(X - c)` and the Möbius automorphism `tau K c : K(X) →ₐ[K] K(X)`, `X ↦ 1/(X - c)`
  (`tau_algebraMap`, `tau_X`, `tau_surjective`, `tauEquiv`);
* `SynF K F c`: a type synonym of `F` carrying the function-field package whose coordinate is
  `x' = 1/(x - c)` (`synAlg_apply`, `synAlg_X`), with `FunctionField` and separability transported;
* `synEquiv K F c : F ≃ₐ[K] SynF K F c` and the induced bijection of places `synPlace` preserving `ord`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

section Mob

variable (K : Type*) [Field K]

theorem tau_X (c : K) : tau K c RatFunc.X = mobU K c := by
  rw [← RatFunc.algebraMap_X, tau_algebraMap, aeval_X]

theorem tau_X_inv (c : K) :
    tau K c ((RatFunc.X : RatFunc K)⁻¹ + algebraMap K (RatFunc K) c) = RatFunc.X := by
  rw [map_add, map_inv₀, tau_X, AlgHom.commutes, mobU, JacSym.uc, inv_inv, sub_add_cancel]

theorem tau_surjective (c : K) : Function.Surjective (tau K c) := by
  intro f
  have hp : ∀ p : K[X], algebraMap K[X] (RatFunc K) p =
      tau K c (aeval ((RatFunc.X : RatFunc K)⁻¹ + algebraMap K (RatFunc K) c) p) := fun p => by
    rw [← Polynomial.aeval_algHom_apply (tau K c), tau_X_inv, algebraMap_eq_aeval_X]
  refine ⟨aeval ((RatFunc.X : RatFunc K)⁻¹ + algebraMap K (RatFunc K) c) f.num /
    aeval ((RatFunc.X : RatFunc K)⁻¹ + algebraMap K (RatFunc K) c) f.denom, ?_⟩
  rw [map_div₀, ← hp, ← hp, RatFunc.num_div_denom]

end Mob

section Syn

variable (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F]
  [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] (c : K)

noncomputable instance : Algebra K[X] (SynF K F c) :=
  ((algebraMap (RatFunc K) (SynF K F c)).comp (algebraMap K[X] (RatFunc K))).toAlgebra

instance : IsScalarTower K[X] (RatFunc K) (SynF K F c) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The identification `F ≃ SynF K F c` (the identity map). -/
def synEquiv : F ≃ₐ[K] SynF K F c where
  toFun y := y
  invFun y := y
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem ratAlg_const (a : K) :
    algebraMap (RatFunc K) F (algebraMap K (RatFunc K) a) = algebraMap K F a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
    ← IsScalarTower.algebraMap_apply K K[X] F]

theorem ratAlg_X : algebraMap (RatFunc K) F RatFunc.X = algebraMap K[X] F X := by
  rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply]

instance : IsScalarTower K K[X] (SynF K F c) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap K F a = algebraMap (RatFunc K) F (tau K c (algebraMap K[X] (RatFunc K) (algebraMap K K[X] a)))
    have h1 : tau K c (algebraMap K[X] (RatFunc K) (algebraMap K K[X] a)) =
        algebraMap K[X] (RatFunc K) (algebraMap K K[X] a) := by
      rw [← IsScalarTower.algebraMap_apply K K[X] (RatFunc K), AlgHom.commutes]
    rw [h1, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) F, ← IsScalarTower.algebraMap_apply K K[X] F])

end Syn

section SynPlace

end SynPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Glue =====
section

/-!
# S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)

The charts `Spec Sym^g B_A` (`A` a nonempty finite subset of `k`) form a diagram of open immersions
(`Sym^g B_A' = (Sym^g B_A)[1/N w]`, file SymLoc), and the diagram is locally directed: a prime of `Sym^g B_K` that
avoids `N w_{K,I}` and `N w_{K,J}` avoids `N w_{K,I ∪ J}`, because `w_{K,I} w_{K,J} = w_{K,I ∪ J} w_{K,(I∖K) ∩ (J∖K)}`.
`Sym^g X` is the colimit (Mathlib's locally directed gluing).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace RamanujanPetersson.JacSym

section GlueAlg

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

theorem isUnit_inclusion_wt [DecidableEq k] (hx : Transcendental k x) {A A' : Finset k} (h : A ⊆ A') {c0 : k} (hc0 : c0 ∈ A) :
    IsUnit (Subalgebra.inclusion (chartRing_mono x h) ⟨wt x c0 (A' \ A), wt_mem_chartRing hx hc0 _⟩) :=
  IsUnit.of_mul_eq_one ⟨(wt x c0 (A' \ A))⁻¹, wt_inv_mem_chartRing hx Finset.sdiff_subset c0⟩
    (Subtype.ext (mul_inv_cancel₀ (wt_ne_zero hx c0 _)))

end GlueAlg

section GlueScheme

universe u

end GlueScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_ExistAlg =====
section

/-!
# S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)

Given a ring map `φ : Sym^g B_{c} → K` (`K = Frac O`, `O` a valuation ring) compatible with `μ : k → O`, there is
`d = c + t` such that `φ` extends to `φ' : Sym^g B_{c,d} → K` and `φ' ∘ (Sym^g B_{d} → Sym^g B_{c,d})` lands in `O`.
Proof: `t` from `exists_taylor_integral` applied to `P = φ(E(u_c))`; the Taylor identity `N(1 - t u_c) E(u_d) =
E(u_c)(X + t)` puts the coefficients of `E(u_d)` into `O`; `Sym^g B_d` is integral over them (`exists_monic_genE`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section ExistAlg

open Polynomial

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

variable [DecidableEq k]

theorem wt_pair_eq (hx : Transcendental k x) (c t : k) :
    wt x c ({c, c + t} \ {c}) = 1 - algebraMap k F t * uc x c := by
  by_cases ht : t = 0
  · subst ht
    simp [wt]
  · have hs : ({c, c + t} \ {c} : Finset k) = {c + t} := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · rintro rfl
        exact ⟨Or.inr rfl, fun h => ht (by simpa using h)⟩
    rw [hs, wt_singleton_eq hx, show c - (c + t) = -t by ring, map_neg]
    ring

end ExistAlg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacAlg_Defs =====
section

/-!
# Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)

`A` is an abelian group (in the application `Pic⁰(X̄) = J(F̄_q)`), `π` an additive endomorphism of `A`
(the arithmetic Frobenius) and `deg F` the degree of the endomorphism `F(π_J)` of the Jacobian, for
`F ∈ ℤ[X]`. The fields are (D1)-(D3) of `S4_COREB_ROUTE.md` (reduction F1):
* (D1) `deg` is multiplicative with `deg 1 = 1`;
* (D2) `deg (n • F + G)` is a polynomial in `n ∈ ℤ` of degree `≤ 2g`, and `deg n = n ^ (2g)`;
* (D3) `deg F = 0` iff `Ker F(π)` is infinite, and `deg F = #Ker F(π)` when `p ∤ F(0)`.
Every geometric Core B unit delivers exactly this structure.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ} (D : DegreeData π g p)

theorem deg_intCast (n : ℤ) : D.deg (n : ℤ[X]) = n.natAbs ^ (2 * g) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast, D.deg_natCast, Int.natAbs_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, D.deg_neg, D.deg_natCast, Int.natAbs_neg,
      Int.natAbs_natCast]

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacFrob_Setup =====
section

/-!
# S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`

`kbar = algebraicClosure Fq Ω` (an algebraic closure of `Fq`), `Fbar = F(kbar)` inside `Ω`, with the algebra
structures over `kbar`, `kbar[X]` and `RatFunc kbar` (`X ↦ x`) needed by `JacComplete.Jac kbar Fbar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent

section Setup

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

/-- `F-bar = F · k-bar` inside `Ω`. -/
noncomputable def Fbar : IntermediateField F Ω := IntermediateField.adjoin F (kbar Fq Ω : Set Ω)

section FF

end FF

end Setup

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_SigPl =====
section

/-!
# S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`

* `frK : k-bar ≃+* k-bar`, `c ↦ c ^ q`; `ratFr ρ` and `oinfMap ρ`: a ring endomorphism `ρ` of `K`
  acting coefficientwise on `K(x)` and on `O_∞(K)`;
* `sigRfin, sigRinf`: the arithmetic Frobenius `σ` preserves `Rfin` and `Rinf` (semilinearly);
* `sigPl : Place ≃ Place` with `ord_sigPl : (sigPl P).ord f = P.ord (σ⁻¹ f)` (so `sigPl = σ_*`);
* `sigD := Finsupp.domCongr sigPl` with `div_sig : div (σ f) = sigD (div f)` and `deg_sigD`;
* `sigPic : PicK ≃+ PicK` with `sigPic_mk`, `degPicK_sigPic`, `sigPic_mem_Pic0K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places RamanujanPetersson.JacComplete

section Generic

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]

theorem ratFr_algebraMap (ρ : K →+* K) (p : K[X]) :
    ratFr ρ (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (p.map ρ) := by
  have h := ratFr_div ρ p 1
  rwa [map_one, div_one, Polynomial.map_one, map_one, div_one] at h

end Generic

section Frob

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω]

theorem frK_apply (c : kbar Fq Ω) : frK Fq Ω c = c ^ Fintype.card Fq := rfl

end Frob

section Transport

end Transport

section SigPl

end SigPl

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrR =====
section

/-!
# S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`

* generic: `ratHom ρ : K(x) →+* K'(x)`, `oinfHom ρ`, `gen_comp_poly/rat/oinf`, `gen_int_fin/inf`
  (a map of function fields compatible with `ρ` on constants and fixing `x` preserves integrality);
* `incL j : Lc (lev j) →+* k-bar`, `incF j : Fc (lev j) →+* F-bar`;
* `finR j : Rfin (Fc (lev j)) →+* Rfin (F-bar)`, `infR j` likewise (injective);
* **`exists_finR`, `exists_infR`**: every element of `Rfin (F-bar)` (`Rinf (F-bar)`) comes from a level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section Gen

variable {K K' : Type*} [Field K] [Field K'] [DecidableEq (RatFunc K)] [DecidableEq (RatFunc K')]
variable {L L' : Type*} [Field L] [Field L'] [Algebra K L] [Algebra K[X] L] [Algebra (RatFunc K) L]
  [IsScalarTower K[X] (RatFunc K) L] [IsScalarTower K K[X] L]
  [Algebra K' L'] [Algebra K'[X] L'] [Algebra (RatFunc K') L']
  [IsScalarTower K'[X] (RatFunc K') L'] [IsScalarTower K' K'[X] L']

theorem ratHom_algebraMap (ρ : K →+* K') (p : K[X]) :
    ratHom ρ (algebraMap K[X] (RatFunc K) p) = algebraMap K'[X] (RatFunc K') (p.map ρ) := by
  have h := ratHom_div ρ p 1
  rwa [map_one, div_one, Polynomial.map_one, map_one, div_one] at h

end Gen

section Lev

end Lev

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacDivisors_K =====
section

/-!
# S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `ord_inv'`, `ord_zpow`, `ord_prod_zpow`: `ord` turns finite products of powers into sums.
* `exists_isOpen_eq_zero_of_specializes`: a cycle vanishing at every generalization of `x` vanishes near `x`.
* `exists_uniformizer`: for a codimension-one generalization `z` of `x = fromSpec y` with `O_x` a UFD there is
  a section `r` with `ord_w r = δ_{wz}` at every codimension-one generalization `w` of `x`.
* `exists_locally_principal`: a Weil divisor equals `div f` on a neighbourhood of a point with factorial stalk.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

variable {X : Scheme.{u}}

section
variable [IsIntegral X] [IsLocallyNoetherian X]

lemma ord_prod_zpow {ι : Type*} (s : Finset ι) (g : ι → X.functionField) (n : ι → ℤ)
    (hg : ∀ i ∈ s, g i ≠ 0) (z : X) :
    Scheme.ord (∏ i ∈ s, g i ^ n i) z = ∑ i ∈ s, n i * Scheme.ord (g i) z := by
  classical
  revert hg
  refine Finset.induction_on s ?_ ?_
  · intro _; simp [ord_one]
  · intro a s ha ih hg
    have hga := hg a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Scheme.ord_mul (zpow_ne_zero _ hga)
      (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs i hi)), ord_zpow hga, ih hs]

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IsogDegA_FF =====
section

/-!
# S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)

For a dominant morphism `f : X ⟶ Y` of irreducible schemes, `f` sends the generic point to the
generic point, so the stalk map at the generic point gives `ffMap f : K(Y) ⟶ K(X)` (the pull-back
`f^*`). `degree f = [K(X) : f^* K(Y)]` for dominant `f` and `0` otherwise. It is multiplicative
on dominant pairs, `degree (𝟙 X) = 1`, and `degree = sepdeg * insepdeg` with `insepdeg = q ^ e`.
The algebra structure `ffAlgebra f` is never a global instance (endomorphisms have `X = Y`).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace RamanujanPetersson.IsogDegA

/-- `[K(X) : f^* K(Y)]` for a dominant morphism. -/
noncomputable def degDom {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsDominant f] : ℕ :=
  @Module.finrank Y.functionField X.functionField _ _ (ffAlgebra f).toModule

open Classical in
/-- The degree: `[K(X) : f^* K(Y)]` for dominant `f`, and `0` otherwise. -/
noncomputable def degree {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] : ℕ :=
  if _h : IsDominant f then degDom f else 0

theorem isScalarTower_ffAlgebra {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IrreducibleSpace X] [IrreducibleSpace Y] [IrreducibleSpace Z] [IsDominant f]
    [IsDominant g] :
    letI := ffAlgebra f; letI := ffAlgebra g; letI := ffAlgebra (f ≫ g)
    IsScalarTower Z.functionField Y.functionField X.functionField := by
  letI := ffAlgebra f; letI := ffAlgebra g; letI := ffAlgebra (f ≫ g)
  apply IsScalarTower.of_algebraMap_eq'
  simp only [RingHom.algebraMap_toAlgebra, ffMap_comp, CommRingCat.hom_comp]

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_JacDivisors_O =====
section

/-!
# S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `exists_specMap_of_range`: a morphism `Spec R ⟶ Y` with image in an affine open `W` factors through `Spec Γ(Y, W)`.
* `specMap_cancel`: `Spec K ⟶ Spec R` is an epimorphism onto affine targets when `R ⟶ K` is injective.
* `mem_domain_of_lift`: a lift `Spec 𝒪_x ⟶ Y` of the generic germ of a partial map puts `x` in the domain.
* `mem_domain_of_range` (E4): over an affine base, if the generic ring map `Γ(Y, W) ⟶ K(X)` of a partial map lands in
  `𝒪_x`, the rational map is defined at `x`.
* `exists_not_mem_of_not_mem_domain` (E5, Hartogs): at a factorial point `p` outside the domain there is a
  codimension-one generalization `ζ` of `p` that the map does not send into `W`.
* `mem_domain_of_coheight_le_one` (E1'): into a proper target, points of codimension at most one are in the domain.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

section

end

section
variable {X Y : Scheme.{u}} {A : CommRingCat.{u}} (sX : X ⟶ Spec A) (sY : Y ⟶ Spec A)

/-- E4: over an affine base, if the generic ring map `θ : Γ(Y, W) ⟶ K(X)` of `f` lands in `𝒪_x`, the rational
map of `f` is defined at `x`. -/
theorem mem_domain_of_range [IsIntegral X] [LocallyOfFiniteType sY] (f : X.PartialMap Y)
    (hf : f.hom ≫ sY = f.domain.ι ≫ sX) (hη : genericPoint X ∈ f.domain) {W : Y.Opens}
    (hW : IsAffineOpen W) (θ : Γ(Y, W) ⟶ X.presheaf.stalk (genericPoint X))
    (hθ : f.fromSpecStalkOfMem hη = Spec.map θ ≫ hW.fromSpec) (x : X)
    (hx : ∀ a, θ a ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) :
    x ∈ f.toRationalMap.domain := by
  have hgx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hinj : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
    IsFractionRing.injective _ _
  choose σ hσ using hx
  let σ' : Γ(Y, W) →+* X.presheaf.stalk x :=
    { toFun := σ
      map_one' := hinj (by rw [hσ, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hσ, map_mul, map_mul, hσ, hσ])
      map_zero' := hinj (by rw [hσ, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hσ, map_add, map_add, hσ, hσ]) }
  have hcomp : CommRingCat.ofHom σ' ≫
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) = θ := by
    ext a
    exact hσ a
  let l : Spec (X.presheaf.stalk x) ⟶ Y := Spec.map (CommRingCat.ofHom σ') ≫ hW.fromSpec
  have hl' : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ l =
      f.fromSpecStalkOfMem hη := by
    rw [hθ, ← hcomp, Spec.map_comp, Category.assoc]
    rfl
  have hsq : f.fromSpecStalkOfMem hη ≫ sY =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        (X.fromSpecStalk x ≫ sX) := by
    rw [Scheme.PartialMap.fromSpecStalkOfMem, Category.assoc, hf, ← Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι, ← Category.assoc]
    change _ = (Spec.map (X.presheaf.stalkSpecializes hgx) ≫ X.fromSpecStalk x) ≫ sX
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hl : l ≫ sY = X.fromSpecStalk x ≫ sX := by
    refine specMap_cancel (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) hinj ?_
    rw [← Category.assoc, hl', hsq]
  exact mem_domain_of_lift sX sY f hη x l hl hl'

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_ThetaSquare_CPull =====
section

/-!
# S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)

For `f : C ⟶ Y` between integral locally Noetherian schemes, `Y` locally factorial, and a Weil divisor `D` on `Y`
whose support avoids `ξ = f (η_C)` (`Avoid f D`), the local equations of `D` are units at `ξ`, so they pull back to
`K(C)` through the stalk map at `η_C`; `cpull f D` is the cycle `x ↦ ord_x (f^* (locEq D (f x)))`.
* `fpull f`: rational functions regular at `ξ` pulled back to `K(C)`; `fpull_algebraMap_at`: on `O_{Y, f x}` it is
  the stalk map at `x`.
* `cpull`, `cpull_apply`, `cpull_eq_of` (any local equation), `cpull_add`, `cpull_div`, `cpull_eq_zero_of` (off the
  support), `cpull_nonneg` and `cpull_pos` (effective divisors), `cpull_comp` (`f ≫ φ` with `φ` dominant).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaSquare

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.JacDivisors
  RamanujanPetersson.IsogDegA

universe u

section

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y] (f : C ⟶ Y)

lemma fpull_mul_at (x : C) (u : Y.presheaf.stalk (f (genericPoint C))) (w : Y.presheaf.stalk (f x)) :
    fpull f (algebraMap _ Y.functionField u * algebraMap _ Y.functionField w) =
      fpull f (algebraMap _ Y.functionField u) * algebraMap _ C.functionField ((f.stalkMap x).hom w) := by
  rw [← algebraMap_stalkSpecializes (xi_specializes f x) w, fpull_mul, ← fpull_algebraMap_at f x w,
    algebraMap_stalkSpecializes]

end

section

end

section
variable {C Y Z : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [IsIntegral Z] [IsLocallyNoetherian Z]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
  [∀ z : Z, UniqueFactorizationMonoid (Z.presheaf.stalk z)] (f : C ⟶ Y) (φ : Y ⟶ Z) [IsDominant φ]

lemma fpull_ffMap (u : Z.presheaf.stalk (φ (f (genericPoint C)))) :
    fpull f ((ffMap φ).hom (algebraMap _ Z.functionField u)) =
      fpull (f ≫ φ) (algebraMap _ Z.functionField u) := by
  rw [ffMap_algebraMap, fpull_algebraMap]
  refine Eq.trans ?_ (fpull_algebraMap (f ≫ φ) u).symm
  rw [Scheme.Hom.stalkMap_comp]
  rfl

end

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Det =====
section

/-!
# S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
General facts on `fpull` (pull-back of rational functions regular at `f (η_C)`):
* `algebraMap_generic`, `fpull_id`;
* `fpull_fpull`: pulling back twice through stalks;
* **`fpull_det`**: the determinant of a matrix of pulled-back functions is regular at `ℓ (η_C)` and its
  pull-back along `ℓ` is the determinant of the composite pull-backs; `fpull_det_eq`;
* `isUnit_of_stalkMap_ne_zero`, **`avoid_div_of_isUnit`** (for `cpull_div`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory Order Topology RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare

universe u

section Gen

variable {C P X : Scheme.{u}} [IsIntegral C] [IsIntegral P] [IsIntegral X]

variable (ℓ : C ⟶ P)

/-- Pulling back twice through the stalk at `ℓ (η_C)`. -/
lemma fpull_fpull (z : P ⟶ X) (g : X.functionField)
    (hg : ∃ w : X.presheaf.stalk ((ℓ ≫ z) (genericPoint C)), algebraMap _ X.functionField w = g) :
    ∃ v : P.presheaf.stalk (ℓ (genericPoint C)), algebraMap _ P.functionField v = fpull z g ∧
      (ℓ.stalkMap (genericPoint C)).hom v = fpull (ℓ ≫ z) g := by
  obtain ⟨w, rfl⟩ := hg
  refine ⟨(z.stalkMap (ℓ (genericPoint C))).hom w, (fpull_algebraMap_at z (ℓ (genericPoint C)) w).symm, ?_⟩
  rw [fpull_algebraMap, Scheme.Hom.stalkMap_comp]
  rfl

end Gen

section Av

end Av

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_IsogDegA_Trans =====
section

/-!
# S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`

`A : Over (Spec k)` with `[GrpObj A]`. For a `k`-point `a : 𝟙_ ⟶ A`, `transl A a = 𝟙 A * (toUnit A ≫ a)`
is right translation by `a`, an automorphism of `A` over `k`. A homomorphism `φ` intertwines
`transl a` and `transl (a ≫ φ)`. With `k` algebraically closed and `A` locally of finite type,
`pt c = c.left (closed point)` identifies `k`-points with closed points, and translations act
transitively on closed points.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IsogDegA

section Group

end Group

section Points

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem transl_pt [GrpObj A] (c a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (transl A a).left (pt A c) = pt A (c * a) := by
  rw [← pt_comp, point_comp_transl, pt]

variable [IsAlgClosed k] [LocallyOfFiniteType A.hom]

/-- Translations act transitively on closed points. -/
theorem exists_transl_eq [GrpObj A] (z₁ z₂ : A.left) (h₁ : IsClosed {z₁}) (h₂ : IsClosed {z₂}) :
    ∃ a, (transl A a).left z₁ = z₂ := by
  obtain ⟨c₁, rfl⟩ := exists_pt_eq A z₁ h₁
  obtain ⟨c₂, rfl⟩ := exists_pt_eq A z₂ h₂
  exact ⟨c₁⁻¹ * c₂, by rw [transl_pt, mul_inv_cancel_left]⟩

end Points

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IntersectA_Gen =====
section

/-!
# S4-IntersectA, file Gen: translates in general position (L31 existence)

`A : Over (Spec k)` a group scheme, `k` algebraically closed, `A` locally of finite type.
Left translations `ltransl A w` move `k`-points by `w * _`. For a point `y` and a proper closed `D`,
the right translation parameters `a` with `(transl A a).left y ∈ D` have their points in a proper
closed set (`exists_open_good`); with `A` irreducible, finitely many points can be moved off `D` by one
`a` (`exists_good`). Combined with the dimension count of file Top: for `g` closed subschemes `D i`
with proper supports on `A` of dimension `≤ g`, some translates meet in a finite set of closed points
(`exists_finite_support`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory TopologicalSpace

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

section Left

end Left

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [LocallyOfFiniteType A.hom]

/-- The translation parameters moving `y` into a proper closed `D` lie in a proper closed set. -/
theorem exists_open_good (y : A.left) (D : Set A.left) (hD : IsClosed D) (hne : D ≠ Set.univ) :
    ∃ U : Set A.left, IsOpen U ∧ U.Nonempty ∧ ∀ a, pt A a ∈ U → (transl A a).left y ∉ D := by
  let B : Set A.left := ⋂ (w) (_ : pt A w ∈ closure {y}), (ltransl A w).left ⁻¹' D
  have hB : IsClosed B :=
    isClosed_iInter fun w => isClosed_iInter fun _ => hD.preimage (ltransl A w).left.continuous
  refine ⟨Bᶜ, hB.isOpen_compl, ?_, ?_⟩
  · obtain ⟨w₀, hw₀⟩ := exists_pt_mem A (closure {y}) isClosed_closure.isLocallyClosed
      ⟨y, subset_closure rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y ∉ D := by
      by_contra h
      push_neg at h
      exact hne (Set.eq_univ_of_forall h)
    have := isIso_ltransl_left A w₀
    obtain ⟨x, rfl⟩ := (ltransl A w₀).left.surjective y
    exact ⟨x, fun hx => hy (Set.mem_iInter₂.1 hx w₀ hw₀)⟩
  · intro a ha hbad
    apply ha
    refine Set.mem_iInter₂.2 fun w hw => ?_
    show (ltransl A w).left (pt A a) ∈ D
    rw [ltransl_pt, ← transl_pt]
    have h1 := map_mem_closure (t := D) (transl A a).left.continuous hw
      (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hbad)
    rwa [hD.closure_eq] at h1

end Generic

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_Fam =====
section

/-!
# S4-IntersectA, file Fam: the family of translated intersections over `A^g`

`Pw A n = A ⊗ ⋯ ⊗ A` (`n` factors) in `Over (Spec k)`, with projections `proj A n i` and the point
`ptOf A n a` with coordinates `a`. Over `P = Pw A g` the family `famI A D` on `A ⊗ P` is cut out by
the pullbacks of the `D i` along `μᵢ(x, c) = x * cᵢ`. Its fibre over a `k`-point `c` of `P` is the
intersection `Zid A D (c ≫ proj A g ·)` of the translates (`comap_famI`, `isPullback_fibre`).
`len A J` is the length of a closed subscheme `J` of `A`: the rank of `J → Spec k`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

section Pow

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem ptOf_proj (n : ℕ) (a : Fin n → (𝟙_ (Over (Spec (.of k))) ⟶ A)) (i : Fin n) :
    ptOf A n a ≫ proj A n i = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rw [proj_last]; exact ptOf_succ_snd A n a
    | cast j =>
      rw [proj_castSucc]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ proj A n j) (ptOf_succ_fst A n a))).trans (ih _ j)

theorem ptOf_comp_proj (n : ℕ) (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A n) :
    ptOf A n (fun i => c ≫ proj A n i) = c := by
  induction n with
  | zero => exact toUnit_unique _ _
  | succ n ih =>
    refine CartesianMonoidalCategory.hom_ext (X := Pw A n) (Y := A) _ _ ?_ ?_
    · have h : Fin.init (fun i => c ≫ proj A (n + 1) i) =
          fun j => (c ≫ fst (Pw A n) A) ≫ proj A n j := by
        funext j
        simp only [Fin.init, proj_castSucc]
        exact (Category.assoc _ _ _).symm
      exact (ptOf_succ_fst A n _).trans (by rw [h, ih]; rfl)
    · exact (ptOf_succ_snd A n _).trans (congrArg (c ≫ ·) (proj_last A n))

end Pow

section Family

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

theorem comap_famI {g : ℕ} (D : Fin g → A.left.IdealSheafData)
    (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g) :
    (famI A D).comap (sec A c).left = Zid A D (fun i => c ≫ proj A g i) := by
  rw [famI, Zid, (Scheme.IdealSheafData.map_gc (sec A c).left).l_iSup]
  refine iSup_congr fun i => ?_
  try dsimp only
  rw [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, sec_mu]

/-- The family over `A^g`: the subscheme `famI` mapped to the parameter space. -/
noncomputable def famP {g : ℕ} (D : Fin g → A.left.IdealSheafData) :
    (famI A D).subscheme ⟶ (Pw A g).left :=
  (famI A D).subschemeι ≫ (snd A (Pw A g)).left

/-- The fibre of the family over `c` is the subscheme `(famI A D).comap (sec A c)` over `Spec k`. -/
theorem isPullback_fibre {g : ℕ} (D : Fin g → A.left.IdealSheafData)
    (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g) :
    IsPullback (((famI A D).comapIso (sec A c).left).hom ≫ pullback.snd _ _)
      (((famI A D).comap (sec A c).left).subschemeι ≫ A.hom) (famP A D) c.left := by
  have s : IsPullback ((famI A D).comap (sec A c).left).subschemeι
      (((famI A D).comapIso (sec A c).left).hom ≫ pullback.snd _ _) (sec A c).left
      (famI A D).subschemeι :=
    IsPullback.of_iso_pullback ⟨by
      rw [Category.assoc, ← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]⟩ _
      (Scheme.IdealSheafData.comapIso_hom_fst _ _) rfl
  exact s.flip.paste_vert (isPullback_sec A c)

end Family

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_PwInst =====
section

/-!
# S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it

`A^n` is proper over `k`, integral (`isIntegral_pullback`) and locally Noetherian; `A` is a
Noetherian space. The family `famP A D` is proper, and its fibre over the point with coordinates
`a0` is finite once the intersection `Zid A D a0` has finite support (`finite_fibre`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

variable [GrpObj A]

theorem isProper_famP [IsProper A.hom] {g : ℕ} (D : Fin g → A.left.IdealSheafData) :
    IsProper (famP A D) := by
  change IsProper ((famI A D).subschemeι ≫ pullback.snd A.hom (Pw A g).hom)
  infer_instance

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectB_Sym =====
section

/-!
# S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)

`liftPw` builds maps into `A^n` from their coordinates (`liftPw_proj`, `Pw_hom_ext`).
`inum_eq_of_reparam`: an automorphism `ψ` of the parameter space `A^g` that carries the translated
intersections of `D'` to those of `D` gives `inum D' = inum D`. Applied to coordinate permutations
(`inum_perm`) and coordinatewise translations (`inum_shift`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Lift

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem permPw_proj (g : ℕ) (σ : Equiv.Perm (Fin g)) (j : Fin g) :
    permPw A g σ ≫ proj A g j = proj A g (σ.symm j) :=
  liftPw_proj A g _ j

theorem shiftPw_proj (g : ℕ) (b : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A)) [GrpObj A] (j : Fin g) :
    shiftPw A g b ≫ proj A g j = proj A g j ≫ transl A (b j) :=
  liftPw_proj A g _ j

end Lift

section Reparam

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

theorem support_comap_transl_ne_top (I : A.left.IdealSheafData) (hI : I.support ≠ ⊤)
    (b : 𝟙_ (Over (Spec (.of k))) ⟶ A) : (I.comap (transl A b).left).support ≠ ⊤ := by
  intro h
  apply hI
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : (transl A b).left ((transl A b⁻¹).left x) = x := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, transl_comp_transl, _root_.inv_mul_cancel,
      transl_one]
    rfl
  have hy : (transl A b⁻¹).left x ∈ (I.comap (transl A b).left).support := by
    rw [h]; exact Set.mem_univ _
  rw [Scheme.IdealSheafData.support_comap] at hy
  rw [← hx]
  exact hy

end Reparam

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Aff =====
section

/-!
# S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)

* `exists_affine_mem`: on a group scheme, any finite set of points lies in one affine open.
* `algV`, `algV_spec`: the `k`-algebra structure on sections over an affine open.
* `len_eq_finrank`: a closed subscheme with finite support inside an affine open `V` has
  `len = finrank_k (Γ(V) ⧸ J(V))`, and this quotient is finite over `k`.
* `comap_mul_of_isIso`: pulling back ideal sheaves along an isomorphism preserves products.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Aff

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- Translations are isomorphisms (as in `IsogDegA_QF`, which this file does not import). -/
theorem isIso_translL [GrpObj A] (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) : IsIso (transl A a).left :=
  ⟨⟨(transl A a⁻¹).left, by
    rw [← Over.comp_left, transl_comp_transl, _root_.mul_inv_cancel, transl_one, Over.id_left], by
    rw [← Over.comp_left, transl_comp_transl, _root_.inv_mul_cancel, transl_one, Over.id_left]⟩⟩

end Aff

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Add =====
section

/-!
# S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)

For a locally principal `I'` (`IsLocPrin`), `(I I' · E) = (I · E) + (I' · E)`.
Proof (slice trick): pick a `k`-point `c*` of `A^(n+1)` where all three intersections are generic,
freeze its last `n` coordinates (intersection `C`), and move the first coordinate inside the slice
so that the translate of `supp I'` avoids the finitely many associated points of `C`; then
`len_mul` applies.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Slice

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

theorem slice_proj_zero {n : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A (n + 1)) :
    slice A c ≫ proj A (n + 1) 0 = 𝟙 A := by
  rw [slice, liftPw_proj, Fin.cons_zero]

theorem slice_proj_succ {n : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A (n + 1)) (j : Fin n) :
    slice A c ≫ proj A (n + 1) j.succ = toUnit A ≫ c ≫ proj A (n + 1) j.succ := by
  rw [slice, liftPw_proj, Fin.cons_succ]

end Slice

section B3

end B3

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_JacDivisors_P =====
section

/-!
# S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
For `V G : Over (Spec k)` with `G` a group object and a partial map `f : V ⇀ G` over `k` with domain `D`:
* `sqOpen D = pr₁⁻¹ D ∩ pr₂⁻¹ D ⊆ V ×_k V` and `quotHom f = (f ∘ pr₁) · (f ∘ pr₂)⁻¹ : sqOpen D ⟶ G` over `k`;
  `quotPM f` is the corresponding partial map `V ×_k V ⇀ G`.
* `quotHom_diag`: `Φ(Δ v) = e` (the unit point of `G`) for `v ∈ D`.
* `diag_mem_domain` (E8): if `D` contains every point of codimension at most one, `V ×_k V` is integral and locally
  Noetherian, and the stalk of `V ×_k V` at `Δ x` is factorial, then `Φ` is defined at `Δ x`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology MonoidalCategory MonObj CartesianMonoidalCategory

universe u

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

variable [GrpObj G]

/-- `Φ(Δ v)` is the unit point of `G` for `v ∈ D`. -/
lemma quotHom_diag (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom)
    {v : V.left} (hv : v ∈ f.domain) :
    (quotHom f hf).left ⟨(diag V).left v, diag_mem hv⟩ = η[G].left (default : Spec (.of k)) := by
  let D' : Over (Spec (.of k)) := Over.mk (f.domain.ι ≫ V.hom)
  let fD : D' ⟶ G := Over.homMk f.hom hf
  let δ : D' ⟶ sqOver f.domain :=
    Over.homMk ((diag V).left.resLE (sqOpen f.domain) f.domain (diag_le _)) (by
      change _ ≫ (sqOpen f.domain).ι ≫ (V ⊗ V).hom = f.domain.ι ≫ V.hom
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w (diag V)])
  have h1 : δ ≫ prRes f hf (fst V V) (sqOpen_le_fst _) = fD := by
    apply Over.OverMorphism.ext
    change (diag V).left.resLE _ _ _ ≫ (fst V V).left.resLE _ _ _ ≫ f.hom = f.hom
    rw [← Category.assoc, diag_resLE_pr _ _ (lift_fst _ _), Category.id_comp]
  have h2 : δ ≫ prRes f hf (snd V V) (sqOpen_le_snd _) = fD := by
    apply Over.OverMorphism.ext
    change (diag V).left.resLE _ _ _ ≫ (snd V V).left.resLE _ _ _ ≫ f.hom = f.hom
    rw [← Category.assoc, diag_resLE_pr _ _ (lift_snd _ _), Category.id_comp]
  have h : δ ≫ quotHom f hf = 1 := by
    rw [quotHom, comp_mul, GrpObj.comp_inv, h1, h2, mul_inv_cancel]
  have hδ : δ.left ⟨v, hv⟩ = ⟨(diag V).left v, diag_mem hv⟩ := by
    apply Subtype.ext
    change ((diag V).left.resLE (sqOpen f.domain) f.domain (diag_le _) ≫ (sqOpen f.domain).ι) ⟨v, hv⟩ = _
    rw [Scheme.Hom.resLE_comp_ι]
    rfl
  rw [← hδ]
  change (δ ≫ quotHom f hf).left ⟨v, hv⟩ = _
  rw [h, Hom.one_def]
  change η[G].left ((toUnit D').left ⟨v, hv⟩) = _
  congr 1
  exact @Subsingleton.elim (Spec (.of k)) _ _ _

lemma quotPM_comp [IrreducibleSpace (V ⊗ V).left] [IrreducibleSpace V.left]
    (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom) :
    (quotPM f hf).hom ≫ G.hom = (quotPM f hf).domain.ι ≫ (V ⊗ V).hom :=
  Over.w (quotHom f hf)

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_Q =====
section

/-!
# S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
For `V G : Over (Spec k)` (`k` algebraically closed), `G` a group object and `f : V ⇀ G` a partial map over `k`:
* `mem_domain_of_slice`: if `a ∈ dom f` is a `k`-point and the difference map `Φ(v, w) = f(v) f(w)⁻¹` is defined at
  `(x, a)`, then `f` extends to `x` (`v ↦ Φ(v, a) · f(a)` near `x`).
* `mem_domain_of_isClosed`: if `Φ` is defined at `Δ x` and `x` is closed, then `f` extends to `x`.
* `domain_eq_top` (E10): if `V` and `V ×_k V` are integral, locally Noetherian with factorial stalks, `V` is of finite type
  and `G` is separated, locally of finite type and satisfies the existence part of the valuative criterion (e.g. proper),
  then every rational map `V ⤏ G` over `k` is defined everywhere.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Limits Order Topology MonoidalCategory MonObj CartesianMonoidalCategory

universe u

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

variable [GrpObj G]

/-- E9 (slice step): if `a` is a `k`-point in the domain of `f` and the difference map `Φ` is defined at `(x, a)`,
then `f` extends to `x`. -/
theorem mem_domain_of_slice [IrreducibleSpace V.left] [IsReduced (V ⊗ V).left]
    [IrreducibleSpace (V ⊗ V).left] [G.left.IsSeparated]
    (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom)
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ V) (ha : IsogDegA.pt V a ∈ f.domain) {x : V.left}
    (hx : (slice a).left x ∈ (quotPM f hf).toRationalMap.domain) : x ∈ f.toRationalMap.domain := by
  let Φ' := (quotPM f hf).toRationalMap.toPartialMap
  have hΦ' : Φ'.hom ≫ G.hom = Φ'.domain.ι ≫ (V ⊗ V).hom :=
    toPartialMap_comp (V ⊗ V).hom G.hom (quotPM f hf) (quotPM_comp f hf)
  have hsq : sqOpen f.domain ≤ Φ'.domain := (quotPM f hf).le_domain_toRationalMap
  have hsD : f.domain ≤ (slice a).left ⁻¹ᵁ sqOpen f.domain := slice_le a f.domain ha
  let N : V.left.Opens := (slice a).left ⁻¹ᵁ Φ'.domain
  have hDN : f.domain ≤ N := fun v hv => hsq (hsD hv)
  let D' : Over (Spec (.of k)) := Over.mk (f.domain.ι ≫ V.hom)
  let N' : Over (Spec (.of k)) := Over.mk (N.ι ≫ V.hom)
  let P' : Over (Spec (.of k)) := Over.mk (Φ'.domain.ι ≫ (V ⊗ V).hom)
  let fD : D' ⟶ G := Over.homMk f.hom hf
  let ΦO : P' ⟶ G := Over.homMk Φ'.hom hΦ'
  let sN : N' ⟶ P' := Over.homMk ((slice a).left.resLE Φ'.domain N le_rfl) (by
    change _ ≫ Φ'.domain.ι ≫ (V ⊗ V).hom = N.ι ≫ V.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w (slice a)])
  have hrange : Set.range a.left ⊆ Set.range f.domain.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    have hp : p = IsogDegA.pt0 k := @Subsingleton.elim (Spec (.of k)) _ _ _
    subst hp
    exact ha
  let aD : 𝟙_ (Over (Spec (.of k))) ⟶ D' := Over.homMk (IsOpenImmersion.lift f.domain.ι a.left hrange) (by
    change _ ≫ f.domain.ι ≫ V.hom = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w a])
  let c : 𝟙_ (Over (Spec (.of k))) ⟶ G := aD ≫ fD
  let Ψ : N' ⟶ G := sN ≫ ΦO * (toUnit N' ≫ c)
  let iD : D' ⟶ N' := Over.homMk (V.left.homOfLE hDN) (by
    change _ ≫ N.ι ≫ V.hom = f.domain.ι ≫ V.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])
  let δ : D' ⟶ sqOver f.domain := Over.homMk ((slice a).left.resLE (sqOpen f.domain) f.domain hsD) (by
    change _ ≫ (sqOpen f.domain).ι ≫ (V ⊗ V).hom = f.domain.ι ≫ V.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w (slice a)])
  have h1 : δ ≫ prRes f hf (fst V V) (sqOpen_le_fst _) = fD := by
    apply Over.OverMorphism.ext
    change (slice a).left.resLE _ _ _ ≫ (fst V V).left.resLE _ _ _ ≫ f.hom = f.hom
    rw [← Category.assoc, resLE_comp_resLE _ _ _ (lift_fst _ _), Category.id_comp]
  have h2 : δ ≫ prRes f hf (snd V V) (sqOpen_le_snd _) = toUnit D' ≫ c := by
    apply Over.OverMorphism.ext
    change (slice a).left.resLE _ _ _ ≫ (snd V V).left.resLE _ _ _ ≫ f.hom =
      (toUnit D').left ≫ IsOpenImmersion.lift f.domain.ι a.left hrange ≫ f.hom
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono f.domain.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
      ← Over.comp_left, lift_snd, Over.comp_left, ← Category.assoc]
    congr 1
  have hres : (V ⊗ V).left.homOfLE hsq ≫ Φ'.hom = (quotPM f hf).hom :=
    (quotPM f hf).toPartialMap_toRationalMap_restrict
  have hfΦ : iD ≫ sN ≫ ΦO = δ ≫ quotHom f hf := by
    apply Over.OverMorphism.ext
    change V.left.homOfLE hDN ≫ (slice a).left.resLE Φ'.domain N le_rfl ≫ Φ'.hom =
      (slice a).left.resLE (sqOpen f.domain) f.domain hsD ≫ (quotPM f hf).hom
    rw [← hres, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono Φ'.domain.ι]
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc]
  have hΨ : iD ≫ Ψ = fD := by
    change iD ≫ (sN ≫ ΦO * (toUnit N' ≫ c)) = fD
    rw [comp_mul, hfΦ, ← Category.assoc, comp_toUnit, quotHom, comp_mul, GrpObj.comp_inv, h1, h2,
      inv_mul_cancel_right]
  let g : V.left.PartialMap G.left :=
    ⟨N, N.isOpen.dense ⟨_, hDN f.dense_domain.nonempty.choose_spec⟩, Ψ.left⟩
  have heq : g.equiv f := by
    refine ⟨f.domain, f.dense_domain, hDN, le_rfl, ?_⟩
    simp only [Scheme.PartialMap.restrict_hom, Scheme.homOfLE_rfl, Category.id_comp]
    exact congrArg (fun φ => φ.left) hΨ
  exact Scheme.RationalMap.mem_domain.mpr ⟨g, hx, Scheme.PartialMap.toRationalMap_eq_iff.mpr heq⟩

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_F =====
section

/-!
# S4-JacDivisors F (O8: finite free resolutions)
* `HasFFR A n M`: `M` has a resolution of length `n` by finite free `A`-modules.
* `hasFFR_of_hasPDLT`: over a Noetherian local ring, a finite module of finite projective
  dimension has a finite free resolution.
* `hasFFR_of_isLocalizedModule`: finite free resolutions localize.
* `isStablyFree_of_hasFFR`: a projective module with a finite free resolution is stably free.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal
open scoped TensorProduct

universe u

section Basic

end Basic

/-- A projective module with a finite free resolution is stably free. -/
theorem isStablyFree_of_hasFFR {A : Type u} [CommRing A] :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M] [Module.Projective A M],
      HasFFR A n M → Module.IsStablyFree A M := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ hM
    obtain ⟨_, _⟩ := hasFFR_zero_iff.mp hM
    infer_instance
  | succ n ih =>
    intro M _ _ _ hM
    obtain ⟨F, _, _, _, _, f, hf, hK⟩ := hasFFR_succ_iff.mp hM
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hfs (m : M) : f (s m) = m := LinearMap.congr_fun hs m
    let K := LinearMap.ker f
    let r : F →ₗ[A] K := (LinearMap.id - s ∘ₗ f).codRestrict K (fun y =>
      LinearMap.mem_ker.mpr (by simp [hfs]))
    have hr : r ∘ₗ K.subtype = LinearMap.id := by
      ext k
      simp [r, LinearMap.mem_ker.mp k.2]
    have : Module.Projective A K := Module.Projective.of_split K.subtype r hr
    have : Module.IsStablyFree A K := ih K hK
    have : Module.Finite A K := hK.finite
    obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod A K
    let φ : M × K →ₗ[A] F := LinearMap.coprod s K.subtype
    have hφ : Function.Bijective φ := by
      refine ⟨(injective_iff_map_eq_zero φ).mpr fun ⟨m, k⟩ h => ?_, fun y => ⟨(f y, r y), ?_⟩⟩
      · have h' : s m + (k : F) = 0 := h
        have hm : m = 0 := by
          have := congrArg f h'
          rwa [map_add, hfs, LinearMap.mem_ker.mp k.2, add_zero, map_zero] at this
        subst hm
        have hk : (k : F) = 0 := by simpa using h'
        exact Prod.ext rfl (Subtype.ext hk)
      · simp [φ, r]
    let e : (M × K) ≃ₗ[A] F := LinearEquiv.ofBijective φ hφ
    have : Module.Free A (M × (K × N)) := Module.Free.of_equiv
      ((e.symm.prodCongr (LinearEquiv.refl A N)).trans (LinearEquiv.prodAssoc A M K N))
    exact Module.IsStablyFree.of_free_prod A M (K × N)

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectB_Form =====
section

/-!
# S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)

* `support_finite_of_compact`: a cycle on a quasi-compact scheme has finite support.
* `support_mul_ne_top`, `support_prod_mul_ne_top`: proper supports stay proper under products.
* `inumZ`: `inum` extended by `0`; `inumZ_perm` (B1), `inumZ_cons_top`, `inumZ_mul` (B3),
  `inumZ_pow_mul`, `inumZ_prod_mul`: `(∏ P_z^{f z}) · J · E = Σ f z (P_z · E) + (J · E)`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Top

variable {X : Scheme.{u}}

lemma support_prod_mul_ne_top [IrreducibleSpace X] (P : X → X.IdealSheafData) (f : X → ℕ)
    (s : Finset X) (hP : ∀ z ∈ s, (P z).support ≠ ⊤) {J : X.IdealSheafData}
    (hJ : J.support ≠ ⊤) : ((∏ z ∈ s, P z ^ f z) * J).support ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hJ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, _root_.mul_assoc]
    exact support_pow_mul_ne_top (hP a (Finset.mem_insert_self _ _))
      (ih fun z hz => hP z (Finset.mem_insert_of_mem hz)) (f a)

end Top

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen1 =====
section

/-!
# S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line

`π : X ⟶ S`, a closed subscheme `C` of `X`, an open `O ⊆ X` and `g ∈ Γ(X, O)`. The graph of `g` on
`C ∩ O` is `gam : C ∩ O ⟶ 𝔸¹_X`; its scheme-theoretic image maps to `𝔸¹_S` by `famL`. For a
section `l` of `S`, `isPullback_fibre` identifies the fibre of `famL` over the `l`-point of `𝔸¹_S`
with a closed subscheme `J ⊇ C` of `X`, given that `g = l` on `J` and that, on an affine cover,
`J` is cut out by `C` and one element `h` with `a (g - l) = h` on `C ∩ O`.
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace RamanujanPetersson.IntersectB

section Line

end Line

section Graph
variable {X S : Scheme.{u}} (π : X ⟶ S) (C : X.IdealSheafData) (O : X.Opens)

@[reassoc (attr := simp)]
lemma gam_prL (g : Γ(X, O)) : gam C O g ≫ prL X = ιCO C O := AffineSpace.homOfVector_over _ _

/-- The pencil family: the closure of the graph, over the affine line of `S`. -/
noncomputable def famL (g : Γ(X, O)) : (gam C O g).image ⟶ Ln S :=
  (gam C O g).imageι ≫ AffineSpace.map PUnit.{u+1} π

lemma comap_prL_le_ker (g : Γ(X, O)) : C.comap (prL X) ≤ (gam C O g).ker := by
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le,
    ← Scheme.IdealSheafData.comap_comp, gam_prL, ιCO, Scheme.IdealSheafData.comap_comp,
    comap_self_eq_bot, ← Scheme.IdealSheafData.le_map_iff_comap_le]
  exact bot_le

/-- The element `a (t - l) - h` of the affine line over `W` vanishes on the graph. -/
lemma mem_ker_gam (g : Γ(X, O)) [QuasiCompact (gam C O g)] (l : Γ(S, ⊤)) (W : X.affineOpens)
    (a h : Γ(X, W))
    (hid : (ιCO C O).app W a * (COo C O).toScheme.presheaf.map (homOfLE le_top).op
      (gCO C O g - (ιCO C O ≫ π).appTop l) = (ιCO C O).app W h) :
    (prL X).app W a * (Ln X).presheaf.map (homOfLE le_top).op
      (AffineSpace.coord X PUnit.unit - (prL X ≫ π).appTop l) - (prL X).app W h ∈
      (gam C O g).ker.ideal ⟨prL X ⁻¹ᵁ W.1, W.2.preimage _⟩ := by
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  have e1 : ∀ r : Γ(X, W), (gam C O g).app (prL X ⁻¹ᵁ W.1) ((prL X).app W r) =
      (ιCO C O).appLE W _ (le_of_eq (by rw [← Scheme.Hom.comp_preimage, gam_prL])) r := by
    intro r
    rw [Scheme.Hom.app_eq_appLE (gam C O g), ← CommRingCat.comp_apply,
      Scheme.Hom.app_eq_appLE (prL X), Scheme.Hom.appLE_comp_appLE,
      appLE_congr_hom (gam_prL C O g)]
  have hV : (gam C O g) ⁻¹ᵁ (prL X ⁻¹ᵁ W.1) ≤ ιCO C O ⁻¹ᵁ W.1 :=
    le_of_eq (by rw [← Scheme.Hom.comp_preimage, gam_prL])
  have e2 : ∀ x : Γ(Ln X, ⊤), (gam C O g).app (prL X ⁻¹ᵁ W.1)
      ((Ln X).presheaf.map (homOfLE le_top).op x) =
      (COo C O).toScheme.presheaf.map (homOfLE hV).op
        ((COo C O).toScheme.presheaf.map (homOfLE le_top).op ((gam C O g).appTop x)) := by
    intro x
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, ← CommRingCat.comp_apply,
      ← Functor.map_comp, CommRingCat.comp_apply]
    rfl
  have e3 : (gam C O g).appTop (AffineSpace.coord X PUnit.unit - (prL X ≫ π).appTop l) =
      gCO C O g - (ιCO C O ≫ π).appTop l := by
    rw [map_sub, gam, AffineSpace.homOfVector_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, ← Category.assoc, AffineSpace.homOfVector_over]
  rw [map_sub, map_mul, e1, e1, e2, e3]
  change (COo C O).toScheme.presheaf.map (homOfLE hV).op ((ιCO C O).app W a) * _ -
    (COo C O).toScheme.presheaf.map (homOfLE hV).op ((ιCO C O).app W h) = 0
  rw [← map_mul, ← map_sub, hid, sub_self, map_zero]

end Graph

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_ThetaCube_Pull =====
section

/-!
# S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor

For `f : C ⟶ Y` between integral locally Noetherian schemes with factorial stalks, `C` quasi-compact and
`f` quasi-compact, and an effective Weil divisor `D` of finite support on `Y` whose support avoids
`f (η_C)`, the ideal sheaf of the pulled-back divisor is the pulled-back ideal sheaf:
`effI (cpull f D) = (effI D).comap f` (`effI_cpull`).
* `gff_res`: the function-field image of a section is unchanged by restriction.
* `exists_span_eq`: two sections with the same orders along the codimension-one points of an open set
  generate the same ideal on an affine neighbourhood of any point.
* `isLocEq_of_chart`, `fpull_gff`: a chart generator of `effI D` is a local equation of `D`, and its pull-back.
* `exists_span_cpull`: near every point of `f⁻¹ U`, `effI (cpull f D)` is generated by the pull-back of a
  chart generator of `effI D` on `U`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory Order Topology RamanujanPetersson.JacDivisors
  RamanujanPetersson.IntersectB RamanujanPetersson.ThetaSquare

universe u

section Span

end Span

section Pull

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

omit [IsLocallyNoetherian C] [IsLocallyNoetherian Y] [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] in
lemma fpull_gff {U : Y.Opens} {W : C.Opens} (e : W ≤ f ⁻¹ᵁ U) [Nonempty U] [Nonempty W]
    (u : Γ(Y, U)) :
    fpull f (Y.germToFunctionField U u) = C.germToFunctionField W (f.appLE U W e u) := by
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty W›
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField Y (show f x ∈ U from e hx), fpull_algebraMap_at,
    Scheme.Hom.germ_stalkMap_apply, ← Scheme.algebraMap_germ_eq_germToFunctionField C hx]
  show _ = algebraMap _ _ (C.presheaf.germ W x hx ((f.app U ≫ C.presheaf.map (homOfLE e).op) u))
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

end Pull

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_IntersectB_Pen2 =====
section

/-!
# S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points

* `flat_of_poly`: a local algebra `B` over `R ≅ K[X]` is flat when `X - l` acts on `B` as a
  non-zero-divisor lying in the maximal ideal.
* `lineEquiv`: `Γ(𝔸¹_S) ≅ Γ(S)[X]` for affine `S`.
* `stalkMap_flat_of_stalk`: flatness of a stalk map from flatness over sections of an affine open.
* `flat_famL`: the pencil family is flat at the image of a point `x` of `C ∩ O` where the germ of
  `g - l` is a non-zero-divisor in the maximal ideal.
* `preimage_subset_range`, `isImmersion_gam`, `isProper_famL`: the remaining inputs of
  `finrank_eq_of_fibres`.
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace RamanujanPetersson.IntersectB

section Graph
variable {X S : Scheme.{u}} (C : X.IdealSheafData) (O : X.Opens)

instance isImmersion_gam (g : Γ(X, O)) : IsImmersion (gam C O g) := by
  have : IsImmersion (gam C O g ≫ prL X) := by
    rw [gam_prL, ιCO]
    infer_instance
  exact IsImmersion.of_comp _ (prL X)

end Graph

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IsogDegA_QF =====
section

/-!
# S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)

`Q = {x | φ quasi-finite at x}` is open, translation invariant (`transl_comp_hom`), and contains the
generic point when `K(A)` is finite over `φ^* K(A)`. By the Jacobson property `Q = A`, so `φ` is
locally quasi-finite; it is proper, hence finite (`IsFinite.of_isProper_of_locallyQuasiFinite`),
and surjective (closed dense range).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology MonObj

namespace RamanujanPetersson.IsogDegA

section Abelian

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

theorem isIso_transl_left (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) : IsIso (transl A a).left :=
  ⟨⟨(transl A a⁻¹).left, by
    rw [← Over.comp_left, transl_comp_transl, _root_.mul_inv_cancel, transl_one, Over.id_left], by
    rw [← Over.comp_left, transl_comp_transl, _root_.inv_mul_cancel, transl_one, Over.id_left]⟩⟩

variable (φ : A ⟶ A) [IsMonHom φ]

theorem quasiFiniteAt_transl_iff (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) (x : A.left) :
    φ.left.QuasiFiniteAt ((transl A a).left x) ↔ φ.left.QuasiFiniteAt x := by
  have := isIso_transl_left A a
  have := isIso_transl_left A (a ≫ φ)
  have h1 : ((transl A a).left ≫ φ.left).QuasiFiniteAt x ↔
      φ.left.QuasiFiniteAt ((transl A a).left x) :=
    Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion
  have h2 : (φ.left ≫ (transl A (a ≫ φ)).left).QuasiFiniteAt x ↔ φ.left.QuasiFiniteAt x :=
    Scheme.Hom.quasiFiniteAt_comp_iff
  rw [← h1, ← Over.comp_left, transl_comp_hom, Over.comp_left, h2]

end Abelian

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA =====
section

/-!
# S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)

`A : Over (Spec k)` a proper integral group scheme over an algebraically closed field `k`
(an abelian variety), `φ : A ⟶ A` a homomorphism.
* L24: `degree φ = [K(A) : φ^* K(A)]` if `φ` is dominant, `0` otherwise; it is multiplicative;
  a dominant `φ` is finite and surjective.
* L25: `degree φ = sepdeg * insepdeg`, `insepdeg` a power of the exponential characteristic.
* L26: `sepdeg = #Ker φ (k)`, where `Ker φ (k) = {c : 𝟙_ ⟶ A // c ≫ φ = 1}`; every fibre over a
  closed point has `#Ker φ (k)` points (translations).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IsogDegA

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- Translation by `a` on the points of `A`. -/
noncomputable def translEquiv (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) : A.left ≃ A.left where
  toFun := (transl A a).left
  invFun := (transl A a⁻¹).left
  left_inv z := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, transl_comp_transl, _root_.mul_inv_cancel, transl_one]
    rfl
  right_inv z := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, transl_comp_transl, _root_.inv_mul_cancel, transl_one]
    rfl

end Variety

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IntersectC_Proj =====
section

/-!
# S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)

* `Zid_comap`: translating the pullbacks `φ^* D_i` by `a_i` is pulling back the translates of
  `D_i` by `a_i φ`.
* `Pmap`: the endomorphism `φ × ⋯ × φ` of `A^n`; `Pmap_proj`, `ptOf_Pmap`.
* `exists_lift`: a dominant endomorphism is surjective on `k`-points.
* `inum_comap_dom`: `((φ^* D_1) ⋯ (φ^* D_g)) = deg φ · (D_1 ⋯ D_g)` for dominant `φ`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.IntersectB

section Pmap

end Pmap

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- Translating the pullbacks `φ^* D_i` by `a_i` is pulling back the translates by `a_i φ`. -/
theorem Zid_comap {g : ℕ} (φ : A ⟶ A) [IsMonHom φ] (D : Fin g → A.left.IdealSheafData)
    (a : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    Zid A (fun i => (D i).comap φ.left) a = (Zid A D (fun i => a i ≫ φ)).comap φ.left := by
  simp only [Zid]
  rw [(Scheme.IdealSheafData.map_gc φ.left).l_iSup]
  congr 1
  funext i
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left,
    transl_comp_hom, Over.comp_left]

end Variety

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IsogDegB_TanB =====
section

/-!
# S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)

`tvec (dφ t) = φ♯ ≫ tvec t` with `φ♯ : 𝒪_{A,e} → 𝒪_{A,e}` the stalk map of `φ` at the identity;
the structure map `kS A : k → 𝒪_{A,e}` (so `kS ≫ ev0 = 𝟙`); every local `h : 𝒪_{A,e} → k[ε]` with
`h ≫ fst = ev0` and `kS ≫ h = algebraMap` is `tvec` of a tangent vector.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Stalk

end Stalk

section Tangent

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- The stalk map `φ♯ : 𝒪_{A,e} → 𝒪_{A,e}` of `φ` at the identity. -/
noncomputable abbrev sharp (φ : A ⟶ A) [IsMonHom φ] :
    A.left.presheaf.stalk (pt A 1) ⟶ A.left.presheaf.stalk (pt A 1) :=
  A.left.presheaf.stalkSpecializes (specializes_of_eq (left_pt_one φ)) ≫ φ.left.stalkMap (pt A 1)

end Tangent

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_TanC =====
section

/-!
# S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)

With `D2 = Spec k[ε₁, ε₂]` (`k[ε₁, ε₂] = TrivSqZeroExt k (k × k)`), `u := (p₁ ≫ t) * (p₂ ≫ s)` restricts to
`t * s`, `t`, `s` along `δ, ι₁, ι₂ : Spec k[ε] → D2`; on stalks this reads `coeff (t * s) = coeff t + coeff s`.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Maps

variable (k : Type u) [Field k]

variable {M N L : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
  [AddCommGroup L] [Module k L] [Module kᵐᵒᵖ L] [IsCentralScalar k L]

instance (f : M →ₗ[k] N) : IsLocalHom (mapC k f).hom :=
  ⟨fun x hx ↦ by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hx ⊢
    simpa using hx⟩

end Maps

section GroupLaw

end GroupLaw

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_Sep =====
section

/-!
# S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity

Sep-3: if `dφ` is injective on the tangent space at `e`, the cotangent map of the stalk map
`φ♯ : 𝒪_{A,φ e} → 𝒪_{A,e}` is surjective (`𝔪_e = φ♯ 𝔪 + 𝔪_e²`). Otherwise `DerT` gives a nonzero
tangent vector killed by `φ♯`, i.e. a nontrivial element of the kernel of `dφ`.
Sep-4 (first half): then `φ♯` is formally unramified (`Unram`), hence quasi-finite, so `φ` is
quasi-finite at `e` and locally quasi-finite (`IsogDegA.locallyQuasiFinite_of_quasiFiniteAt`).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Sep

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- `ρ : 𝒪_{A,e} → 𝒪_{A,φ e}` along `φ e = e`. -/
noncomputable abbrev rho (φ : A ⟶ A) [IsMonHom φ] :
    A.left.presheaf.stalk (pt A 1) ⟶ A.left.presheaf.stalk (φ.left (pt A 1)) :=
  A.left.presheaf.stalkSpecializes (specializes_of_eq (left_pt_one φ))

end Sep

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_DomB =====
section

/-!
# S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)

`Ker φ(k)` finite ⇒ the fibre `φ⁻¹{e}` is finite (it is closed, and in the Jacobson space `A` its
closed points, which are the kernel points, are dense) ⇒ `φ` is quasi-finite at `e`
(the fibre scheme is finite, hence discrete) ⇒ `φ` is dominant (DomA).
Conversely a dominant `φ` has a finite kernel (IsogDegA, L26), and `deg φ = 0` iff `φ` is not dominant.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Variety

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- Finitely many kernel points ⇒ finite fibre over `e`. -/
theorem finite_fiber_of_finite_ker (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    (h : Finite (kerPts A φ)) : (φ.left ⁻¹' {pt A 1}).Finite := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  refine finite_of_closedPoints (IsClosed.preimage φ.left.continuous (isClosed_pt A 1)) ?_
  refine (Set.finite_range (fun c : kerPts A φ ↦ pt A c.1)).subset ?_
  rintro z ⟨hz, hzc⟩
  obtain ⟨c, rfl⟩ := exists_pt_eq A z hzc
  refine ⟨⟨c, pt_injective A ?_⟩, rfl⟩
  rw [pt_comp]
  exact hz

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IntersectC_Pos =====
section

/-!
# S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)

* `le_coheight_closed`: closed points have codimension `≥ g` (homogeneity).
* `len_pos`: a closed subscheme with finite nonempty support has positive length.
* `zid_nonempty`: `i ≤ g` translates of `supp D` always meet, when translates separate points.
* **L36** `inum_pos`: `0 < (D^g)` for an effective Weil divisor whose translates separate points.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

theorem comp_slice {i : ℕ} (a' : Fin i → (𝟙_ (Over (Spec (.of k))) ⟶ A))
    (b : 𝟙_ (Over (Spec (.of k))) ⟶ A) : b ≫ slice A a' = ptOf A (i + 1) (Fin.snoc a' b) := by
  change b ≫ lift (toUnit A ≫ ptOf A i a') (𝟙 A) =
    lift (ptOf A i (Fin.init (Fin.snoc a' b : Fin (i + 1) → _)))
      ((Fin.snoc a' b : Fin (i + 1) → _) (Fin.last i))
  rw [Fin.init_snoc, Fin.snoc_last, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit,
    toUnit_unit, Category.id_comp]

theorem mem_supp_snoc {i : ℕ} (E : A.left.IdealSheafData)
    (a' : Fin i → (𝟙_ (Over (Spec (.of k))) ⟶ A)) (b : 𝟙_ (Over (Spec (.of k))) ⟶ A) (x : A.left) :
    x ∈ ((Zid A (fun _ => E) (Fin.snoc a' b)).support : Set A.left) ↔
      x ∈ ((Zid A (fun _ => E) a').support : Set A.left) ∧
        (transl A b).left x ∈ (E.support : Set A.left) := by
  simp only [coe_support_Zid, Set.mem_iInter, Set.mem_preimage, Fin.forall_fin_succ',
    Fin.snoc_castSucc, Fin.snoc_last]

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_ThetaSquare_PlusC =====
section

/-!
# Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`

The plus-curve is placed on `R1 c0 := B_{c0} ⊔ Rfin ⊆ F`, which is both the localization of the chart ring
`B_{c0}` at `x' = 1/(x - c0)` (`isLocalization_bc_R1`) and the localization of `Rfin` at `x - c0`
(`isLocalization_rfin_R1`); both inclusions are open immersions on spectra. Also `Sym¹ B ≃ B` (`sym1Equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

section Sym1

end Sym1

section PlusC

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

noncomputable instance algBR1 : Algebra (Bc F c0) (R1 F c0) := (inclB c0).toRingHom.toAlgebra

end PlusC

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_IsogDegB_Frob =====
section

/-!
# S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)

* If `π♯ : 𝒪_{A,e} → 𝒪_{A,e}` lands in the subring generated by `k` and the `p`-th powers
  (`CharP k p`), then `dπ = 1` (`dφ_eq_one_of_frob`): tangent vectors are pointed derivations, and
  these kill constants and `p`-th powers.
* For a commutative `A`, `polyEnd π F = F(π) = ∏ (π^∘n)^{F_n}` in the Hom-group; it is a
  homomorphism, `F ↦ F(π)` is additive, and `t ≫ π = 1` gives `t ≫ F(π) = t ^ F(0)`.
* Hence `dπ = 1` gives `d F(π) = F(0)`, and for `p ∤ F(0)` the map `F(π)` is a dominant separable
  isogeny with `deg F(π) = #Ker F(π)(k)` (`polyEnd_separable`).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA Polynomial

universe u

section Kill

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

theorem comp_piter {X : Over (Spec (.of k))} (π : A ⟶ A) [IsMonHom π] (t : X ⟶ A)
    (ht : t ≫ π = 1) (n : ℕ) : t ≫ piter π (n + 1) = 1 := by
  show t ≫ π ≫ piter π n = 1
  rw [← Category.assoc, ht, MonObj.one_comp]

end Kill

section Poly

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

theorem isMonHom_one : IsMonHom (1 : A ⟶ A) := by
  rw [Hom.one_def]; infer_instance

instance isMonHom_mul (φ ψ : A ⟶ A) [IsMonHom φ] [IsMonHom ψ] : IsMonHom (φ * ψ) := by
  rw [Hom.mul_def]; infer_instance

theorem isMonHom_zpow (φ : A ⟶ A) [IsMonHom φ] (n : ℤ) : IsMonHom (φ ^ n) := by
  have hpow : ∀ m : ℕ, IsMonHom (φ ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact isMonHom_one
    | succ m ih => rw [pow_succ]; infer_instance
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m
  | negSucc m => rw [zpow_negSucc]; have := hpow (m + 1); infer_instance

/-- `F(π) = ∏ₙ (π^∘n)^{Fₙ}` in the commutative Hom-group (`+` on `End A` is `*` here). -/
noncomputable def polyEnd (π : A ⟶ A) (F : ℤ[X]) : A ⟶ A :=
  F.toFinsupp.coeff.prod fun n c ↦ piter π n ^ c

end Poly

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_ThetaCube_Alg =====
section

/-!
# Unit S4-ThetaCube, file Alg: pure algebra for numerical classes (obligation T6, algebra part)

* `int_eq_zero_of_dvd`: an integer divisible by every positive natural number is `0`;
* `addHom_int_eq_zero_of_divisible`, `addHom_int_eq_zero_of_torsion`: there is no nonzero additive map from a divisible
  group, or from a torsion group, to `ℤ`;
* `mem_numKer_of_add`, `mem_numKer_of_add_torsion`: a map `f : H → M` that is additive modulo `numKer I`, from a
  divisible (or torsion) group `H`, takes values in `numKer I` (used with `H = J(k)` for the translation parameter of
  `a^* Θ_x`);
* `mem_numKer_of_nsmul`: `numKer I` is saturated (`I` is `ℤ`-valued).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.DegPoly

variable {H : Type*} [AddCommGroup H]

variable {M : Type*} [AddCommGroup M] {g : ℕ}

/-- `numKer I` is saturated: `n • u ∈ numKer I` with `n ≠ 0` gives `u ∈ numKer I`. -/
theorem mem_numKer_of_nsmul (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ) {n : ℕ} (hn : 0 < n) {u : M}
    (h : n • u ∈ numKer I) : u ∈ numKer I := by
  refine mem_numKer.mpr fun w i => ?_
  have e := mem_numKer.mp h w i
  rw [← Nat.cast_smul_eq_nsmul ℤ, I.map_update_smul, smul_eq_mul] at e
  rcases mul_eq_zero.mp e with e | e
  · exact absurd (by exact_mod_cast e) hn.ne'
  · exact e

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacSymB_Coord =====
section

/-!
# S4-JacSymB, file D: a coordinate that is étale at finitely many points

For a Dedekind domain `B` over an infinite field `k` and finitely many `k`-points `T`, there is `x ∈ B` with
`k[x] + ⋂_{φ ∈ T} (ker φ)^n = B` for every `n` (`x - φ(x)` is a uniformiser at each point, the `φ(x)` distinct).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacSym

section Coord

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra k B]

omit [IsDedekindDomain B] in
/-- `⋂ P^n ≤ (⋂ P)^n` for finitely many distinct `k`-points. -/
theorem iInf_pow_le_pow_iInf (T : Finset (B →ₐ[k] k)) (n : ℕ) :
    (⨅ φ ∈ T, RingHom.ker φ ^ n) ≤ (⨅ φ ∈ T, RingHom.ker φ) ^ n := by
  classical
  have hcop : (T : Set (B →ₐ[k] k)).Pairwise (Function.onFun IsCoprime fun φ => RingHom.ker φ ^ n) := by
    intro φ _ ψ _ hne
    have := ker_isMaximal φ
    have := ker_isMaximal ψ
    exact (Ideal.isCoprime_of_isMaximal (fun h => hne (algHom_eq_of_ker_eq h))).pow
  rw [← Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop, Finset.prod_pow, ← Finset.inf_eq_iInf]
  exact Ideal.pow_right_mono Ideal.prod_le_inf n

end Coord

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaCube_CubeZ =====
section

/-!
# S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`

* instances on `J ⊗ J` and `P := J ⊗ (J ⊗ J)`: integral, locally Noetherian, factorial stalks;
* `q1 q2 q3 : P ⟶ J` (projections), `cubeMap α β ga = lift α (lift β ga)`;
* `cubeZ P0 x0`: the seven-term combination of `(m_S ≫ τ_{x0})^* Θ` on `P`;
* **`cpull_cubeZ`**: `(α, β, ga)^* cubeZ = cubeC (φ ↦ (φ ≫ τ_{x0})^* Θ) α β ga` (seven `Avoid` hypotheses);
* `cpull_cubeZ_hom`: the same for homomorphisms, when `x0 ∉ W`;
* **`cubeC_mem_numKer`**: if a positive multiple of `cubeZ P0 x0` is principal on `P`, the cube relation holds
  numerically for `c φ := (φ ≫ τ_{x0})^* Θ` and all homomorphisms `α β ga`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

lemma avoid_cube7 {D1 D2 D3 D4 D5 D6 D7 : AlgebraicCycle Y ℤ} (a1 : Avoid f D1) (a2 : Avoid f D2)
    (a3 : Avoid f D3) (a4 : Avoid f D4) (a5 : Avoid f D5) (a6 : Avoid f D6) (a7 : Avoid f D7) :
    Avoid f (D1 - D2 - D3 - D4 + D5 + D6 + D7) :=
  avoid_add f (avoid_add f (avoid_add f (avoid_sub f (avoid_sub f (avoid_sub f a1 a2) a3) a4) a5) a6) a7

end General

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Val =====
section

/-!
# S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
* `RegAt x G`: `G` is regular at `x` (a subring condition); `fpull_add_of`, `fpull_sub_of`, `fpull_sum_of`;
* `regAt_fpull`: regular at `(ℓ ≫ z) (η_C)` ⇒ `fpull z G` regular at `ℓ (η_C)`, `fpull ℓ (fpull z G) = fpull (ℓ ≫ z) G`;
* **`eq_zero_of_kpt`**, **`eq_of_kpt`**: on an integral scheme locally of finite type over an algebraically closed
  `K`, rational functions regular with equal values at the `K`-points of a nonempty open are equal.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory Topology RamanujanPetersson.ThetaSquare

universe u

section Reg

variable {Y : Scheme.{u}} [IsIntegral Y]

variable {C : Scheme.{u}} [IsIntegral C] (f : C ⟶ Y)

lemma fpull_sum_of {ι : Type*} (s : Finset ι) (G : ι → Y.functionField)
    (h : ∀ i ∈ s, RegAt (f (genericPoint C)) (G i)) :
    fpull f (∑ i ∈ s, G i) = ∑ i ∈ s, fpull f (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← map_zero (algebraMap (Y.presheaf.stalk (f (genericPoint C)))
      Y.functionField), fpull_algebraMap, map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      fpull_add_of f (h a (Finset.mem_insert_self a s))
        (Subring.sum_mem _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Reg

section Comp

end Comp

section Agree

end Agree

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_GrA =====
section

/-!
# S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `fpull_eq_ffMap`, `fpull_comp_dom`: along dominant maps `fpull` is the field map `ffMap`;
* `surjective_hom_of_nonempty`, `surjective_fst_left`, `surjective_snd_left`; `surjective_prj`, `isDominant_prj`;
* `qb b` (the three projections `J^3 ⟶ J`), `isDominant_qb`, `Phi3_qb`;
* **`ffMap_Phi3_fpull`**: `Φ3^# (q_b^# G) = ψ_{b}^# G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Dom

variable {C P Y : Scheme.{u}} [IsIntegral C] [IsIntegral P] [IsIntegral Y]

/-- Along a dominant map, `fpull` is the field map `ffMap`. -/
theorem fpull_eq_ffMap (f : C ⟶ Y) [IsDominant f] (G : Y.functionField) : fpull f G = (ffMap f).hom G := by
  have key : ∀ y (_ : y = genericPoint Y), ∃ u : Y.presheaf.stalk y, algebraMap _ Y.functionField u = G := by
    rintro y rfl
    exact ⟨G, algebraMap_generic G⟩
  obtain ⟨u, rfl⟩ := key _ (map_genericPoint f)
  rw [fpull_algebraMap, ffMap_algebraMap]
  exact (algebraMap_generic _).symm

end Dom

section GrA

end GrA

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_Lefschetz_UnrTower =====
section

/-!
# S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure

`IsUnramifiedSub A K L` asks that the inertia groups of `Gal(L/K)` on the integral closure of `A` in `L` vanish.
If `R → S → K` is a tower with `S` integral over `R`, the integral closures of `R` and `S` in `L` are the same
subring of `L` (as `Gal(L/K)`-rings), so `unramSet S K = unramSet R K` and `maxUnram S K = maxUnram R K`.
Applications: `maxUnram (Rfin 𝔽_q F) F = maxUnram 𝔽_q[X] F`, and for a covering function field `E` with full
constant field `k'` (L4a) `maxUnram (Rfin k' E) E = maxUnram 𝔽_q[X] E` (`k'[X]` is integral over `𝔽_q[X]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism -/

section InertiaTransport

end InertiaTransport

/-! ### Integral towers `R → S → K` give the same `K_U` -/

section Tower

variable (R S K : Type) [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K] [Algebra.IsIntegral R S]

/-- The integral closures of `S` and of `R` in `L` are the same subring. -/
def intClEquiv (L : IntermediateField K (AlgebraicClosure K)) :
    integralClosure S L ≃+* integralClosure R L where
  toFun x := ⟨x.1, (isIntegral_iff_tower R S K L x.1).1 x.2⟩
  invFun x := ⟨x.1, (isIntegral_iff_tower R S K L x.1).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

end Apps

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_CdOne_C1 =====
section

/-!
# S4-PD (3)(iii), part C: the field `E₀` generated by the constants is C1 (Tsen)

`K` algebraic over `𝔽_q(t)` (`[Algebra.IsAlgebraic (RatFunc Fq) K]`), `q = #𝔽_q = p ^ e`. Then
`E₀ = constFieldU A K q ⊆ K_U` contains `𝔽̄_q` (`constEmb`) and is algebraic over `𝔽̄_q(t)` with `t` transcendental,
so it is C1 by Tsen (`isC1_constFieldU`), and so is every finite extension (`allC1_constFieldU`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Tsen RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer Polynomial

section Const

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] {p : ℕ} [Fact p.Prime] [CharP K p] (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] {e : ℕ} (hq : Fintype.card Fq = p ^ e)

include hq in
theorem fqBar_isConst (c : AlgebraicClosure Fq) : IsConst (p ^ e) (fqBar K Fq c) := by
  obtain ⟨n, hn, h⟩ := exists_pow_card_pow_eq Fq c
  rw [hq] at h
  exact IsConst.map (fqBar K Fq) ⟨n, hn, h⟩

end Const

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_HattoriStallings_Core =====
section

/-!
# Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)

A `R[G]`-module is a representation `ρ : Representation R G P` on a free finite `R`-module `P`.
Projectivity over `R[G]` is expressed by Higman's criterion (`IsHigman ρ E`:
`∑ h, ρ h ∘ E ∘ ρ h⁻¹ = id`). The Hattori–Stallings trace of an equivariant `φ` is the class function
`hs ρ φ c = ∑_{g ∈ c} Tr_R (ρ g⁻¹ ∘ φ ∘ E)`; it is independent of `E` and is the vector of class-sum
coordinates of the classical HS trace in `R[G]/[R[G], R[G]]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap

section ClassSum

end ClassSum

section Higman

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]

variable {ρ : Representation R G P}

lemma rep_inv_apply_apply (ρ : Representation R G P) (a : G) (x : P) : ρ a⁻¹ (ρ a x) = x := by
  rw [rep_apply_apply, inv_mul_cancel, map_one]; rfl

lemma rep_apply_inv_apply (ρ : Representation R G P) (a : G) (x : P) : ρ a (ρ a⁻¹ x) = x := by
  rw [rep_apply_apply, mul_inv_cancel, map_one]; rfl

end Higman

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_PerfectCx_Alg =====
section

/-!
# S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free

`π : G →* Gf` (open kernel, `Gf` finite), `A = Λ[Gf]` (`MonoidAlgebra`) with `G` acting by left multiplication
through `π` (`regRep`), `E = Z¹(Γ; A)` (locally constant cocycles, `S4-CurveCoh`), and `Gf` acting on `E` by right
multiplication by `h⁻¹` on values (`eRep`; the convention of the `S4-HattoriStallings` coinvariants
`(E ⊗ M)_{Gf} = Coinvariants (tprod eRep τ)`).

* `lift_of_values`: under `H2All`, a cocycle with values in a subrepresentation `W` lifts along any equivariant `q`
  onto `W`;
* `free_E`: over a local `Λ` with `𝔪 = (ϖ)`, `ϖⁿ = 0`, `ϖᵐ ≠ 0` (`m < n`), `E` is free (if finite), via
  `free_of_torsion` and the lift along `ϖ • : A → ϖA`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra IsLocalRing

noncomputable section

section Regular

end Regular

section Lift

end Lift

section Cocycles

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

theorem isOpen_regRep_ker (hπ : IsOpen (π.ker : Set G)) : IsOpen ((regRep Λ π).ker : Set G) := by
  refine Subgroup.isOpen_mono (fun g hg => ?_) hπ
  rw [MonoidHom.mem_ker] at hg ⊢
  show (leftRep Λ Gf) (π g) = 1
  rw [hg, map_one]

theorem mulRight_regRep (b : MonoidAlgebra Λ Gf) (g : G) (a : MonoidAlgebra Λ Gf) :
    LinearMap.mulRight Λ b (regRep Λ π g a) = regRep Λ π g (LinearMap.mulRight Λ b a) := by
  show single (π g) 1 * a * b = single (π g) 1 * (a * b)
  rw [mul_assoc]

/-- The subrepresentation `ϖ • A`. -/
def smulRep (ϖ : Λ) : Subrepresentation (regRep Λ π) where
  toSubmodule := LinearMap.range (LinearMap.lsmul Λ (MonoidAlgebra Λ Gf) ϖ)
  apply_mem_toSubmodule g v hv := by
    obtain ⟨b, rfl⟩ := hv
    exact ⟨regRep Λ π g b, by simp⟩

theorem coe_smul_Z1 (r : Λ) (c : Z1 (regRep Λ π) Γ) (g : Γ) :
    ((r • c : Z1 (regRep Λ π) Γ) : Γ → MonoidAlgebra Λ Gf) g = r • (c : Γ → MonoidAlgebra Λ Gf) g := rfl

end Cocycles

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Tensor =====
section

/-!
# S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`

For `τ : Representation Λ Gf M` and `E = Z¹(Γ; Λ[Gf])`, `Phi : Coinvariants (tprod eRep τ) → Z¹(Γ; M)`,
`⟦c ⊗ m⟧ ↦ (g ↦ c(g) · m)` (`a · m = asAlgebraHom τ a m`), and the balancedness
`⟦(c · a) ⊗ m⟧ = ⟦c ⊗ (a · m)⟧` (`mk_eMul_tmul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra TensorProduct

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)
  {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

/-- `c ↦ (g ↦ c(g) · m)`. -/
def evalZ1 (m : M) : Z1 (regRep Λ π) Γ →ₗ[Λ] Z1 (τ.comp π) Γ :=
  z1Map (regRep Λ π) (τ.comp π) Γ ((LinearMap.applyₗ m).comp τ.asAlgebraHom.toLinearMap)
    (fun g a => act_single_mul τ (π g) a m)

/-- The left factor `E` is a submodule: its `AddCommMonoid` is not syntactically `AddCommGroup.toAddCommMonoid`. -/
instance instAddCommGroupTensorE : AddCommGroup (Z1 (regRep Λ π) Γ ⊗[Λ] M) := TensorProduct.addCommGroup

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_TensorIso =====
section

/-!
# S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`

Under `H2All` (exactness of `Z¹(Γ; -)` on finite `lᴺ`-torsion modules), the evaluation map `Phi` of part 1 is
bijective (`tensorEquiv`) and natural in `M` (`Phi_natural`).
* surjective: lift a cocycle along `qMap : (M → Λ[Gf]) → M`, `(a_m) ↦ Σ_m a_m · m`;
* injective: a family `(c_m)` killed by `Phi` assembles to a cocycle with values in `K = ker qMap`; it lifts along
  `combMap : (K → Λ[Gf]) → K`, `(d_k) ↦ Σ_k d_k k`, and balancedness (`mk_eMul_tmul`) kills `⟦Σ_m c_m ⊗ m⟧`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra TensorProduct

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf)

section Pi

variable (ι : Type)

variable (Λ) in
/-- `G` acting on `ι → Λ[Gf]` by left multiplication through `π` in each coordinate. -/
def piRep : Representation Λ G (ι → MonoidAlgebra Λ Gf) where
  toFun g := LinearMap.pi fun i =>
    (regRep Λ π g).comp (LinearMap.proj i : (ι → MonoidAlgebra Λ Gf) →ₗ[Λ] MonoidAlgebra Λ Gf)
  map_one' := by
    refine LinearMap.ext fun f => funext fun i => ?_
    show regRep Λ π 1 (f i) = f i
    rw [map_one]
    rfl
  map_mul' x y := by
    refine LinearMap.ext fun f => funext fun i => ?_
    show regRep Λ π (x * y) (f i) = regRep Λ π x (regRep Λ π y (f i))
    rw [map_mul]
    rfl

end Pi

section QMap

end QMap

section Comb

end Comb

section Iso

end Iso

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Tri =====
section

/-!
# S4-PD (5), E3: three-term complexes as `ℕ`-indexed families

The Hattori–Stallings Lefschetz formalism (`HattoriStallings.lefschetz`) consumes a family `P : ℕ → Type` of
representations. `Tri V0 V1 V2` is the family `V0, V1, V2, 0, 0, …`, with its module structure, representation
(`triRep`), projectivity (`isProj_tri`) and freeness/finiteness instances. Over a local ring the twisted trace formula
holds with no extra hypotheses on the coinvariants (`lefschetz_coinv_of_local`, via `coinv_free_finite`), and the
Lefschetz number of a three-term complex is `hs₀ - hs₁ + hs₂` (`lefschetz_tri`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open HattoriStallings Representation LinearMap

section Tri

variable (V0 V1 V2 : Type)

variable [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2]

variable {R : Type} [CommRing R] [Module R V0] [Module R V1] [Module R V2]

instance instModuleTri : ∀ i, Module R (Tri V0 V1 V2 i)
  | 0 => inferInstanceAs (Module R V0)
  | 1 => inferInstanceAs (Module R V1)
  | 2 => inferInstanceAs (Module R V2)
  | _ + 3 => inferInstanceAs (Module R PUnit)

end Tri

section Local

end Local

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_CxIso =====
section

/-!
# S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`

For a finite `Gf`-representation `τ` on `M` (pulled back to `G` along `π`), the coinvariants of the free model
`P = [A → E_Γ × A^S → Π_s E_s]` tensored with `M` are identified termwise with the cone complex
`K(M) = [M → Z¹(Γ; M) × M^S → Π_s Z¹(Γ ⊓ I s; M)]` (`coinvA`, `iso1`, `iso2`), and the identifications commute with
the differentials (`iso1_map_d0`, `iso2_map_d1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) {M : Type} [AddCommGroup M] [Module Λ M]

/-- `P¹` contains a submodule factor: fix the `AddCommGroup` of `P¹ ⊗ M`. -/
instance instAddCommGroupTensorP1 : AddCommGroup ((Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) ⊗[Λ] M) :=
  TensorProduct.addCommGroup

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Proj =====
section

/-!
# S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective

* `isProj_of_sylow_mod`: the `S4-HattoriStallings` Sylow criterion with the residue-field hypothesis stated in `P`
  itself: if every `x` with `s x - x ∈ ϖP` (`s ∈ S`) is a norm `∑ₛ s y` modulo `ϖP`, then `P` is projective;
* `exists_norm_add`: the norm step on `Λ[Gf]` (coefficients constant mod `ϖ` on the cosets `hS` come from the
  transversal truncation `trunc`);
* `norm_E`: the same norm step on cocycles (lift along `psi : (a, b) ↦ a·N_S + ϖ b`, `lift_of_values`);
* `proj_E`: **E2(b)**, `E` is projective over `Λ[Gf]` (given `H² = 0` on `Γ` and finiteness of `E`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra IsLocalRing TensorProduct

noncomputable section

section Mod

end Mod

section Norm

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] (S : Subgroup Gf) [Fintype S]

/-- The norm step on `Λ[Gf]`: coefficients constant modulo `ϖ` on the cosets `hS` give a norm modulo `ϖ`. -/
theorem exists_norm_add [DecidableEq Gf] (a : MonoidAlgebra Λ Gf) {ϖ : Λ}
    (ha : ∀ s : S, ∃ z : MonoidAlgebra Λ Gf, a * single ((s : Gf)⁻¹) 1 - a = ϖ • z) :
    ∃ b : MonoidAlgebra Λ Gf, a = ∑ s : S, trunc S a * single ((s : Gf)⁻¹) 1 + ϖ • b := by
  have hx : ∀ h : Gf, ∃ y, a.coeff h - ∑ s : S, (trunc S a).coeff (h * s) = ϖ * y := fun h => by
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul S h
    obtain ⟨z, hz⟩ := ha t
    refine ⟨-z.coeff h, ?_⟩
    have h1 := congrArg (fun x : MonoidAlgebra Λ Gf => x.coeff h) hz
    simp only [coeff_sub, Finsupp.sub_apply, coeff_mul_single_apply, inv_inv, mul_one, coeff_smul_apply,
      smul_eq_mul] at h1
    rw [sum_coeff_trunc, ht, mul_neg, ← h1]
    ring
  choose y hy using hx
  refine ⟨ofCoeff (Finsupp.equivFunOnFinite.symm y), ?_⟩
  ext h
  have hc : (ofCoeff (Finsupp.equivFunOnFinite.symm y) : MonoidAlgebra Λ Gf).coeff h = y h := rfl
  rw [coeff_add, Finsupp.add_apply, coeff_sum_mul_single, coeff_smul_apply, hc, smul_eq_mul, ← hy h]
  abel

end Norm

section Cocycles

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf)

theorem isOpen_prod_ker (hπ : IsOpen (π.ker : Set G)) :
    IsOpen (((regRep Λ π).prod (regRep Λ π)).ker : Set G) := by
  refine Subgroup.isOpen_mono (fun g hg => ?_) hπ
  rw [MonoidHom.mem_ker] at hg ⊢
  have h1 : regRep Λ π g = 1 := by
    show leftRep Λ Gf (π g) = 1
    rw [hg, map_one]
  show (regRep Λ π g).prodMap (regRep Λ π g) = 1
  rw [h1, LinearMap.prodMap_one]

variable [Finite Gf] (S : Subgroup Gf) [Fintype S]

theorem psi_equiv (ϖ : Λ) (g : G) (p : MonoidAlgebra Λ Gf × MonoidAlgebra Λ Gf) :
    psi S ϖ (((regRep Λ π).prod (regRep Λ π)) g p) = regRep Λ π g (psi S ϖ p) := by
  show single (π g) 1 * p.1 * nS S + ϖ • (single (π g) 1 * p.2) = single (π g) 1 * (p.1 * nS S + ϖ • p.2)
  rw [mul_add, mul_assoc, mul_smul_comm]

end Cocycles

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Pkg =====
section

/-!
# S4-PD (5), E3: the perfect complex as a Hattori–Stallings package

`PC Λ π Γ I = [A → E_Γ × A^S → Π_s E_s]` (`A = Λ[Gf]`, `E_Δ = Z¹(Δ; A)`) as the `ℕ`-indexed family consumed by
`HattoriStallings.lefschetz`, with its `Gf`-representations `ρPC`, projectivity (`isProj_ρPC`, from a Sylow subgroup:
`isProj_ρPC_of_sylow`), freeness and finiteness (`pc_free_finite`), the identifications `(PC i ⊗ M)_{Gf} ≅ K^i(M)`
(`pcIso0`, `pcIso1`, `pcIso2`) and the twisted trace formula (`lefschetz_PC`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct IsLocalRing LinearMap

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

variable (Λ) in
/-- The perfect complex `P = [A → E_Γ × A^S → Π_s E_s]` as an `ℕ`-indexed family. -/
abbrev PC : ℕ → Type :=
  Tri (MonoidAlgebra Λ Gf) (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf))
    ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s))

section Hyps

end Hyps

section Iso

end Iso

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SFree =====
section

/-!
# S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication

`rcRep D x` is a representative of the right coset `D x`; `nrmS Λ D = Σ_{d ∈ D} d`.
* `eq_nrmS_mul_of_inv` (F1): `D`-invariants are norms.
* `mem_ker_of_nrmS_mul` (F2): `N_P U = 0` puts `U` in the coinvariant kernel (`P = π(Γ)`).
* `cocycle_conj`: `e(g σ g⁻¹) = g · e(σ)` when `π σ = 1`.
* `exists_cob_of_ker` (F3): a cocycle vanishing on `Δ ∩ ker π` is a coboundary.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

section Free

end Free

section Coinv

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem sub_mapDomain_mem_ker (U : MonoidAlgebra Λ Gf) :
    U - mapDomain (rcRep (Γ.map π)) U ∈ Coinvariants.ker ((regRep Λ π).comp Γ.subtype) := by
  induction U using MonoidAlgebra.induction_linear with
  | zero => rw [mapDomain_zero, sub_zero]; exact Submodule.zero_mem _
  | add a b ha hb =>
    rw [mapDomain_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | single x r =>
    rw [mapDomain_single]
    obtain ⟨γ, hγ, hγx⟩ := Subgroup.mem_map.1 (rcRep_mul_inv_mem (Γ.map π) x)
    have h := Coinvariants.sub_mem_ker (ρ := (regRep Λ π).comp Γ.subtype) ⟨γ, hγ⟩ (single x r)
    have he : ((regRep Λ π).comp Γ.subtype) ⟨γ, hγ⟩ (single x r) = single (rcRep (Γ.map π) x) r := by
      show single (π γ) (1 : Λ) * single x r = _
      rw [single_mul_single, one_mul, hγx, inv_mul_cancel_right]
    rw [he] at h
    rw [← neg_sub]
    exact Submodule.neg_mem _ h

end Coinv

section Cob

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf)

omit [Fintype Gf] [IsTopologicalGroup G] in
/-- A cocycle vanishing on `Δ ∩ ker π` is constant on the fibres of `π`. -/
theorem cocycle_eq_of_map_eq {Δ : Subgroup G} {e : Δ → MonoidAlgebra Λ Gf} (he : e ∈ Z1 (regRep Λ π) Δ)
    (hker : ∀ j : Δ, π j = 1 → e j = 0) {g h : Δ} (hgh : π g = π h) : e g = e h := by
  have hk : π ((g⁻¹ * h : Δ) : G) = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hgh, inv_mul_cancel]
  have h1 := he.2 g (g⁻¹ * h)
  rw [mul_inv_cancel_left, hker _ hk, map_zero, add_zero] at h1
  exact h1.symm

end Cob

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Coef =====
section

/-!
# Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)

Abstract step: let `θ : Γ → ℤ/N` with `θ σ₀ = 1` be such that every locally constant homomorphism `Γ → ℤ/N` is a
multiple of `θ`. Then for every abelian group `M` killed by `N`, every locally constant homomorphism `χ : Γ → M` is
`σ ↦ (θ σ).val • χ σ₀` (`eq_val_nsmul_of_gen`), and conversely `σ ↦ (θ σ).val • m` is a locally constant homomorphism
for every `m` with value `m` at `σ₀`. So `Hom(Γ, M) ≅ M` by evaluation at `σ₀`. The proof separates points of `M` by
characters `M → ℚ/ℤ` (`CharacterModule`) and identifies the `N`-torsion of `ℚ/ℤ` with `ℤ/N` (`toQCircle`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Circ

variable (N : ℕ) [NeZero N]

theorem toQCircle_injective : Function.Injective (toQCircle N) := by
  haveI : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  intro x y hxy
  have : (0 : ℚ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  rwa [toQCircle_apply, toQCircle_apply, AddCircle.coe_eq_coe_iff_of_mem_Ico,
    div_left_inj' this.ne', Nat.cast_inj, (ZMod.val_injective N).eq_iff] at hxy <;>
  exact ⟨by positivity, by simpa only [zero_add, div_lt_one this, Nat.cast_lt] using ZMod.val_lt _⟩

end Circ

section Gen

end Gen

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SLoc =====
section

/-!
# S4-PD E4S, part 5a: local residue hypotheses from normalised generators

* `LocGen J I' N τ`: the body of `Residue.TauProp` with the inertia group as a parameter `I'`.
* `LocGen.eq_zero`, `LocGen.conj`: locally constant homomorphisms `J → M` (`N M = 0`) are determined by the
  value at `τ`, which is invariant under conjugation by `I'`.
* `hom_conj`, `sum_eq_zero_of_zmod` (transfer of a `ℤ/N`-valued vanishing statement to `N`-torsion groups).
* `zlift : ℤ/N →+ Λ` (`N = 0` in `Λ`), `resK` (restriction of a cocycle to `Δ ∩ ker π`).
* `ldet_of_locGen`, `linv_of_locGen`, `lex_of_locGen`: the hypotheses `Ldet`, `Linv`, `Lex` of `ResHyp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra TameInertia

section Gen

end Gen

section Loc

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf)

/-- Restriction of a cocycle on `Δ` to `K = Δ ∩ ker π`. -/
def resK (Δ K : Subgroup G) (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1) (e : Z1 (regRep Λ π) Δ) (k : K) :
    MonoidAlgebra Λ Gf :=
  (e : Δ → MonoidAlgebra Λ Gf) ⟨k, ((hK k).1 k.2).1⟩

end Loc

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_CoinvG =====
section

/-!
# S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`

* `AΓ π Γ := Λ[Gf]_Γ`, the coinvariants of `Γ` acting on `Λ[Gf]` by left multiplication through `π`.
* `rRepΓ π Γ`: `Gf` acting on `AΓ` by right multiplication by `h⁻¹` (it descends: left and right multiplication commute).
* `coinvG π Γ τ : (AΓ ⊗ M)_{Gf} ≃ M_Γ`, `⟦⟦a⟧ ⊗ m⟧ ↦ ⟦a · m⟧`, inverse `⟦m⟧ ↦ ⟦⟦1⟧ ⊗ m⟧`
  (`M_Γ = Coinvariants ((τ.comp π).comp Γ.subtype)`, which is `CurveCoh.H2c (τ.comp π) Γ` by definition).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section CoinvG

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

/-- `A_Γ := Λ[Gf]_Γ`. -/
abbrev AΓ : Type := Coinvariants ((regRep Λ π).comp Γ.subtype)

theorem regRepΓ_apply (g : Γ) (a : MonoidAlgebra Λ Gf) :
    ((regRep Λ π).comp Γ.subtype) g a = single (π (g : G)) 1 * a := rfl

end CoinvG

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SRes =====
section

/-!
# S4-PD E4S, part 2: the residue map on the top term of the cone

`ResHyp` collects the base-level input (normalised inertia generators `σ s ∈ Γ ⊓ I s` with `π (σ s) = 1`,
`N_s · N_{D_s} = N_P`, the local statements `Ldet`, `Linv`, `Lex`, the residue theorem `GR` and the
existence statements `GE1`, `GE2`).
* `resL H e = Σ_s N_s · e_s(σ_s)`; `resL_d1`: it kills the image of `d¹`.
* `exists_cocycle_of_family`: a family `(N_{D_s} u_s)_s` with `Σ_s u_s` in the coinvariant kernel is realised by
  a global cocycle at the `σ_s`.
* `mem_range_of_resL_eq_zero`: `resL H e = 0` puts `e` in the image of `d¹`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} [Fintype S] [DecidableEq S]
  (I : S → Subgroup G) [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]

variable (Λ) in
/-- Base-level input of the top-degree computation. -/
structure ResHyp where
  σ : S → G
  hσ : ∀ s, σ s ∈ Γ ⊓ I s
  hσπ : ∀ s, π (σ s) = 1
  Ns : S → MonoidAlgebra Λ Gf
  hNs : ∀ s, Ns s * nrmS Λ ((Γ ⊓ I s).map π) = nrmS Λ (Γ.map π)
  s0 : S
  Ldet : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I s)), (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) ⟨σ s, hσ s⟩ = 0 →
    ∀ j : ↥(Γ ⊓ I s), π j = 1 → (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) j = 0
  Linv : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I s)) (g : ↥(Γ ⊓ I s)),
    (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (g * ⟨σ s, hσ s⟩ * g⁻¹) = (e : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) ⟨σ s, hσ s⟩
  Lex : ∀ s, ∃ ε : Z1 (regRep Λ π) (Γ ⊓ I s),
    (ε : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) ⟨σ s, hσ s⟩ = nrmS Λ ((Γ ⊓ I s).map π)
  GR : ∀ c : Z1 (regRep Λ π) Γ,
    ∑ s, Ns s * (c : Γ → MonoidAlgebra Λ Gf) ⟨σ s, (Subgroup.mem_inf.1 (hσ s)).1⟩ = 0
  GE1 : ∀ s, ∃ c : Z1 (regRep Λ π) Γ, ∀ s',
    (c : Γ → MonoidAlgebra Λ Gf) ⟨σ s', (Subgroup.mem_inf.1 (hσ s')).1⟩ =
      (if s' = s then nrmS Λ ((Γ ⊓ I s).map π) else 0) - (if s' = s0 then nrmS Λ ((Γ ⊓ I s0).map π) else 0)
  GE2 : ∀ γ : Γ, ∃ c : Z1 (regRep Λ π) Γ, ∀ s',
    (c : Γ → MonoidAlgebra Λ Gf) ⟨σ s', (Subgroup.mem_inf.1 (hσ s')).1⟩ =
      if s' = s0 then nrmS Λ ((Γ ⊓ I s0).map π) * (single (π γ) 1 - 1) else 0

namespace ResHyp

end ResHyp

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Unr =====
section

/-!
# Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)

If `G ∈ A[X]` is monic and every root `y ∈ K̄` of `G` satisfies `y · G'(y) = u` for one unit `u` of `A`, then
the field generated over `K` by the roots of `G` is unramified over `A` (`udField_mem_unramSet`), so every root
lies in `K_U` (`mem_maxUnram_of_ud`). Proof: two distinct roots `a ≠ b` of `G` in the integral closure `S`
give `G = (X - a)(X - b) G₂` over `S`, so `a · G'(a) = (a - b) · a · G₂(a)` and `a - b` is a unit of `S`;
an inertia element moving `a` would put `a - σ a` in a prime.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Unr

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

instance udField_finiteDimensional (G : A[X]) : FiniteDimensional K (udField A K G) :=
  IsSplittingField.finiteDimensional _ (G.map (algebraMap A K))

end Unr

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_HerbQ =====
section

/-!
# S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula

`π : G →* Q` surjective with kernel `H`, ramification functions `R` on `G` and `S` on `Q` satisfying Serre's
quotient formula (IV §1 Prop 3) `i_Q(s) |H| = ∑_{π σ = s} i_G(σ)` for `s ≠ 1` (`QuotFormula`). Then
(Serre IV §3 Lemma 5, Prop 15, Herbrand's theorem):
* `i_Q(s) - 1 = φ_H(i_G(σ_s) - 1)` for a lift `σ_s` of maximal `i` (`toNat_i_eq`);
* `φ_Q(φ_H(m)) = φ_G(m)` whenever `φ_H(m)` is a natural number (`phi_trans`);
* `π(G^v) = Q^v` (`map_upper`): upper numbering is compatible with quotients.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

namespace RamFn

variable {G Q : Type*} [Group G] [Group Q] [Fintype G] [Fintype Q] [DecidableEq Q]
  (R : RamFn G) (S : RamFn Q) (π : G →* Q)

variable {π} (hπ : Function.Surjective π)
include R hπ

/-- Serre IV §3 Prop 15 (at the points needed): `φ_Q(n) = φ_G(m)` when `n = φ_H(m)`. -/
theorem phi_trans (hq : QuotFormula R S π) (m n : ℕ) (hmn : (n : ℚ) = (R.restrict π.ker).phi m) :
    S.phi n = R.phi m := by
  have key : ∀ s : Q, ((S.w s n : ℕ) : ℚ) * Nat.card π.ker = ∑ τ : π.ker, (R.w (R.best hπ s * τ) m : ℚ) := by
    intro s
    by_cases hs : s = 1
    · subst hs
      rw [S.w_one, R.best_one hπ]
      simp_rw [one_mul]
      have : ∀ τ : π.ker, R.w τ m = (R.restrict π.ker).w τ m := fun τ => rfl
      simp_rw [this]
      rw [sum_w (R.restrict π.ker) m, ← hmn]; push_cast; ring
    · obtain ⟨a, ha1, ha⟩ := S.exists_i_eq hs
      obtain ⟨b, hb1, hb⟩ := R.exists_i_eq (R.best_ne_one hπ hs)
      have hta := R.toNat_i_eq S hπ hq hs
      rw [ha, ENat.toNat_coe, jdx, hb, ENat.toNat_coe] at hta
      have hk : ∀ τ : π.ker, R.w (R.best hπ s * τ) m = (R.restrict π.ker).w τ (min (b - 1) m) := by
        intro τ
        rw [w, w, R.i_best_mul hπ s τ, hb, restrict_i, min_assoc]
        congr 2
        rw [← cast_min_enat]; congr 1; omega
      simp_rw [hk]
      rw [sum_w (R.restrict π.ker), S.w_of_eq ha, Nat.cast_min]
      have hmono : (R.restrict π.ker).phi (min (b - 1) m) = min ((R.restrict π.ker).phi (b - 1)) ((R.restrict π.ker).phi m) :=
        (R.restrict π.ker).phi_strictMono.monotone.map_min
      rw [hmono, hta]; push_cast; rw [hmn, min_add_add_right]; ring
  have hsum : (∑ s : Q, (S.w s n : ℚ)) * Nat.card π.ker = ∑ σ : G, (R.w σ m : ℚ) := by
    rw [Finset.sum_mul, R.sum_total hπ]
    exact Finset.sum_congr rfl fun s _ => key s
  have hH : (0 : ℚ) < Nat.card π.ker := cardG_pos (G := π.ker)
  have hQ : (0 : ℚ) < Nat.card Q := cardG_pos (G := Q)
  rw [sum_w S, sum_w R, R.card_eq hπ] at hsum
  have : (S.phi n + 1) * (Nat.card Q * Nat.card π.ker) = (R.phi m + 1) * (Nat.card Q * Nat.card π.ker) := by
    linarith
  have := mul_right_cancel₀ (mul_pos hQ hH).ne' this
  linarith

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LevProd =====
section

/-!
# S4-PD (4), E4B part 1: the product formula at a finite level

For a function field `F / Fq` (S3 setting) and a finite separable level `M / F` inside `F̄`, the places of `M` are
the primes of `B_M = integralClosure (Rfin Fq F) M` (finite) and `B∞_M = integralClosure (Rinf Fq F) M` (over `∞`).
* `valuation_equiv'`, `card_equiv'`: valuations and residue cardinalities are transported along a ring isomorphism of
  Dedekind domains with the same fraction field.
* `finEquivM`, `infEquivM`: `Rfin Fq M ≃+* B_M` and `Rinf Fq M ≃+* B∞_M` (same carrier in `M`).
* `dvd_sum_bdry` (residue sum at a level): if `N ∣ v_y(f)` at every finite place, every finite residue field has
  cardinality `(q^m)^k` and every boundary residue field has cardinality `q^m`, then `N ∣ Σ_w v_w(f)` over the
  boundary places. From the S3 product formula `degS_fin_add_degS_inf` for `M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Transport

variable {S S' : Type*} [CommRing S] [IsDedekindDomain S] [CommRing S'] [IsDedekindDomain S']

theorem mem_equiv_pow_iff' (e : S ≃+* S') (P : HeightOneSpectrum S) (r : S) (n : ℕ) :
    e r ∈ (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal ^ n ↔ r ∈ P.asIdeal ^ n := by
  rw [equiv_asIdeal', ← Ideal.map_pow, ← Ideal.comap_symm, Ideal.mem_comap]
  simp

theorem card_equiv' (e : S ≃+* S') (P : HeightOneSpectrum S) :
    Nat.card (S' ⧸ (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal) = Nat.card (S ⧸ P.asIdeal) :=
  (Nat.card_congr (Ideal.quotientEquiv P.asIdeal _ e (equiv_asIdeal' e P)).toEquiv).symm

end Transport

section Level

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResCard =====
section

/-!
# S4-PD (4), E4B part 3a: residue field cardinalities at a level

* `card_quot_eq_pow`: a finite residue field of a ring receiving a finite field `k1` has `#k1 ^ k` elements.
* `pow_card_pow_sub_mem`: `b ^ (#(B/y) ^ j) ≡ b` modulo a maximal ideal `y` with finite residue field.
* `card_quot_levelField`: if a field `M ⊇ R` contains a primitive `(q^m - 1)`-th root of unity (so `𝔽_{q^m} ⊆ M`),
  every finite residue field of the integral closure of `R` in `M` has `q^(m*k)` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Residue

open CP4a

noncomputable section

variable {Fq : Type} [Field Fq] [Fintype Fq]

/-- Elements of `𝔽_{q^m} ⊆ M` are integral over any `R` with `Fq → R → M`. -/
theorem isIntegral_of_mem_levelField {R M : Type} [CommRing R] [Field M] [Algebra R M] [Algebra Fq R] [Algebra Fq M]
    [IsScalarTower Fq R M] {m : ℕ} (hm : 0 < m) (x : levelField Fq M m) : IsIntegral R (x : M) := by
  have hq1 : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  have hx : (x : M) ^ (Fintype.card Fq ^ m) = x := mem_levelField.1 x.2
  have h1 : IsIntegral Fq (x : M) := ⟨X ^ (Fintype.card Fq ^ m) - X,
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq1), by simp [hx]⟩
  exact h1.tower_top

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResStab =====
section

/-!
# S4-PD E4S arithmetic ResA, part 1: stabilisers in `π₁^geo` and Kummer characters under conjugation

* `stab_mem_inertia`: an element of `π₁^geo` stabilising a boundary prime `Q` of the pro-chart lies in its inertia group
  (every residue class mod `Q` is represented by a constant, and `π₁^geo` fixes the constants).
* `kchar_conj`: `kchar α (γ τ γ⁻¹) = kchar β τ` when `α = γ β` and `γ` fixes `ζ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a
open scoped Pointwise

section Stab

end Stab

section Conj

variable {K E : Type} [Field K] [Field E] [Algebra K E] {N : ℕ} [NeZero N] {ζ : E}

/-- **Kummer characters under conjugation**: if `α = γ β`, `γ ζ = ζ` and `(τ β / β) ^ N = 1`, then
`kchar α (γ τ γ⁻¹) = kchar β τ`. -/
theorem kchar_conj (hζ : IsPrimitiveRoot ζ N) {J J' : Subgroup (E ≃ₐ[K] E)} {γ : E ≃ₐ[K] E} (hγ : γ ζ = ζ)
    {α β : Eˣ} (hβ : (α : E) = γ (β : E)) (τ : J) (hτ' : γ * (τ : E ≃ₐ[K] E) * γ⁻¹ ∈ J')
    (hpow : ((τ : E ≃ₐ[K] E) (β : E) / β) ^ N = 1) :
    kchar hζ (Γ := J') α ⟨γ * (τ : E ≃ₐ[K] E) * γ⁻¹, hτ'⟩ = kchar hζ (Γ := J) β τ := by
  have h1 : (γ * (τ : E ≃ₐ[K] E) * γ⁻¹) (α : E) / α = γ ((τ : E ≃ₐ[K] E) (β : E) / β) := by
    rw [map_div₀, hβ]
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h2 : γ ((τ : E ≃ₐ[K] E) (β : E) / β) = (τ : E ≃ₐ[K] E) (β : E) / β := by
    rw [← epow_dlog hζ hpow]
    exact map_epow hγ _
  show dlog hζ _ = dlog hζ _
  rw [h1, h2]

end Conj

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Shapiro =====
section

/-!
# S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1

A finite etale cover `f : U → V` corresponds to an open subgroup `H = π₁(U)` of finite index in `G = π₁(V)`.
For a representation `σ` of `H` on `M` (a lisse sheaf on `U`), `f_* M` is the coinduced representation
`pushRep Γ H σ` of `G` on `coindV H.subtype σ`: `H`-equivariant functions `F : G → M`, `(g • F) x = F (x * g)`.
The geometric fundamental group of `U` is `Γ ∩ H` (`geoU Γ H`), and `U` is geometrically connected over the
constant field of `V` exactly when `G = H Γ` (hypothesis `hcov`).

Results (over any commutative ring `k`):
* `shapiroH0Equiv : H⁰(Γ, f_* M) ≃ₗ H⁰(Γ ∩ H, M)` (`F ↦ F 1`);
* `shapiroH1 : H¹(Γ, f_* M) →ₗ H¹(Γ ∩ H, M)` (restrict to `Γ ∩ H`, evaluate at `1`): injective (`hcov`), surjective
  (`hcov`, `H` open, representatives of `(Γ ∩ H) \ Γ`, which exist for finite index: `exists_cosetReps`), hence
  `shapiroH1Equiv`;
* `shapiroH1_frobH1`: Shapiro commutes with the operators `T_ψ`, `ψ ∈ H`; in particular with the GEOMETRIC Frobenius
  `F = T_{φ⁻¹}` for a Frobenius lift `φ ∈ π₁(U)` (which is also one for `V`), so purity is preserved.
Part 5 (`Def_RP_CurveCoh_ShapiroCone`) treats the cone `H¹_c`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

open Representation

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) (σ : Representation k H M)

/-! ## Extension from `Γ` to `G = H Γ` -/

section Ext

end Ext

/-! ## Degree 0 -/

/-! ## Degree 1: the map -/

theorem resEv_mem_Z1 {c : Γ → coindV H.subtype σ} (hc : c ∈ Z1 (pushRep H σ) Γ) :
    resEv Γ H σ c ∈ Z1 σ (geoU Γ H) := by
  refine (mem_Z1 _ _ _).mpr ⟨?_, fun a b => ?_⟩
  · exact (((mem_Z1 _ _ c).mp hc).1.comp_continuous (continuous_geoToΓ Γ H)).comp
      (fun F : coindV H.subtype σ => (F : G → M) 1)
  · simp only [resEv_apply]
    rw [geoToΓ_mul, Z1_coind_apply Γ H σ hc, one_mul, geoToΓ_coe, coind_apply_of_mem]

/-! ## Degree 1: surjectivity (the Shapiro lift) -/

variable {Γ H} (R : CosetReps Γ H)

theorem CosetReps.eta_mul (y g : Γ) : R.eta (y * g) = R.eta y * R.eta (R.r y * g) := by
  refine Subtype.ext (Subtype.ext ?_)
  change ((y : G) * g) * (R.r (y * g) : G)⁻¹ =
    ((y : G) * (R.r y : G)⁻¹) * (((R.r y : G) * g) * (R.r (R.r y * g) : G)⁻¹)
  rw [R.r_r_mul]; group

/-- The values on `Γ` of the Shapiro lift of a cochain `a` on `Γ ∩ H`: `y ↦ σ(η y) (a (η (r y * γ)))`. -/
def liftVal (a : geoU Γ H → M) (γ y : Γ) : M := σ (R.eta y : H) (a (R.eta (R.r y * γ)))

theorem liftVal_equiv (a : geoU Γ H → M) (γ : Γ) : EquivOnΓ Γ H σ (liftVal σ R a γ) := by
  intro h y y' hy
  have hr : R.r y' = R.r y := R.coset _ _ (by rw [hy]; simpa using h.2)
  have he : (R.eta y' : H) = h * (R.eta y : H) := Subtype.ext (by
    change (y' : G) * (R.r y' : G)⁻¹ = h * ((y : G) * (R.r y : G)⁻¹)
    rw [hr, hy, mul_assoc])
  simp only [liftVal, hr, he, map_mul]; rfl

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtLpsi_BrPt =====
section

/-!
# S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point

`A` a domain with fraction field `K`, an `F_q`-algebra; `f ∈ A` is `γA f ∈ Γ(Spec A, ⊤)` and `ιA` the `F_q`-structure.
At the generic geometric point `η̄` (`Ω = κ(η)^sep`), `topHom η̄ (γA a)` is `a` seen in `Ω` through
`genEmb : K_U → Ω` (**`topHom_gen'`**). With `r = asRoot f` (`r^q - r + f = 0`), `y := genEmb (-r)` solves
`y^q - y = f` (**`yGen_root`**); `σ ∈ Gal(Ω/κ(η))` moves it by `-asVal (genToPi1 σ) f` (**`actOfL_gen`**), so
`σ` acts on the stalk isomorphism `bridgeStalk : L_ψ(f)_η̄ ≅ Λ` (through the lift at `y`) by
`lpsiChar f (genToPi1 σ)` (**`bridgeStalk_aut`**, morphism form; the `fibRep` form is in part 14). Everything is
stated with `pull (cls ..)`, not `Lpsi` (kernel rule).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.ArtinSchreier

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Top

end Top

section Gen

variable (Fq : Type) [Field Fq] [Fintype Fq] (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A]

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K]

omit [Fintype Fq] in
theorem topHom_ιA (c : Fq) : topHom (etaA A).pt (ιA Fq A c) = genEmb A K (cU Fq A K c) := by
  rw [ιA, RingHom.comp_apply, topHom_gen' A K, cU, IsScalarTower.algebraMap_apply Fq A K c]

end Gen

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_Swan_GlobC =====
section

/-!
# S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`

For a finite separable `L / Fq(X)` the chart at infinity `infChart Fq L = integralClosure O_∞ L` is a Dedekind
domain, finite and free over `O_∞`, with finite residue rings (instances below, as in `S3-Places_B` for `Rinf`).
For a Galois cover `C : GalCover A` with function field `L`, a nonzero prime `P` of the chart gives local data
`C.infLocData Fq L P : LocData (infInertia P) L` (the `P`-adic valuation on `L` with the inertia group at `P`),
hence a ramification function `C.infRamFn` on the inertia group and the Swan conductor `C.swanInf ρ P` of a
representation `ρ` of the cover group at `P`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section InfChart

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] (L : Type) [Field L] [Algebra (RatFunc Fq) L]
  [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L]

instance infChart_isDedekindDomain : IsDedekindDomain (infChart Fq L) :=
  integralClosure.isDedekindDomain (Places.Oinf Fq) (RatFunc Fq) L

end InfChart

section SwanInf

end SwanInf

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Swan_GlobPc =====
section

/-!
# S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place

If `τ • P = P'` for two height-one primes of a Dedekind domain with a Galois action, then
`v_{P'}(τ x) = v_P(x)` (`adicAdd_smul_eq`), conjugation `σ ↦ τ⁻¹ σ τ` maps the inertia group of `P'` onto that
of `P` (`conjInertia`), and the two inertia local data form a `LocData.Tower` along `τ` with trivial kernel
(`conjTower`). Isomorphic representations have equal Swan conductors and breaks (`RamFn.swan_equiv`,
`RamFn.allBrk_equiv`), so the Swan conductor and breaks of `ρ` restricted to inertia agree at `P` and `P'`.
At `∞` the base `O_∞` is local, so the cover group acts transitively on the places over `∞`
(`GalCover.exists_smul_inf`), giving `GalCover.swanInf_eq` and `GalCover.allBrkInf_eq`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson

namespace Swan

section AdicConj

end AdicConj

section ConjInertia

variable {S : Type*} [CommRing S] {G : Type*} [Group G] [MulSemiringAction G S]

theorem conjInertia_surjective (τ : G) {Q Q' : Ideal S} (h : τ • Q = Q') :
    Function.Surjective (conjInertia τ h) := by
  intro g
  have h' : τ⁻¹ • Q' = Q := by rw [← h, inv_smul_smul]
  have hm := conj_mem_inertia τ⁻¹ h' g.2
  rw [inv_inv] at hm
  exact ⟨⟨_, hm⟩, Subtype.ext (by show τ⁻¹ * (τ * (g : G) * τ⁻¹) * τ = g; group)⟩

theorem conjInertia_injective (τ : G) {Q Q' : Ideal S} (h : τ • Q = Q') :
    Function.Injective (conjInertia τ h) := by
  intro a b hab
  have : τ⁻¹ * (a : G) * τ = τ⁻¹ * b * τ := congrArg Subtype.val hab
  exact Subtype.ext (by simpa using this)

end ConjInertia

section ConjTower

end ConjTower

section RepEquiv

namespace RamFn

end RamFn

end RepEquiv

section ConjRep

variable {G : Type*} [Group G] {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

variable {S : Type*} [CommRing S] [MulSemiringAction G S]

/-- `ρ` on the inertia of `τ • Q` is conjugate (by `ρ τ`) to `ρ` on the inertia of `Q` pulled back along
conjugation. -/
theorem conj_rep_intertwine (τ : G) {Q Q' : Ideal S} (h : τ • Q = Q') (g : Q'.inertia G) (v : V) :
    (ρ.comp (Q'.inertia G).subtype) g (repEquiv ρ τ v) =
      repEquiv ρ τ (((ρ.comp (Q.inertia G).subtype).comp (conjInertia τ h)) g v) := by
  show ρ (g : G) (ρ τ v) = ρ τ (ρ (τ⁻¹ * (g : G) * τ) v)
  rw [show (τ⁻¹ * (g : G) * τ : G) = τ⁻¹ * ((g : G) * τ) by group, map_mul, Module.End.mul_apply,
    ρ.self_inv_apply, map_mul, Module.End.mul_apply]

end ConjRep

section ConjSwan

end ConjSwan

end Swan

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Place

end Place

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Lefschetz_OinfInt =====
section

/-!
# S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`

* `frobK`, `mem_range_of_pow_card`: the elements of `k` fixed by `x ↦ x^q` are those of `𝔽_q`.
* `conjPoly`, `exists_rationalize`: every `Q ≠ 0` in `k[X]` has a multiple `Q N = R` with `R ∈ 𝔽_q[X]`
  (`R = ∏_j Q^{σ^j}`, the norm).
* `isIntegral_of_mem_Oinf`: for any algebra `𝔽_q(X) → k(X)` extending `𝔽_q[X] → k[X]`, every `f ∈ O_∞(k)`
  is integral over `O_∞(𝔽_q)` (`f = P N / R` with `deg (P N) ≤ deg R`, a sum of constants times `X^n / R`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places

noncomputable section

section Frob

variable (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Algebra Fq k]

/-- Rationalizing a denominator: `Q * N ∈ 𝔽_q[X]`. -/
theorem exists_rationalize (Q : k[X]) (hQ : Q ≠ 0) :
    ∃ (N : k[X]) (R : Fq[X]), R ≠ 0 ∧ Q * N = R.map (algebraMap Fq k) := by
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank Fq k = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := Fq) (M := k)).ne'
  have hmem : (∏ j ∈ Finset.range (Module.finrank Fq k), conjPoly Fq k Q j) ∈
      (Polynomial.mapRingHom (algebraMap Fq k)).range := by
    rw [Polynomial.mem_map_range]
    intro n
    have h := congrArg (fun p : k[X] => p.coeff n) (conjPoly_prod_fixed Fq k Q hQ)
    simp only [Polynomial.coeff_map] at h
    obtain ⟨c, hc⟩ := mem_range_of_pow_card Fq k _ h
    exact ⟨c, hc⟩
  obtain ⟨R, hR⟩ := hmem
  have hne : (∏ j ∈ Finset.range (Module.finrank Fq k), conjPoly Fq k Q j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => conjPoly_ne_zero Fq k hQ j
  have hR' : R.map (algebraMap Fq k) = ∏ j ∈ Finset.range (Module.finrank Fq k), conjPoly Fq k Q j := hR
  refine ⟨∏ j ∈ Finset.range d, conjPoly Fq k Q (j + 1), R, ?_, ?_⟩
  · rintro rfl
    apply hne
    rw [← hR', Polynomial.map_zero]
  · rw [hR', hd, Finset.prod_range_succ' (conjPoly Fq k Q) d, conjPoly_zero, mul_comm]

end Frob

section OinfInt

end OinfInt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrExt =====
section

/-!
# S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`

Easy direction of "`K_U` is the maximal unramified extension of `E` too": for `E ≤ M` with `M` unramified finite
Galois over `K`, `M` viewed over `E` (`IntermediateField.extendScalars h`) is unramified finite Galois over `E`
(`unrIn_extendScalars`): `Gal(M/E) → Gal(M/K)` is injective and maps inertia into inertia (`mem_inertia_comap`,
`inertia_eq_bot_of_injective`). Hence every point of `K_U` lies in an `E`-unramified finite Galois subextension
(`exists_unrIn_of_mem`), when `E ⊆ K_U` is finite over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section InertiaHom

end InertiaHom

section Ext

variable (A : Type) {K Ω : Type} [CommRing A] [Field K] [Algebra A K] [Field Ω] [Algebra K Ω] [Algebra A Ω]
  [IsScalarTower A K Ω]

variable {E M : IntermediateField K Ω} (h : E ≤ M)

/-- `Gal(M/E) → Gal(M/K)`. -/
def galExt : (IntermediateField.extendScalars h ≃ₐ[E] IntermediateField.extendScalars h) →* (M ≃ₐ[K] M) where
  toFun σ := (eExt h).trans ((σ.restrictScalars K).trans (eExt h).symm)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The integral closures of `A` in `M` and in `IntermediateField.extendScalars h` (same values). -/
def intClExt : integralClosure A M →+* integralClosure A (IntermediateField.extendScalars h) where
  toFun x := ⟨eExt h x, IntermediateField.coe_isIntegral_iff.mp
    (IntermediateField.coe_isIntegral_iff.mpr x.2 : IsIntegral A ((x : M) : Ω))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end Ext

section Mem

end Mem

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

theorem isConst_pow_iff {L : Type} [Field L] (q : ℕ) {d : ℕ} (hd : 0 < d) (x : L) :
    IsConst (q ^ d) x ↔ IsConst q x := by
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨d * n, Nat.mul_pos hd hn, by rwa [pow_mul]⟩
  · exact isConst_pow_of d

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K) [FiniteDimensional K E]

theorem eExt_val (x : maxUnram A K) :
    ((eExt hE x : IntermediateField.extendScalars hE) : AlgebraicClosure K) = (x : AlgebraicClosure K) := rfl

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_ShapiroCone =====
section

/-!
# S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)

Setting of part 4 (`Def_RP_CurveCoh_Shapiro`): a finite etale cover `f : U → V` with `H = π₁(U) ≤ G = π₁(V)`,
`Γ = π₁^geo(V)`, `Γ ∩ H = π₁^geo(U)` (`geoU Γ H`), `f_* M = pushRep H σ` (coinduction).

Boundary data. `I s` (`s : S`) is the inertia at the boundary point `s` of `V`. The boundary points of `U` over `s`
are the double cosets `(Γ ∩ H) \ Γ / (I s ∩ Γ)`; we index them by `t : T` with `π t = s` and a representative
`x_t = xT t ∈ Γ`, and `J t ≤ H` is the inertia at `t`. The three hypotheses say exactly this:
* `InertiaLift`: on `Γ ∩ H`, `J t = x_t I_{π t} x_t⁻¹`;
* `DCover`: every `y ∈ Γ` is `h * x_t * g` with `h ∈ Γ ∩ H`, `π t = s`, `g ∈ I s ∩ Γ`;
* `DDisj`: the double cosets of distinct `x_t` over the same `s` are disjoint.

Results (any commutative ring `k`):
* `shapiroH1c : H¹_c(Γ, {I_s}; f_* M) →ₗ H¹_c(Γ ∩ H, {J_t}; M)`, `(c, b) ↦ (c|_{Γ∩H}(·)(1), (b_{π t}(x_t) - c(x_t)(1))_t)`;
* `shapiroH1c_injective` (`hcov`, `DCover`), `shapiroH1c_surjective` (+ `DDisj`, `H` open, coset representatives),
  `shapiroH1cEquiv`;
* `h1cToH1_shapiroH1c`: compatible with the forgetful map `H¹_c → H¹` and degree-1 Shapiro (part 4).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

open Representation

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) (σ : Representation k H M)
  {S T : Type} (I : S → Subgroup G) (J : T → Subgroup H) (π : T → S) (xT : T → Γ)

/-! ## Identities for cocycles with values in `f_* M` -/

theorem Z1c_coind_cone {p : (Γ → coindV H.subtype σ) × (S → coindV H.subtype σ)}
    (hp : p ∈ Z1c (pushRep H σ) Γ I) (s : S) (g : Γ) (hg : (g : G) ∈ I s) (x : G) :
    ((p.1 g : coindV H.subtype σ) : G → M) x =
      ((p.2 s : coindV H.subtype σ) : G → M) (x * g) - ((p.2 s : coindV H.subtype σ) : G → M) x :=
  congrArg (fun F : coindV H.subtype σ => (F : G → M) x) (((mem_Z1c _ _ _ p).mp hp).2 s g hg)

/-- `c(h x g)(1) = c(h)(1) + h (c(x)(1) + c(g)(x))` for `h ∈ Γ ∩ H`. -/
theorem Z1_coind_dec {c : Γ → coindV H.subtype σ} (hc : c ∈ Z1 (pushRep H σ) Γ) (h : geoU Γ H)
    (x g y : Γ) (hy : (y : G) = ((h : H) : G) * x * g) :
    ((c y : coindV H.subtype σ) : G → M) 1 = resEv Γ H σ c h +
      σ (h : H) (((c x : coindV H.subtype σ) : G → M) 1 + ((c g : coindV H.subtype σ) : G → M) x) := by
  have hy' : y = geoToΓ Γ H h * (x * g) := Subtype.ext (by rw [hy]; simp [mul_assoc])
  rw [hy', Z1_coind_apply Γ H σ hc (geoToΓ Γ H h) (x * g) 1, one_mul, geoToΓ_coe, coind_apply_of_mem,
    Z1_coind_apply Γ H σ hc x g 1, one_mul, resEv_apply]

/-! ## The map -/

/-! ## Injectivity -/

/-! ## Surjectivity -/

/-- Independence of the boundary correction `σ(h) b'_t - c'(h)` from the decomposition `y = h x_t g`. -/
theorem beta_indep (hJ : InertiaLift Γ H I J π xT) (hD : DDisj Γ H I π xT)
    {q : (geoU Γ H → M) × (T → M)} (hq : q ∈ Z1c σ (geoU Γ H) J) {s : S} {y : Γ} {t t0 : T}
    {h h0 : geoU Γ H} {g g0 : Γ}
    (ht : π t = s) (hg : (g : G) ∈ I s) (hy : (y : G) = ((h : H) : G) * xT t * g)
    (ht0 : π t0 = s) (hg0 : (g0 : G) ∈ I s) (hy0 : (y : G) = ((h0 : H) : G) * xT t0 * g0) :
    σ (h : H) (q.2 t) - q.1 h = σ (h0 : H) (q.2 t0) - q.1 h0 := by
  have e0 : ((h : H) : G) * xT t * g = ((h0 : H) : G) * xT t0 * g0 := hy.symm.trans hy0
  have htt : t = t0 := by
    refine hD t t0 (ht.trans ht0.symm) (h⁻¹ * h0) (g0 * g⁻¹) ?_ ?_
    · rw [ht]; exact (I s).mul_mem hg0 ((I s).inv_mem hg)
    · show (xT t : G) = (((h : H) : G)⁻¹ * ((h0 : H) : G)) * xT t0 * ((g0 : G) * (g : G)⁻¹)
      calc (xT t : G) = ((h : H) : G)⁻¹ * (((h : H) : G) * xT t * g) * (g : G)⁻¹ := by group
        _ = _ := by rw [e0]; group
  rw [← htt] at hy0 e0 ⊢
  have h0eq : ((h0 : H) : G) = ((h : H) : G) * xT t * g * (g0 : G)⁻¹ * (xT t : G)⁻¹ := by
    rw [e0]; group
  have hconj : (xT t : G)⁻¹ * (((h⁻¹ * h0 : geoU Γ H) : H) : G) * xT t = (g : G) * (g0 : G)⁻¹ := by
    show (xT t : G)⁻¹ * (((h : H) : G)⁻¹ * ((h0 : H) : G)) * xT t = _
    rw [h0eq]; group
  have huJ : ((h⁻¹ * h0 : geoU Γ H) : H) ∈ J t :=
    (hJ t _).mpr (by rw [hconj, ht]; exact (I s).mul_mem hg ((I s).inv_mem hg0))
  have hcu : q.1 (h⁻¹ * h0) = σ ((h⁻¹ * h0 : geoU Γ H) : H) (q.2 t) - q.2 t :=
    ((mem_Z1c _ _ _ q).mp hq).2 t _ huJ
  have hcoc : q.1 h0 = q.1 h + σ (h : H) (q.1 (h⁻¹ * h0)) := by
    have := ((mem_Z1 _ _ _).mp ((mem_Z1c _ _ _ q).mp hq).1).2 h (h⁻¹ * h0)
    rwa [mul_inv_cancel_left] at this
  have hmul : (h : H) * ((h⁻¹ * h0 : geoU Γ H) : H) = (h0 : H) := by simp
  rw [hcoc, hcu, map_sub, rep_mul_apply σ, hmul]
  abel

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockCone2 =====
section

/-!
# S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup

For a block `ω = π(Γ) a` fixed by `ω ↦ π(ψ') ω γ`, the block `PB ω (PC)` is a retract of the cone `KN` of
the coinduced module `NB = coind_{H ∩ G'}^{G'} σH` over `G' ⊇ Γ`, through `QB` (built from `qB`) and `JB` (built
from `jB`), compatibly with Frobenius:
* `QB_JB : QB ∘ JB = id`, `PB_eq_JB_QB : PB ω = JB ∘ QB`, `QB_op : QB ∘ op = frobKN ∘ QB`;
* headline `trace_block_eq`: `Tr(PB ω ∘ op | PC^i) = Tr(frobKN | KN^i)`;
* `KN_projective`, `KN_finite`, `KN_free` (over a local ring): `KN^i` is a retract of `PC^i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section Homs

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (G' : Subgroup G)

theorem downIs_cont (s : S) : Continuous (downIs Γ I G' s) :=
  continuous_induced_rng.2 (show Continuous fun x : ↥(Γ.subgroupOf G' ⊓ (I s).subgroupOf G') => ((x : G') : G) from
    continuous_subtype_val.comp continuous_subtype_val)

variable {Γ G'} (hΓ : Γ ≤ G')

theorem liftIs_cont (s : S) : Continuous (liftIs I hΓ s) :=
  continuous_induced_rng.2 (continuous_induced_rng.2
    (show Continuous fun x : ↥(Γ ⊓ I s) => (x : G) from continuous_subtype_val))

end Homs

section Tri2

end Tri2

section Cone

end Cone

section Free

end Free

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Euler =====
section

/-!
# S4-Lefschetz L1: Euler characteristic of traces for a three-term complex

Over a local ring, for a complex `K⁰ → K¹ → K²` of free finite modules with injective `d⁰` and free finite
cohomology `H¹ = ker d¹ / im d⁰`, `H² = coker d¹`, an endomorphism `(f⁰, f¹, f²)` of the complex satisfies
`Tr f⁰ - Tr f¹ + Tr f² = Tr(f | H²) - Tr(f | H¹)` (`euler3`). The tools: traces along a split short exact sequence
(`trace_split`), the splitting of `0 → Q → P → P ⧸ Q → 0` when `P ⧸ Q` is free (`trace_eq_restrict_add_quot`), and
freeness of such `Q` over a local ring (`sub_free_finite`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Lefschetz

open LinearMap (trace)

noncomputable section

section Intw

end Intw

section Split

end Split

section Quot

variable {R : Type*} [CommRing R] {P : Type*} [AddCommGroup P] [Module R P] (Q : Submodule R P)

variable [Module.Free R (P ⧸ Q)]

/-- Over a local ring, a submodule of a free finite module with free quotient is free and finite. -/
theorem sub_free_finite [IsLocalRing R] [Module.Free R P] [Module.Finite R P] :
    Module.Free R Q ∧ Module.Finite R Q := by
  obtain ⟨s, hs⟩ := exists_sec Q
  have hri := retr_subtype Q hs
  have : Module.Projective R Q := Module.Projective.of_split Q.subtype (retr Q hs) hri
  have : Module.Finite R Q :=
    Module.Finite.of_surjective (retr Q hs) (fun v => ⟨Q.subtype v, LinearMap.congr_fun hri v⟩)
  exact ⟨Module.free_of_flat_of_isLocalRing, inferInstance⟩

end Quot

section Euler

variable {R : Type*} [CommRing R] {K0 K1 K2 : Type*} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
  [AddCommGroup K2] [Module R K2] (d0 : K0 →ₗ[R] K1) (d1 : K1 →ₗ[R] K2) (hd : ∀ x, d1 (d0 x) = 0)

variable {d0 d1} {f0 : K0 →ₗ[R] K0} {f1 : K1 →ₗ[R] K1} {f2 : K2 →ₗ[R] K2}

/-- The endomorphism of `H¹`. -/
def mapH1 (h0 : ∀ x, f1 (d0 x) = d0 (f0 x)) (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) : Hc1 d0 d1 hd →ₗ[R] Hc1 d0 d1 hd :=
  Submodule.mapQ _ _ (fZ h1) fun z hz => mem_range_d0Z hd h0 h1 z hz

end Euler

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_LisseDuality_Amb =====
section

/-!
# S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group

For subgroups `Δ₁ ≤ G₁`, `Δ₂ ≤ G₂`, a continuous isomorphism `e : Δ₁ ≃ₜ* Δ₂` intertwining `ρ₁` and `ρ₂`
(`Intw`) and matching the boundary subgroups (`IntwI`), the cocycle and cohomology groups are transported:
`z1Tr : Z¹(Δ₁, ρ₁) ≃ Z¹(Δ₂, ρ₂)`, `h1Tr`, `z1cTr`, `h1cTr` and (with `infTr` on `Δ ⊓ I s`) `h2kTr` on the cone `H²`.
Used for the ambient change `G ⇝ K·Γ` in the disconnected case of lisse duality.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open CurveCoh PerfectCx

noncomputable section

section Tr

variable {k : Type} [CommRing k] {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁]
  [TopologicalSpace G₂] {M : Type} [AddCommGroup M] [Module k M]
  {ρ₁ : Representation k G₁ M} {ρ₂ : Representation k G₂ M} {Δ₁ : Subgroup G₁} {Δ₂ : Subgroup G₂}

variable {e : Δ₁ ≃ₜ* Δ₂}

/-! ## The compactly supported part -/

variable {S : Type} {I₁ : S → Subgroup G₁} {I₂ : S → Subgroup G₂}

theorem z1c_comp (h : Intw ρ₁ ρ₂ e) (hI : IntwI I₁ I₂ e) {p : (Δ₂ → M) × (S → M)} (hp : p ∈ Z1c ρ₂ Δ₂ I₂) :
    (p.1 ∘ e, p.2) ∈ Z1c ρ₁ Δ₁ I₁ := by
  obtain ⟨hz, hb⟩ := (mem_Z1c ρ₂ Δ₂ I₂ p).1 hp
  refine (mem_Z1c ρ₁ Δ₁ I₁ _).2 ⟨z1_comp h hz, fun s g hg => ?_⟩
  simp only [Function.comp_apply, hb s (e g) ((hI s g).1 hg), h g]

/-! ## The boundary groups and the cone `H²` -/

end Tr

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H2Sh =====
section

/-!
# S4-Lefschetz, L4i3: `H²_c` of an induced trivial module

For `G = H·Γ` with finitely many cosets (`R : CosetReps Γ H`) and `σ` the trivial representation of `H` on `k`,
`H²_c(Γ; Ind_H^G k) = (Ind_H^G k)_Γ ≃ k` by summing over the coset representatives, and every Frobenius
`frobH2c ψ χ` acts there as `χ`.

* `indH` (the indicator of `H`), `sumMap`, `coind_decomp`, `sumMap_rho`, `mk_eq_smul`;
* `h2ShEquiv : H2c (pushRep H σ) Γ ≃ₗ[k] k`, `frobH2c_ind : frobH2c (pushRep H σ) Γ ψ χ = χ • 1`;
* **`trace_frobH2c_ind`**: `Tr(frobH2c ψ χ ^ m | H²_c(Γ; Ind_H^G k)) = χ ^ m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation

section H2Sh

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {Γ H : Subgroup G} (σ : Representation k H k)

variable (R : CosetReps Γ H)

theorem cr_r_of_mem (c : Γ) (hc : c ∈ Set.range R.r) : R.r c = c := by
  obtain ⟨y, rfl⟩ := hc
  simpa using R.r_r_mul y 1

theorem cr_mem_iff (c y : Γ) (hc : c ∈ Set.range R.r) : (c : G) * (y : G)⁻¹ ∈ H ↔ c = R.r y := by
  constructor
  · intro h
    rw [← cr_r_of_mem R c hc]
    exact R.coset y c h
  · rintro rfl
    have h := H.inv_mem (R.mem y)
    rwa [mul_inv_rev, inv_inv] at h

theorem sumMap_apply (F : coindV H.subtype σ) : sumMap σ R F = ∑ c ∈ R.fin.toFinset, (F : G → k) c := rfl

end H2Sh

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Red =====
section

/-!
# S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)

`Λ' = Λ/(t)` is encoded as a `Λ`-algebra with `algebraMap` onto, `t ↦ 0` and kernel `t Λ`. A `Λ`-linear `f : V → V'`
onto a `Λ'`-module with kernel in `t V` induces `Λ' ⊗ V ≃ V'` (`redEquiv`), which intertwines base changes of maps
compatible with the reductions (`redEquiv_comm`); Hattori–Stallings traces then reduce (`hs_red_of`). For
`A = Λ[Gf]`: coefficientwise reduction `redA` (onto, kernel `t A`) and the induced map on cocycles
`redZ1 : Z¹(Δ; Λ[Gf]) → Z¹(Δ; Λ'[Gf])`, onto with kernel `t Z¹` under `H2All` (`redZ1_surjective`, `redZ1_ker`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct

noncomputable section

section BC

end BC

section RedA

end RedA

section RedZ1

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {Gf : Type} [Group Gf] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf)

theorem redA_regRep (g : G) (a : MonoidAlgebra Λ Gf) :
    redA Λ Λ' Gf (regRep Λ π g a) = regRep Λ' π g (redA Λ Λ' Gf a) :=
  redA_mul_single _ _

variable (Λ Λ') in
/-- `G` acting on `Λ'[Gf]` by left multiplication through `π`, as a `Λ`-representation. -/
def regRepR : Representation Λ G (MonoidAlgebra Λ' Gf) where
  toFun g := (regRep Λ' π g).restrictScalars Λ
  map_one' := LinearMap.ext fun a => show regRep Λ' π 1 a = a by rw [map_one]; rfl
  map_mul' x y := LinearMap.ext fun a =>
    show regRep Λ' π (x * y) a = regRep Λ' π x (regRep Λ' π y a) by rw [map_mul]; rfl

end RedZ1

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_InstA1 =====
section

/-!
# S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`

`k` algebraically closed and algebraic over the finite field `𝔽_q`, `FK = Frac k[X]` (any `IsFractionRing`).
The algebras `𝔽_q[X] → k[X]`, `𝔽_q[X] → FK`, `𝔽_q(X) → FK`, `k → FK` are local (`algPK`, `algPF`, `algRF`,
`algKF`); the field hypotheses of `cmp` are `hgen_A1`, `hcl_A1`, `isAlgebraic_A1`, `hq_A1`; the ring one
`isIntegral_A1`. Exports **`cmpA1`**, **`iotaA1`** (a ring isomorphism), **`cmpA1_apply`**, and the
restriction lemmas **`iotaA1_algebraMap`**, **`iotaA1_C`** (`k` goes to the constants through `kA1`),
**`iotaA1_X`** (`X ↦ X`), `kA1_surj` (every constant of `𝔽_q(X)‾` is `kA1 c`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section A1

variable (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [IsFractionRing k[X] FK] in
theorem hcl_A1 [IsAlgClosed k] :
    ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x :=
  letI := algKF k FK
  hcl_of_isAlgClosed p FK k

end A1

section CmpA1

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Shf =====
section

/-!
# S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)

* `shiftE R`: the shift `s ↦ (k ↦ s (k + 1))` on `ℕ → R`; `aeval_shiftE_apply`:
  `aeval (shiftE R) P s k = Σ_{j ≤ deg P} P_j s (k + j)`.
* closure: `aeval_add_of`, `aeval_sub_of`, `aeval_prod_sum` (a product annihilates a sum);
  annihilators: `aeval_X_sub_C_geom` (`c^k`), `aeval_X_pow_sub_one` (`n`-periodic), `aeval_prod_powsum`
  (power sums of a multiset); `aeval_int_of_complex` (descent from `ℂ` to `ℤ`).
* `dil d a m = [d ∣ m] d a(m/d)`; `aeval_expand_dil_eq_zero`: `P(X)` kills `a` ⟹ `P(X^d)` kills `dil d a`.
* **`exists_rec_weil`**: for `a k = 1 + Q^k - Σ_{α ∈ c} α^k` with `Π α = Q^g` and `Π (X - α) ∈ ℤ[X]`, the sequence
  `dil d a - Σ_i [n_i ∣ m] n_i` satisfies an integer recurrence with leading coefficient `± Q^(g+1)`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

section Shift

end Shift

section Dil

end Dil

/-- **Weil recurrence.** `a k = 1 + Q^k - Σ_{α ∈ c} α^k` (all `k`), `Π α = Q^g`, `Π (X - α) = P0` over `ℤ`: the
sequence `dil d a - Σ_i [n_i ∣ m] n_i` satisfies an integer recurrence whose coefficient `P_0 = ± Q^(g+1)`. -/
theorem exists_rec_weil {d : ℕ} (hd : 0 < d) (Q g : ℕ) (c : Multiset ℂ) (hprod : c.prod = (Q : ℂ) ^ g)
    (P0 : ℤ[X]) (hP0 : P0.map (Int.castRingHom ℂ) = (c.map fun r => X - C r).prod) (a : ℕ → ℤ)
    (ha : ∀ k, (a k : ℂ) = 1 + (Q : ℂ) ^ k - (c.map (· ^ k)).sum) {ι : Type} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) :
    ∃ P : ℤ[X], (∃ σ : ℤ, σ ^ 2 = 1 ∧ P.coeff 0 = σ * (Q : ℤ) ^ (g + 1)) ∧
      aeval (shiftE ℤ) P (dil d a - ∑ i, fun m => if n i ∣ m then (n i : ℤ) else 0) = 0 := by
  refine ⟨expand ℤ d ((X - C 1) * (X - C (Q : ℤ)) * P0) * ∏ i, (X ^ n i - 1),
    ⟨(-1) ^ (Multiset.card c + Fintype.card ι), by rw [← pow_mul, mul_comm, pow_mul]; simp, ?_⟩, ?_⟩
  · have h0 : ((P0.eval 0 : ℤ) : ℂ) = (-1) ^ Multiset.card c * (Q : ℂ) ^ g := by
      have h1 := congrArg (eval (0 : ℂ)) hP0
      rw [eval_zero_map, eval_multiset_prod, Multiset.map_map] at h1
      simp only [Function.comp_def, eval_sub, eval_X, eval_C, zero_sub] at h1
      rw [Multiset.prod_map_neg, hprod] at h1
      simpa using h1
    have h0' : P0.eval 0 = (-1) ^ Multiset.card c * (Q : ℤ) ^ g := by exact_mod_cast h0
    have hprodn : ∏ i, ((X : ℤ[X]) ^ n i - 1).coeff 0 = (-1) ^ Fintype.card ι := by
      rw [Finset.prod_congr rfl fun i _ => (show ((X : ℤ[X]) ^ n i - 1).coeff 0 = -1 by
        rw [coeff_sub, coeff_X_pow, if_neg (hn i).ne, coeff_one_zero, zero_sub]), Finset.prod_const,
        Finset.card_univ]
    rw [mul_coeff_zero, coeff_zero_prod, hprodn, coeff_zero_eq_eval_zero, expand_eval,
      zero_pow hd.ne', eval_mul, eval_mul, h0']
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    ring
  · have hA : aeval (shiftE ℤ) ((X - C 1) * (X - C (Q : ℤ)) * P0) a = 0 := by
      apply aeval_int_of_complex
      have hs : (fun k => (a k : ℂ)) = ((fun k => (1 : ℂ) ^ k) + fun k => (Q : ℂ) ^ k) -
          fun k => (c.map (· ^ k)).sum := by
        funext k
        simp [ha k]
      have hpol : ((X - C 1) * (X - C (Q : ℤ)) * P0).map (Int.castRingHom ℂ) =
          (X - C 1) * (X - C (Q : ℂ)) * (c.map fun r => X - C r).prod := by
        rw [Polynomial.map_mul, Polynomial.map_mul, hP0, Polynomial.map_sub, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, eq_intCast, eq_intCast, Int.cast_one,
          Int.cast_natCast]
      rw [hpol, hs]
      exact aeval_sub_of _ _ (aeval_add_of _ _ (aeval_X_sub_C_geom 1) (aeval_X_sub_C_geom _))
        (aeval_prod_powsum c)
    have hB : aeval (shiftE ℤ) (∏ i ∈ Finset.univ, (X ^ n i - 1 : ℤ[X]))
        (∑ i ∈ Finset.univ, fun m => if n i ∣ m then (n i : ℤ) else 0) = 0 :=
      aeval_prod_sum Finset.univ (fun i => (X ^ n i - 1 : ℤ[X]))
        (fun i m => if n i ∣ m then (n i : ℤ) else 0) fun i _ => aeval_X_pow_sub_one fun k => by
          show (if n i ∣ k + n i then (n i : ℤ) else 0) = if n i ∣ k then (n i : ℤ) else 0
          simp only [Nat.dvd_add_self_right]
    exact aeval_sub_of _ _ (aeval_expand_dil_eq_zero hd hA) hB

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Lvl =====
section

/-!
# S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)

For an algebraically closed `𝔽_q`-algebra `Ω` and `m > 0`:
* `exists_prim_level_alg`: a primitive `(q^m - 1)`-th root of unity in `Ω`;
* `finrank_levelField_alg`, `finite_levelField_alg`: `[𝔽_{q^m} : 𝔽_q] = m` for `levelField 𝔽_q Ω m`;
* **`card_fixed_eq_card_algHom`**: `#{v : C → Ω | v|_{𝔽_q} = alg, v^{q^m} = v} = #Hom_{𝔽_q}(C, levelField 𝔽_q Ω m)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.GOS

noncomputable section

open CP4a

section Lvl

variable {Fq : Type} [Field Fq] [Fintype Fq] {Ω : Type} [Field Ω] [Algebra Fq Ω]

/-- **Fixed points as algebra maps into `𝔽_{q^m}`.** -/
theorem card_fixed_eq_card_algHom (C : Type) [CommRing C] [Algebra Fq C] (m : ℕ) :
    Nat.card {v : C →+* Ω // v.comp (algebraMap Fq C) = algebraMap Fq Ω ∧
      ∀ r, v r ^ (Fintype.card Fq ^ m) = v r} = Nat.card (C →ₐ[Fq] levelField Fq Ω m) := by
  refine Nat.card_congr
    { toFun := fun v => toLevelHom v.1 (fun r => mem_levelField.2 (v.2.2 r))
        (fun a => RingHom.congr_fun v.2.1 a)
      invFun := fun φ => ⟨(levelField Fq Ω m).val.toRingHom.comp φ.toRingHom,
        RingHom.ext fun a => by
          show ((φ (algebraMap Fq C a) : levelField Fq Ω m) : Ω) = algebraMap Fq Ω a
          rw [φ.commutes]
          rfl,
        fun r => mem_levelField.1 (φ r).2⟩
      left_inv := fun v => Subtype.ext (RingHom.ext fun r => rfl)
      right_inv := fun φ => AlgHom.ext fun r => Subtype.ext rfl }

end Lvl

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Fer =====
section

/-!
# S4-GOS-B, part Fer: Fermat congruence for characters over `𝔽_l`

* `trace_pow_prime`: `Tr(f ^ l) = Tr(f)` for an endomorphism of a finite free `ZMod l`-module;
* **`chi_pow_prime`**: the character `σ ↦ Σ_{i ≤ N} (-1)^i Tr(ρ_i σ)` of a family of representations over `ZMod l`
  satisfies `χ(σ ^ l) = χ(σ)`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

section Fer

variable {l : ℕ} [Fact l.Prime]

theorem trace_pow_prime {M : Type*} [AddCommGroup M] [Module (ZMod l) M] [Module.Free (ZMod l) M]
    [Module.Finite (ZMod l) M] (f : M →ₗ[ZMod l] M) :
    LinearMap.trace (ZMod l) M (f ^ l) = LinearMap.trace (ZMod l) M f := by
  let b := Module.Free.chooseBasis (ZMod l) M
  rw [LinearMap.trace_eq_matrix_trace (ZMod l) b, LinearMap.trace_eq_matrix_trace (ZMod l) b,
    toMatrix_pow_end b, ZMod.trace_pow_card, ZMod.pow_card]

end Fer

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Bij =====
section

/-!
# S4-GOS-B, part Bij: the Frobenius of the perfect complex is bijective

* `frob1_surjective`: `frob1 ψ t h` is onto for bijective `t` (explicit right inverse via `frob1_comp`);
* `frobPC_surjective`: every `frobPC Λ π Γ I ψ t h hI i` is onto (bijective `t`, exact boundary conjugation);
* **`frobPC_bijective_true`**: for the true boundary data of any `ψ` and finite `Λ`, every `frobPC` is bijective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace RamanujanPetersson.GOS

open CurveCoh PerfectCx Lefschetz CupDuality

section Gen

end Gen

section PC

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] (ψ : G)

theorem regRep_surjective : Function.Surjective (regRep Λ π ψ) := fun y =>
  ⟨regRep Λ π ψ⁻¹ y, by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩

end PC

section True

open Places Residue CP4a
open scoped Polynomial

end True

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_B1a =====
section

/-!
# S4-GOS-C, part B1a: idempotents of `End(Y)[C]` and traces on projective modules (abelian `C`)

For a finite commutative group `C`, a free finite `Λ`-module `Y` with a `C`-representation `ρ` and a Higman element `E`
(`∑ c, ρ c ∘ E ∘ ρ c⁻¹ = id`):
* `tauC c x = Tr(x_c)` is a trace functional on `R = End(Y)[C]` (`tauC_mul_comm`, `tauC_conj`);
* `eRep ρ E = ∑ c, single c (E * ρ c⁻¹)` is idempotent (`eRep_idem`) and `Tr(ρ g) = |C| τ_{g⁻¹}(eRep)`
  (`trace_eq_card_tauC`);
* idempotents congruent modulo a central nilpotent are conjugate (`exists_unit_conj_of_idem`), and
  `single b 1 - 1` is nilpotent when `b` has `l`-power order and `l ^ N = 0` in `Λ` (`isNilpotent_z`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings MonoidAlgebra

section Ring

end Ring

section Alg

variable {Λ : Type*} [CommRing Λ] {Y : Type*} [AddCommGroup Y] [Module Λ Y] [Module.Free Λ Y]
  [Module.Finite Λ Y] {C : Type*} [Group C] [Fintype C]

theorem eRep_idem (hC : ∀ a b : C, a * b = b * a) {ρ : Representation Λ C Y} {E : Y →ₗ[Λ] Y}
    (hE : IsHigman ρ E) : IsIdempotentElem (eRep ρ E) := by
  unfold IsIdempotentElem
  ext1
  ext1 c
  rw [coeff_mul_fintype, eRep_coeff]
  have hh : ∀ h : C, (eRep ρ E).coeff h * (eRep ρ E).coeff (h⁻¹ * c) =
      E * (ρ h⁻¹ * (E * ρ h)) * ρ c⁻¹ := by
    intro h
    rw [eRep_coeff, eRep_coeff, mul_inv_rev, inv_inv, hC c⁻¹ h, map_mul ρ]
    simp only [mul_assoc]
  calc _ = ∑ h : C, E * (ρ h⁻¹ * (E * ρ h)) * ρ c⁻¹ := Fintype.sum_congr _ _ hh
    _ = E * (∑ h : C, ρ h⁻¹ * (E * ρ h)) * ρ c⁻¹ := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = E * ρ c⁻¹ := by rw [higman_inv hE, mul_one]

end Alg

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Scl =====
section

/-!
# S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)

Two Riemann-Roch data `d1 : Data Fq F ι1`, `d2 : Data k F ι2` for a tower `Fq ⊆ k ⊆ F`, with a bijection
`e : ι2 ≃ ι1` of the places, equal valuations and `deg₁ (e i) = n deg₂ i`, `n = [k : Fq]`:

* `LD_scl`, `ell_scl`: `L₁(D) = L₂(D ∘ e)` and `ℓ₁(D) = [k : Fq] ℓ₂(D ∘ e)`;
* `degD_scl`: `deg₁ D = n deg₂ (D ∘ e)`;
* `gamma_scl`, **`genus_scl`**: `γ₁ = n γ₂` and `g₁ = n g₂`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.GOS

open RR

section Scl

variable {Fq k F ι1 ι2 : Type*} [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Field F] [Algebra Fq k] [Algebra k F] [Algebra Fq F] [IsScalarTower Fq k F] (d1 : Data Fq F ι1) (d2 : Data k F ι2) (e : ι2 ≃ ι1)

variable (n : ℕ) (hdeg : ∀ i, d1.deg (e i) = n * d2.deg i)

include hdeg in
theorem degD_scl (D : ι1 →₀ ℤ) : d1.degD D = n * d2.degD (D.equivMapDomain e.symm) := by
  unfold Data.degD
  rw [Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [← Equiv.apply_symm_apply e j, hdeg, Equiv.symm_apply_apply]
  push_cast
  ring

end Scl

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_LisseDuality_Exact =====
section

/-!
# S4-CurveDuality O7b: exactness of `H¹_c` and `H¹` in the coefficients, and the dévissage chase

* `mapH1c_injective`: `H¹_c(f)` is injective for injective `f` (`S` nonempty: `H⁰` of the cone vanishes);
* `exists_pull_Z1c`, `exact_mapH1c`: for `0 → M → X → Q → 0` exact, `H¹_c(M) → H¹_c(X) → H¹_c(Q)` is exact;
* `mapH1_surjective`: `H¹(q)` is surjective for surjective `q` (cohomological dimension 1, `H2All`);
* `transp_surjective`: `Hom(X, L) → Hom(M, L)` is surjective for injective `f` and `L` injective (`Λ` self-injective);
* `injective_of_chase`, `bijective_of_chase`: the dévissage diagram chase (O7c).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open CurveCoh PerfectCx

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {X : Type} [AddCommGroup X] [Module k X] {Q : Type} [AddCommGroup Q] [Module k Q] {ρ : Representation k G M} {ρX : Representation k G X} {Γ : Subgroup G} {S : Type} {I : S → Subgroup G}

/-! ## `H¹_c` is left exact -/

/-- Cocycles with values in the image of an injective `f` come from `M`. -/
theorem exists_pull_Z1c {f : M →ₗ[k] X} (hf : IsEquivariant ρ ρX f) (hinj : Function.Injective f)
    (P : Z1c ρX Γ I) (h1 : ∀ g, (P : (Γ → X) × (S → X)).1 g ∈ Set.range f)
    (h2 : ∀ s, (P : (Γ → X) × (S → X)).2 s ∈ Set.range f) :
    ∃ P' : Z1c ρ Γ I, pushc Γ f (P' : (Γ → M) × (S → M)) = P := by
  obtain ⟨⟨hlc, hcoc⟩, hbd⟩ := (mem_Z1c ρX Γ I _).1 P.2
  set a : Γ → M := fun g => Function.invFun f ((P : (Γ → X) × (S → X)).1 g) with ha
  set b : S → M := fun s => Function.invFun f ((P : (Γ → X) × (S → X)).2 s) with hb
  have fa : ∀ g, f (a g) = (P : (Γ → X) × (S → X)).1 g := fun g => Function.invFun_eq (h1 g)
  have fb : ∀ s, f (b s) = (P : (Γ → X) × (S → X)).2 s := fun s => Function.invFun_eq (h2 s)
  have hmem : (a, b) ∈ Z1c ρ Γ I := by
    refine (mem_Z1c ρ Γ I _).2 ⟨(mem_Z1 ρ Γ _).2 ⟨hlc.comp (Function.invFun f), fun g h => hinj ?_⟩, fun s g hg => hinj ?_⟩
    · show f (a (g * h)) = f (a g + ρ g (a h))
      rw [map_add, hf, fa, fa, fa]
      exact hcoc g h
    · show f (a g) = f (ρ g (b s) - b s)
      rw [map_sub, hf, fa, fb]
      exact hbd s g hg
  refine ⟨⟨(a, b), hmem⟩, ?_⟩
  rw [pushc_apply]
  exact Prod.ext (funext fa) (funext fb)

/-! ## `H¹` is right exact (cohomological dimension `≤ 1`) -/

/-! ## Duals over a self-injective coefficient ring -/

/-! ## The dévissage chase (O7c) -/

section Chase

end Chase

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_LConst =====
section

/-!
# S4-EtOrth, part 7: `L_psi` of a constant on `A^1_K`

`K` algebraically closed, `F_q ⊆ K`, `Λ` killed by `l^m` (`l ≠ char K`).
* `lpsiConstIso a : L_psi(a + T·0) ≅ Λ` on `A^1_K` (pull-back of `L_psi(a)` on `Spec K`, trivial there);
* **`lpsiConst_hc`**: `H^q_c(A^1_K, L_psi(a + T·0)) = 0` for `q ≠ 2` (S4-EtPBC-C3 `A1.hc_unit_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- `L_psi(a + T·0) ≅ Λ` on `A^1_K`. -/
def lpsiConstIso (a : K) :
    Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a + X * C 0)) ≅ unitSh Λ (A1 K) :=
  lpsiCongr Fq Λ ψ (ιOf_A1 Fq K).symm (toSpecK_γA K a).symm ≪≫
    (pullLpsiIso Fq Λ ψ (A1.toSpecK K) (ιA Fq K) (γA K a)).symm ≪≫
    (pull (A1.toSpecK K) Λ).mapIso (isoUnitOfStalk Λ K _
      (stalkIso Fq Λ ψ _ (ιA Fq K) (γA K a) (geomPtAt (C1.specPt K))).toLinearEquiv) ≪≫
    (EtMV.pullUnit Λ (A1.toSpecK K)).symm

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPi1Geo_HTr =====
section

/-!
# S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups

For `φ : G' →* G`, subgroups `Γ' ≤ G'`, `Γ ≤ G`, a topological isomorphism `e : Γ' ≃ₜ* Γ` with `e g = φ g`, an index
bijection `σ : S' ≃ S` and inertia families with `g ∈ I' s' ↔ φ g ∈ I (σ s')` on `Γ'`: **`h0Tr`**, **`h1cTr`**,
**`h2cTr`** identify the cohomology of `ρ ∘ φ` on `(Γ', I')` with that of `ρ` on `(Γ, I)`, Λ-linearly; `h1cTr_mk`
gives it on cocycles and `h0Tr_mapH0`, `h1cTr_mapH1c` give the naturality in `ρ`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open CurveCoh

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)

variable {S S' : Type} (σ : S' ≃ S) (I : S → Subgroup G) (I' : S' → Subgroup G')
  (hI : ∀ (s' : S') (g : Γ'), (g : G') ∈ I' s' ↔ φ g ∈ I (σ s'))

include he hI in
theorem ambTr_mem_Z1c (p : (Γ' → M) × (S' → M)) :
    ambTr k M e σ p ∈ Z1c ρ Γ I ↔ p ∈ Z1c (ρ.comp φ) Γ' I' := by
  rw [mem_Z1c, mem_Z1c]
  refine and_congr (ambTr_mem_Z1 ρ φ e he p.1) ⟨fun h s' g hg => ?_, fun h s g hg => ?_⟩
  · have h1 := h (σ s') (e g) (by rw [he]; exact (hI s' g).1 hg)
    rwa [ambTr_fst, ambTr_snd, ContinuousMulEquiv.symm_apply_apply, Equiv.symm_apply_apply, he] at h1
  · have hg' : ((e.symm g : Γ') : G') ∈ I' (σ.symm s) := by
      rw [hI, ← he, ContinuousMulEquiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hg
    have h1 := h (σ.symm s) (e.symm g) hg'
    rw [MonoidHom.comp_apply, ← he, ContinuousMulEquiv.apply_symm_apply] at h1
    exact h1

end Tr

end RamanujanPetersson.EtPi1Geo

end


end


