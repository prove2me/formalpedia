-- Prove2me | Definitions.hex_b9.hex_3e.Def_RPLib_FX_Lisse2D_019
-- name    : RPLib_FX_Lisse2D_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:49:36.457213+00:00
-- url     : https://prove2.me/theorems/b93ed24f-6a70-5326-bdc1-40caaea5588a
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 019
-- statement:
--   File 019 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
--   * `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_Kummer_Ram`: S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations
--   * `S4.Def_RP_CoreA_Ord`: S4-CoreA part O1: the l-part of the order of an automorphism of an elementary abelian l-group
--   * `S4.Def_RP_CoreA_Fin`: S4-CoreA part F1: `A[l]` is finite
--   * `S4.Def_RP_CP4a_TrExact`: S4-CP4a, part d1: traces are additive along short exact sequences of free modules
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_IsogDegB_Unram`: S4-IsogDegB, algebra part (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_EtLeray_ExtV`: S4-EtLeray, part 17: vanishing below the row (`Ext` form)
--   * `S4.Def_RP_CdOne_KumVal`: S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`
--   * `S4.Def_RP_CdOne_KumGrp`: S4-PD (3)(iii)(K), part G: the decomposition group of a finite level
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
--   * `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
--   * `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
--   * `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
--   * `S4.Def_RP_TameInertia_Newton`: Tame inertia, part Newton: the Abhyankar trinomial has exactly one small root (S4-PD item (2), T6)
--   * `S4.Def_RP_Swan_Loc`: S4-Swan (K2), part 6: local totally ramified data give a ramification function
--   * `S4.Def_RP_Swan_RepQ`: S4-Swan (K2), part 4: Swan conductor as an upper-numbering integral; quotient compatibility
--   * `S4.Def_RP_Swan_GlobT`: S4-Swan (K2), part 11: towers of local data (independence of the level)
--   * `S4.Def_RP_TameInertia_Count`: Tame inertia, part Count: the inertia orbit of an `N`-th root of the small root is full (S4-PD item (2), T8 count)
--   * `S4.Def_RP_Cone_LocNorm`: S4-PD (4), E4L part 4: the normalised tame generator at a finite level
--   * `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
--   * `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
--   * `S4.Def_RP_CurveCoh_Lim`: S4-CurveCoh, part 6: functoriality in the coefficients and the `λ`-adic limit
--   * `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
--   * `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
--   * `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
--   * `S4.Def_RP_GOS_B_Cot`: S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)
--   * `S4.Def_RP_GOS_B_Cot3`: S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula
--   * `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
--   * `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
--   * `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
--   * `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_ConeComp`: S4-Lefschetz, L3a: composition law for the cone Frobenius
--   * `S4.Def_RP_Lefschetz_ZFin1`: S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part
--   * `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
--   * `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
--   * `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
--   * `S4.Def_RP_GOS_C_WILD`: S4-GOS-C, part WILD: wild ramification groups are `p`-groups
--   * `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
--   * `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
--   * `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_CupDuality_VFrobA`: S4-CurveDuality, O9b (Route G at `V`) part 5: the Frobenius scalar is a unit, generic form
--   * `S4.Def_RP_GOS_C_LIFTa`: S4-GOS-C, part LIFTa: permutation modules and reduction maps for lifting projective modules
--   * `S4.Def_RP_GOS_C_BETA`: S4-GOS-C, part BETA: the Brauer trace function `β`
--   * `S4.Def_RP_GOS_C_GOSI`: S4-GOS-C, part GOSI: the integer Grothendieck-Ogg-Shafarevich identity on the concrete cover
--   * `S4.Def_RP_EtOrth_Dev`: S4-EtOrth, part 15 (COUNT, C7): dévissage of `H¹_c = 0` along `l`-power torsion
--   * `S4.Def_RP_EtOrth_Surj`: S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula
--   * `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
--   * `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
--   * `S4.Def_RP_Lisse2D_Fam`: S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_9b.hex_ee.Def_RPLib_FX_Lisse2D_014
import Definitions.hex_db.hex_ba.Def_RPLib_FX_Lisse2D_015

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 019

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
* `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_Kummer_Ram`: S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations
* `S4.Def_RP_CoreA_Ord`: S4-CoreA part O1: the l-part of the order of an automorphism of an elementary abelian l-group
* `S4.Def_RP_CoreA_Fin`: S4-CoreA part F1: `A[l]` is finite
* `S4.Def_RP_CP4a_TrExact`: S4-CP4a, part d1: traces are additive along short exact sequences of free modules
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_IsogDegB_Unram`: S4-IsogDegB, algebra part (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_EtLeray_ExtV`: S4-EtLeray, part 17: vanishing below the row (`Ext` form)
* `S4.Def_RP_CdOne_KumVal`: S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`
* `S4.Def_RP_CdOne_KumGrp`: S4-PD (3)(iii)(K), part G: the decomposition group of a finite level
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_CxAlg`: S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module
* `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
* `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
* `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
* `S4.Def_RP_TameInertia_Newton`: Tame inertia, part Newton: the Abhyankar trinomial has exactly one small root (S4-PD item (2), T6)
* `S4.Def_RP_Swan_Loc`: S4-Swan (K2), part 6: local totally ramified data give a ramification function
* `S4.Def_RP_Swan_RepQ`: S4-Swan (K2), part 4: Swan conductor as an upper-numbering integral; quotient compatibility
* `S4.Def_RP_Swan_GlobT`: S4-Swan (K2), part 11: towers of local data (independence of the level)
* `S4.Def_RP_TameInertia_Count`: Tame inertia, part Count: the inertia orbit of an `N`-th root of the small root is full (S4-PD item (2), T8 count)
* `S4.Def_RP_Cone_LocNorm`: S4-PD (4), E4L part 4: the normalised tame generator at a finite level
* `S4.Def_RP_Cone_LevProd`: S4-PD (4), E4B part 1: the product formula at a finite level
* `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
* `S4.Def_RP_CurveCoh_Lim`: S4-CurveCoh, part 6: functoriality in the coefficients and the `λ`-adic limit
* `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
* `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
* `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
* `S4.Def_RP_GOS_B_Cot`: S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)
* `S4.Def_RP_GOS_B_Cot3`: S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula
* `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
* `S4.Def_RP_Swan_AS`: S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump
* `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
* `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_ConeComp`: S4-Lefschetz, L3a: composition law for the cone Frobenius
* `S4.Def_RP_Lefschetz_ZFin1`: S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part
* `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
* `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
* `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
* `S4.Def_RP_GOS_C_WILD`: S4-GOS-C, part WILD: wild ramification groups are `p`-groups
* `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
* `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
* `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_CupDuality_VFrobA`: S4-CurveDuality, O9b (Route G at `V`) part 5: the Frobenius scalar is a unit, generic form
* `S4.Def_RP_GOS_C_LIFTa`: S4-GOS-C, part LIFTa: permutation modules and reduction maps for lifting projective modules
* `S4.Def_RP_GOS_C_BETA`: S4-GOS-C, part BETA: the Brauer trace function `β`
* `S4.Def_RP_GOS_C_GOSI`: S4-GOS-C, part GOSI: the integer Grothendieck-Ogg-Shafarevich identity on the concrete cover
* `S4.Def_RP_EtOrth_Dev`: S4-EtOrth, part 15 (COUNT, C7): dévissage of `H¹_c = 0` along `l`-power torsion
* `S4.Def_RP_EtOrth_Surj`: S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula
* `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
* `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
* `S4.Def_RP_Lisse2D_Fam`: S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise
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

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S]

variable (S) in
/-- The cardinality of the quotient, as a monoid-with-zero hom on ideals. -/
def cardHom : Ideal S →*₀ ℕ where
  toFun := Submodule.cardQuot
  map_mul' I J := cardQuot_mul' I J
  map_one' := by rw [Ideal.one_eq_top, Submodule.cardQuot_top]
  map_zero' := by rw [Ideal.zero_eq_bot, Submodule.cardQuot_bot]

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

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

theorem mem_B1c (p : (Γ → M) × (S → M)) : p ∈ B1c ρ Γ I ↔
    p ∈ Z1c ρ Γ I ∧ ∃ m : M, (∀ g : Γ, p.1 g = ρ g m - m) ∧ ∀ s, p.2 s = m := Iff.rfl

/-- `H¹_c(Ū, M)`: `H¹` of the mapping cone (relative cohomology of `(Γ, {I_s})`). -/
abbrev H1c : Type := ↥(Z1c ρ Γ I) ⧸ (B1c ρ Γ I).comap (Z1c ρ Γ I).subtype

/-- The class of a relative cocycle. -/
noncomputable def H1c.mk : Z1c ρ Γ I →ₗ[k] H1c ρ Γ I := Submodule.mkQ _

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-- `⊕_s M^{I_s} → H¹_c`, `b ↦ [(0, b)]`. -/
noncomputable def bdryToH1c : bdryInv ρ Γ I →ₗ[k] H1c ρ Γ I :=
  H1c.mk ρ Γ I ∘ₗ LinearMap.codRestrict (Z1c ρ Γ I)
    (LinearMap.inr k (Γ → M) (S → M) ∘ₗ (bdryInv ρ Γ I).subtype) (fun b => zero_bdry_mem ρ Γ I b)

/-- `H¹_c → H¹`. -/
noncomputable def h1cToH1 : H1c ρ Γ I →ₗ[k] H1 ρ Γ :=
  Submodule.mapQ _ _ (z1cToZ1 ρ Γ I) (by
    rintro p ⟨_, m, hm, _⟩
    exact ⟨p.2.1, m, hm⟩)

theorem h1cToH1_mk (p : Z1c ρ Γ I) : h1cToH1 ρ Γ I (H1c.mk ρ Γ I p) = H1.mk ρ Γ (z1cToZ1 ρ Γ I p) := rfl

theorem bdryToH1c_apply (b : bdryInv ρ Γ I) :
    bdryToH1c ρ Γ I b = H1c.mk ρ Γ I ⟨(0, b), zero_bdry_mem ρ Γ I b⟩ := rfl

/-- Exactness at `⊕_s M^{I_s}`. -/
theorem exact_h0ToBdry_bdryToH1c : Function.Exact (h0ToBdry ρ Γ I) (bdryToH1c ρ Γ I) := by
  intro b
  rw [bdryToH1c_apply, H1c.mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  constructor
  · rintro ⟨_, m, hm, hm'⟩
    have hm0 : m ∈ H0 ρ Γ := fun g => by
      have h0 : (0 : M) = ρ g m - m := hm g
      exact (sub_eq_zero.mp h0.symm)
    exact ⟨⟨m, hm0⟩, Subtype.ext (funext fun s => (hm' s).symm)⟩
  · rintro ⟨m, rfl⟩
    refine ⟨zero_bdry_mem ρ Γ I _, m, fun g => ?_, fun s => rfl⟩
    simp [(mem_H0 ρ Γ _).1 m.2 g]

/-- Exactness at `H¹_c`. -/
theorem exact_bdryToH1c_h1cToH1 : Function.Exact (bdryToH1c ρ Γ I) (h1cToH1 ρ Γ I) := by
  intro x
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    change h1cToH1 ρ Γ I (H1c.mk ρ Γ I p) = 0 at hx
    rw [h1cToH1_mk, H1.mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
    obtain ⟨_, m, hm⟩ := hx
    have hm' : ∀ g : Γ, (p : (Γ → M) × (S → M)).1 g = ρ g m - m := hm
    have hmem : (fun s => (p : (Γ → M) × (S → M)).2 s - m) ∈ bdryInv ρ Γ I := by
      intro s g hg
      have h1 := p.2.2 s g hg
      rw [hm' g] at h1
      show ρ g ((p : (Γ → M) × (S → M)).2 s - m) = (p : (Γ → M) × (S → M)).2 s - m
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
      exact h1.symm
    refine ⟨⟨_, hmem⟩, ?_⟩
    rw [bdryToH1c_apply]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    refine ⟨(Z1c ρ Γ I).sub_mem (zero_bdry_mem ρ Γ I _) p.2, -m, fun g => ?_, fun s => ?_⟩
    · show (0 : Γ → M) g - (p : (Γ → M) × (S → M)).1 g = ρ g (-m) - -m
      rw [hm' g, map_neg]
      simp only [Pi.zero_apply]
      abel
    · show ((p : (Γ → M) × (S → M)).2 s - m) - (p : (Γ → M) × (S → M)).2 s = -m
      abel
  · rintro ⟨b, rfl⟩
    rw [bdryToH1c_apply, h1cToH1_mk, H1.mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap]
    exact ⟨(Z1 ρ Γ).zero_mem, 0, fun g => by simp [z1cToZ1]⟩

/-! ## Frobenius operators -/

section Frob

variable [IsTopologicalGroup G] [hΓ : Γ.Normal]

/-- Frobenius on `H²_c`: `χ • ρ(ψ)` on coinvariants. For the geometric Frobenius `ψ = φ⁻¹` and `χ = q` this is `F`
on `M_Γ(-1)` (geometric Frobenius acts on `ℤ/lⁿ(-1)` by multiplication by `q`). -/
noncomputable def frobH2c (ψ : G) (χ : k) : H2c ρ Γ →ₗ[k] H2c ρ Γ :=
  Representation.Coinvariants.lift _ (χ • (Representation.Coinvariants.mk _ ∘ₗ ρ ψ)) (fun g =>
    LinearMap.ext fun x => by
      have h := Representation.Coinvariants.mk_self_apply (ρ.comp Γ.subtype) (conjΓ Γ ψ⁻¹ g) (ρ ψ x)
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at h
      rw [rho_conj'] at h
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, MonoidHom.coe_comp, Function.comp_apply,
        Subgroup.coe_subtype, h])

theorem frobH2c_mk (ψ : G) (χ : k) (x : M) :
    frobH2c ρ Γ ψ χ (Representation.Coinvariants.mk _ x) = χ • Representation.Coinvariants.mk _ (ρ ψ x) := rfl

/-! ### Frobenius commutes with the exact sequence -/

end Frob

/-! ## Sanity: constant coefficients -/

section Constant

end Constant

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Const =====
section

/-!
# S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients

* `(⊕_s M^{I_s}) / H⁰ ↪ H¹_c` (exactness), and it is an isomorphism when `H¹_par = 0`;
* constant coefficients (`Γ` acts trivially, e.g. the constant sheaf `Λ = ℤ/lⁿ` or `O/λⁿ` on `U_j`):
  `H⁰ = M`, `H²_c = M` (before the Tate twist), `M^{S ∖ {s₀}} ↪ H¹_c`, and `H¹_c ≅ M^{S ∖ {s₀}}` when `H¹_par = 0`
  (for `U ⊆ ℙ¹`, `H¹_par = H¹(ℙ¹) = 0` is supplied by S4-Kummer); for `M = Λ` this is free of rank `#S - 1`.
Everything is over an arbitrary commutative ring `k` (review END-2, decision R19).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G)
  {S : Type} (I : S → Subgroup G)

theorem ker_bdryToH1c : LinearMap.ker (bdryToH1c ρ Γ I) = LinearMap.range (h0ToBdry ρ Γ I) :=
  LinearMap.exact_iff.mp (exact_h0ToBdry_bdryToH1c ρ Γ I)

/-- `(⊕_s M^{I_s}) / H⁰ → H¹_c`. -/
noncomputable def bdryQuotToH1c : (bdryInv ρ Γ I ⧸ LinearMap.range (h0ToBdry ρ Γ I)) →ₗ[k] H1c ρ Γ I :=
  (LinearMap.range (h0ToBdry ρ Γ I)).liftQ (bdryToH1c ρ Γ I) (ker_bdryToH1c ρ Γ I).ge

/-! ## Constant coefficients -/

section Constant

end Constant

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S3.SB_GalB =====
section

/-!
# S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`

* `finrank_dvd_of_fixed` (B0): a finite field embedded in `L` with image fixed by `x ↦ x ^ (q ^ m)` has
  degree dividing `m`;
* `exists_algHom_comp_eq`, `exists_lift` (B2): `Fq`-points of `R` lift to `S` (integral, free of finite rank)
  when `m * (rank)! ∣ [L : Fq]`;
* `card_fixed_poly_ge` (B1): at least `q ^ m` points `Fq[X] → L` are fixed by `Frob^m`;
* group and constant-field facts used in the assembly.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.ZetaSB

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- (B2) Points of `R` fixed by `Frob^m` lift to `S` when `m * (rank_R S)! ∣ [L : Fq]`. -/
theorem exists_lift {R S L : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S] [Algebra Fq R] [Algebra Fq S]
    [IsScalarTower Fq R S] [Algebra.IsIntegral R S] [Module.Free R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) [Field L] [Algebra Fq L] [Finite L] (m : ℕ)
    (z : R →ₐ[Fq] L) (hz : ∀ r, z r ^ (Fintype.card Fq ^ m) = z r)
    (hL : m * (finrank R S).factorial ∣ finrank Fq L) :
    ∃ y : S →ₐ[Fq] L, y.comp (IsScalarTower.toAlgHom Fq R S) = z := by
  classical
  set p := RingHom.ker z with hp
  haveI : p.IsPrime := RingHom.ker_isPrime z
  let zb : R ⧸ p →ₐ[Fq] L := Ideal.kerLiftAlg z
  have zb_inj : Function.Injective zb := Ideal.kerLiftAlg_injective z
  haveI : Finite (R ⧸ p) := Finite.of_injective zb zb_inj
  haveI hpmax : p.IsMaximal := Ideal.Quotient.maximal_of_isField p (Finite.isField_of_domain _)
  have hle : RingHom.ker (algebraMap R S) ≤ p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le
  obtain ⟨P, hPmax, hPp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral p hle
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ P) := Ideal.Quotient.field P
  have hle' : p ≤ P.comap (IsScalarTower.toAlgHom Fq R S) := hPp.ge
  let ι : R ⧸ p →ₐ[Fq] S ⧸ P := Ideal.quotientMapₐ P (IsScalarTower.toAlgHom Fq R S) hle'
  have hdeg1 : finrank Fq (R ⧸ p) ∣ m := by
    refine finrank_dvd_of_fixed zb m fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hz a
  letI : Algebra (R ⧸ p) (S ⧸ P) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower Fq (R ⧸ p) (S ⧸ P) := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  have hspan := span_basis_quot_eq_top (Ideal.Quotient.mk p) (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    ι.toRingHom (fun r => rfl)
  haveI : Module.Finite (R ⧸ p) (S ⧸ P) := by
    refine ⟨⟨Finset.univ.image fun i => Ideal.Quotient.mk P (Module.Free.chooseBasis R S i), ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hspan
  haveI : Module.Finite Fq (R ⧸ p) := Module.Finite.of_finite
  haveI : Module.Finite Fq (S ⧸ P) := Module.Finite.trans (R ⧸ p) (S ⧸ P)
  have hrel : finrank (R ⧸ p) (S ⧸ P) ≤ finrank R S := by
    rw [Module.finrank_eq_card_chooseBasisIndex R S]
    exact finrank_le_of_span_eq_top hspan
  have hdvd2 : finrank (R ⧸ p) (S ⧸ P) ∣ (finrank R S).factorial :=
    Nat.dvd_factorial Module.finrank_pos hrel
  have htow : finrank Fq (S ⧸ P) = finrank Fq (R ⧸ p) * finrank (R ⧸ p) (S ⧸ P) :=
    (Module.finrank_mul_finrank Fq (R ⧸ p) (S ⧸ P)).symm
  have hdvd : finrank Fq (S ⧸ P) ∣ finrank Fq L := by
    rw [htow]; exact (Nat.mul_dvd_mul hdeg1 hdvd2).trans hL
  obtain ⟨ψ, hψ⟩ := exists_algHom_comp_eq ι zb hdvd
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ Fq P), AlgHom.ext fun r => ?_⟩
  have := congrArg (fun f : R ⧸ p →ₐ[Fq] L => f (Ideal.Quotient.mk p r)) hψ
  exact this

end Generic

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_Upper =====
section

/-!
# S3-ZetaSB, D1: the Galois-twist upper bound

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`) and `F` with full constant field `Fq`:
* `exists_lift_tower` (U1): Frobenius-fixed points of `R` lift to `S` for a tower `R0 → R → S` with `S` free of
  finite rank over `R0`;
* `piInfR_mem`, `Cinf` (U2): every place over `x = ∞` contains `1/x`, so these places are finite in number;
  `Cinf` is the sum of their degrees;
* `numPoints_le_fixed_add` (U3): `N_m(F) ≤ #{w : Rfin F → L, Frob^m-fixed} + Cinf`;
* `card_Hs_eq` (U4): `|Gal(E/F)| = ℓ0 · |Gal(E/F) ⊓ ker constRes|`;
* `sum_twisted_H_eq` (U5): `Σ_{h ∈ Gal(E/F)} N(h) = |Gal(E/F)| · #{w fixed}`;
* `upper_bound_core` (U6): `N_m(F) ≤ q ^ m + (2 g_E + 1) q ^ (m/2) + Cinf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- (U1) `exists_lift` over a tower `R0 → R → S` with `S` free of finite rank over `R0`. -/
theorem exists_lift_tower {R0 R S L : Type*} [CommRing R0] [Nontrivial R0] [CommRing R] [Nontrivial R] [CommRing S]
    [Algebra R0 R] [Algebra R0 S] [Algebra R S] [IsScalarTower R0 R S]
    [Algebra Fq R] [Algebra Fq S] [IsScalarTower Fq R S] [Algebra.IsIntegral R S]
    [Module.Free R0 S] [Module.Finite R0 S]
    (hinj : Function.Injective (algebraMap R S)) [Field L] [Algebra Fq L] [Finite L] (m : ℕ)
    (z : R →ₐ[Fq] L) (hz : ∀ r, z r ^ (Fintype.card Fq ^ m) = z r)
    (hL : m * (finrank R0 S).factorial ∣ finrank Fq L) :
    ∃ y : S →ₐ[Fq] L, y.comp (IsScalarTower.toAlgHom Fq R S) = z := by
  classical
  set p := RingHom.ker z with hp
  haveI : p.IsPrime := RingHom.ker_isPrime z
  let zb : R ⧸ p →ₐ[Fq] L := Ideal.kerLiftAlg z
  have zb_inj : Function.Injective zb := Ideal.kerLiftAlg_injective z
  haveI : Finite (R ⧸ p) := Finite.of_injective zb zb_inj
  haveI hpmax : p.IsMaximal := Ideal.Quotient.maximal_of_isField p (Finite.isField_of_domain _)
  have hle : RingHom.ker (algebraMap R S) ≤ p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le
  obtain ⟨P, hPmax, hPp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral p hle
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ P) := Ideal.Quotient.field P
  have hle' : p ≤ P.comap (IsScalarTower.toAlgHom Fq R S) := hPp.ge
  let ι : R ⧸ p →ₐ[Fq] S ⧸ P := Ideal.quotientMapₐ P (IsScalarTower.toAlgHom Fq R S) hle'
  have hdeg1 : finrank Fq (R ⧸ p) ∣ m := by
    refine finrank_dvd_of_fixed zb m fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hz a
  letI : Algebra (R ⧸ p) (S ⧸ P) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower Fq (R ⧸ p) (S ⧸ P) := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  have hspan := span_basis_quot_eq_top (R := R0) ((Ideal.Quotient.mk p).comp (algebraMap R0 R))
    (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective ι.toRingHom
    (fun r => by rw [IsScalarTower.algebraMap_apply R0 R S]; rfl)
  haveI : Module.Finite (R ⧸ p) (S ⧸ P) := by
    refine ⟨⟨Finset.univ.image fun i => Ideal.Quotient.mk P (Module.Free.chooseBasis R0 S i), ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hspan
  haveI : Module.Finite Fq (R ⧸ p) := Module.Finite.of_finite
  haveI : Module.Finite Fq (S ⧸ P) := Module.Finite.trans (R ⧸ p) (S ⧸ P)
  have hrel : finrank (R ⧸ p) (S ⧸ P) ≤ finrank R0 S := by
    rw [Module.finrank_eq_card_chooseBasisIndex R0 S]
    exact finrank_le_of_span_eq_top hspan
  have hdvd2 : finrank (R ⧸ p) (S ⧸ P) ∣ (finrank R0 S).factorial :=
    Nat.dvd_factorial Module.finrank_pos hrel
  have htow : finrank Fq (S ⧸ P) = finrank Fq (R ⧸ p) * finrank (R ⧸ p) (S ⧸ P) :=
    (Module.finrank_mul_finrank Fq (R ⧸ p) (S ⧸ P)).symm
  have hdvd : finrank Fq (S ⧸ P) ∣ finrank Fq L := by
    rw [htow]; exact (Nat.mul_dvd_mul hdeg1 hdvd2).trans hL
  obtain ⟨ψ, hψ⟩ := exists_algHom_comp_eq ι zb hdvd
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ Fq P), AlgHom.ext fun r => ?_⟩
  have := congrArg (fun f : R ⧸ p →ₐ[Fq] L => f (Ideal.Quotient.mk p r)) hψ
  exact this

end Generic

section FF

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_EtCompact_GalTr =====
section

/-!
# S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points

* `resFib_stalkAut`: the germ isomorphism `resFib g t : (res g F)_t ≅ F_(t ≫ g)` intertwines the action of an
  automorphism `τ` of `Spec Ω` over `U` on both sides;
* `autHom_ptIso`: across an isomorphism `e` of geometric points, `τ` on the target corresponds to
  `e.hom.left ≫ τ ≫ e.inv.left` on the source (`ptIso e`), and `stalkAut_ptIso` on stalks;
* for an open immersion `g` and `y : U`: `sepO g y : Ω_(g y) ≃ Ω_y` (behind `StkTr.mapPtIso`), the Galois transport
  `galTr g y : Gal (g y) → Gal y` (`galTrHom`, `galTr_left`), `resTrIso g y Λ F : (g^* F)_y ≅ F_(g y)` and
  **`stalkAut_resTr`**: `resTrIso` carries `galRep (g^* F) y (galTr σ)` to `galRep F (g y) σ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Res

end Res

section Pt

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem eO_hom_left : (eO g y).hom.left = Spec.map (CommRingCat.ofHom ((sepO g y : SeparableClosure
    (X.residueField (g y)) →+* SeparableClosure (U.residueField y)))) := rfl

theorem eO_inv_left : (eO g y).inv.left = Spec.map (CommRingCat.ofHom (((sepO g y).symm : SeparableClosure
    (U.residueField y) →+* SeparableClosure (X.residueField (g y))))) := rfl

theorem sepO_algebraMap (r : X.residueField (g y)) :
    sepO g y (algebraMap _ (SeparableClosure (X.residueField (g y))) r) =
      algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) ((g.residueFieldMap y).hom r) :=
  letI : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  haveI : IsSepClosure (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    ⟨inferInstance, StkTr.sep_map g y⟩
  (IsSepClosure.equiv (X.residueField (g y)) (SeparableClosure (X.residueField (g y)))
    (SeparableClosure (U.residueField y))).commutes r

/-- `σ ∈ Gal(Ω_(g y)/κ(g y))` transported to `Ω_y` along `sepO`. -/
def galTrR (σ : Gal (g y)) : SeparableClosure (U.residueField y) ≃+* SeparableClosure (U.residueField y) :=
  (sepO g y).symm.trans (σ.toRingEquiv.trans (sepO g y))

theorem galTrR_apply (σ : Gal (g y)) (x : SeparableClosure (U.residueField y)) :
    galTrR g y σ x = sepO g y (σ ((sepO g y).symm x)) := rfl

end Open

end RamanujanPetersson.EtCompact.GalTr

end

end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

variable {κ : Type u} [Field κ] [Algebra A κ]

/-- HEADLINE (C2a): if `A` maps onto an algebraically closed field with kernel inside `𝔓`, then `A → B ⧸ 𝔓`
is onto. -/
theorem algebraMap_quot_surjective [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) ≤ 𝔓.comap (algebraMap A (integralClosure A Ω))) :
    Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)) := by
  haveI := RingHom.ker_isMaximal_of_surjective (algebraMap A κ) hκ
  letI : Field (A ⧸ RingHom.ker (algebraMap A κ)) := Ideal.Quotient.field _
  haveI : IsAlgClosed (A ⧸ RingHom.ker (algebraMap A κ)) :=
    IsAlgClosed.of_ringEquiv κ _ (RingHom.quotientKerEquivOfSurjective hκ).symm
  letI : Algebra (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    Ideal.Quotient.algebraQuotientOfLEComap hker
  haveI : IsScalarTower A (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral (A ⧸ RingHom.ker (algebraMap A κ)) (integralClosure A Ω ⧸ 𝔓) :=
    ⟨fun x => (quot_isIntegral 𝔓 x).tower_top⟩
  have h := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ RingHom.ker (algebraMap A κ)) (K := integralClosure A Ω ⧸ 𝔓)).2
  intro x
  obtain ⟨y, rfl⟩ := h x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨a, rfl⟩

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

variable {Λ : Type*} [CommRing Λ] {Γ Γ' V W : Type*} [Group Γ] [Group Γ'] [AddCommGroup V] [Module Λ V]
  [AddCommGroup W] [Module Λ W]

/-- **Invariants transported along an equivariant isomorphism.** -/
def invEquiv (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ' W) (θ : Γ ≃* Γ') (e : V ≃ₗ[Λ] W)
    (he : ∀ σ v, e (ρ σ v) = ρ' (θ σ) (e v)) (H : Subgroup Γ) :
    invH ρ H ≃ₗ[Λ] invH ρ' (H.map (θ : Γ →* Γ')) :=
  e.ofSubmodules _ _ (map_invH ρ ρ' θ e he H)

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i] (η : U')

/-- The field isomorphism `Ω_{j' η} ≃ Ω_{i η}` behind `chainGal`. -/
def chainSep : SeparableClosure (X.residueField (j' η)) ≃+* SeparableClosure (Y.residueField (i η)) :=
  (sepO j' η).trans (sepO i η).symm

end Chain

section Tr

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

end P1

end RamanujanPetersson.EtCompact.GenFld

end

end

-- ===== S4.Def_RP_Kummer_Ram =====
section

/-!
# S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations

* `ramificationIdx_eq_one`: every nonzero prime of `B_L` (`L ∈ unramSet A K`, `A` Dedekind with fraction field `K`, perfect
  residue fields at the maximal ideals) has ramification index `1` over `A` (trivial inertia, `Ideal.card_inertia_eq_ramificationIdxIn`).
* `dvd_log_valuation`: `M ≤ L` both in `unramSet`, `α ∈ L`, `α ^ N = a ∈ M`: `N ∣ log v(a)` at every prime `v` of
  `B_M` (tower `Ideal.ramificationIdx_tower` + `valuation_liesOver`).
* `dvd_log_valuation_of_mem_maxUnram`: the same for `α ∈ maxUnram A K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson
namespace Kummer

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

/-- Unramified finite Galois subextensions have ramification index `1` at every prime. -/
theorem ramificationIdx_eq_one {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K)
    (hperf : ∀ (p : Ideal A) [p.IsMaximal], PerfectField p.ResidueField)
    (Q : Ideal (integralClosure A L)) [hQ : Q.IsPrime] (hQ0 : Q ≠ ⊥) : Q.ramificationIdx A = 1 := by
  obtain ⟨fL, gL, uL⟩ := hL
  have : IsFractionRing (integralClosure A L) L := integralClosure.isFractionRing_of_finite_extension (A := A) K L
  have : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A K L (integralClosure A L)
  have : IsGaloisGroup (L ≃ₐ[K] L) A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) A (integralClosure A L) K L
  have : Module.IsTorsionFree A (integralClosure A L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_integralClosure_injective A L)
  have : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain (A := A) (K := K) (L := L)
  have : Q.IsMaximal := hQ.isMaximal hQ0
  have : (Q.under A).IsMaximal := Ideal.IsMaximal.under A Q
  have : PerfectField (Q.under A).ResidueField := hperf (Q.under A)
  have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) (Q.under A) Q
  rw [uL Q hQ, Subgroup.card_bot, Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under A) Q (L ≃ₐ[K] L)] at h1
  exact h1.symm

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CoreA_Ord =====
section

/-!
# S4-CoreA part O1: the l-part of the order of an automorphism of an elementary abelian l-group

`V` finite with `l • V = 0`, `T` bijective additive, `#V = l ^ D`. Then some `N ≥ 1` has `T^[N] = id` and
`v_l(N) ≤ ⌈log_l D⌉` (`Nat.clog l D`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

open Polynomial

/-- **O1.** `V` finite with `l • V = 0`, `T` bijective additive, `#V = l ^ D`: some `N ≥ 1` has `T^[N] = id` and
`v_l(N) ≤ ⌈log_l D⌉`. -/
theorem exists_iterate_eq_id_padicValNat_le {l : ℕ} [hl : Fact l.Prime] {V : Type*} [AddCommGroup V] [Finite V]
    (hV : ∀ x : V, l • x = 0) (T : V →+ V) (hT : Function.Bijective T) {D : ℕ} (hD : Nat.card V = l ^ D) :
    ∃ N : ℕ, 0 < N ∧ (∀ x, T^[N] x = x) ∧ padicValNat l N ≤ Nat.clog l D := by
  rcases subsingleton_or_nontrivial V with hs | hnt
  · exact ⟨1, Nat.one_pos, fun x => Subsingleton.elim _ _, by simp⟩
  let _ : Module (ZMod l) V := AddCommGroup.zmodModule hV
  obtain ⟨N, hN, hpow, hval⟩ := exists_pow_eq_one_padicValNat_le (T.toZModLinearMap l) hT hD
  refine ⟨N, hN, fun x => ?_, hval⟩
  have h := LinearMap.congr_fun hpow x
  rw [Module.End.pow_apply, Module.End.one_apply] at h
  exact h

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Fin =====
section

/-!
# S4-CoreA part F1: `A[l]` is finite

`pi : A →+ A` with every point periodic, `#Fix(pi^m) = l ^ nu m` for `m ≥ 1`, and
`nu m ≤ C + e * v_l(m)`. Then `A[l]` is finite (with an explicit bound).
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

variable {A : Type*} [AddCommGroup A]

/-- Finite sets of `l`-torsion points have bounded size. -/
theorem card_le_of_torsion {l : ℕ} [hl : Fact l.Prime] (pi : A →+ A) (nu : ℕ → ℕ) (C e : ℕ)
    (hper : ∀ x : A, ∃ m, 0 < m ∧ pi^[m] x = x)
    (hfix : ∀ m, 0 < m → Nat.card {x : A // pi^[m] x = x} = l ^ nu m)
    (hnu : ∀ m, 0 < m → nu m ≤ C + e * padicValNat l m) (S : Finset A) (hS : ∀ x ∈ S, l • x = 0) :
    S.card ≤ l ^ (C + e * (8 * (C + e) + 2)) := by
  classical
  choose m hm0 hm using hper
  set N0 := ∏ x ∈ S, m x with hN0
  have hN0pos : 0 < N0 := Finset.prod_pos fun x _ => hm0 x
  have hSfix : ∀ x ∈ S, pi^[N0] x = x := fun x hx =>
    Function.IsPeriodicPt.trans_dvd (f := pi) (hm x) (Finset.dvd_prod_of_mem m hx)
  let V : AddSubgroup A :=
    { carrier := {v | l • v = 0 ∧ pi^[N0] v = v}
      add_mem' := fun {a b} ha hb =>
        ⟨by rw [smul_add, ha.1, hb.1, add_zero], by rw [iterate_map_add, ha.2, hb.2]⟩
      zero_mem' := ⟨smul_zero _, iterate_map_zero pi N0⟩
      neg_mem' := fun {a} ha => by
        refine ⟨by rw [smul_neg, ha.1, neg_zero], ?_⟩
        have h0 : pi^[N0] (-a) + pi^[N0] a = 0 := by
          rw [← iterate_map_add, neg_add_cancel, iterate_map_zero]
        rw [ha.2] at h0
        exact eq_neg_of_add_eq_zero_left h0 }
  have hmemV : ∀ v, v ∈ V ↔ l • v = 0 ∧ pi^[N0] v = v := fun v => Iff.rfl
  have hVpi : ∀ v ∈ V, pi v ∈ V := fun v hv => by
    rw [hmemV] at hv ⊢
    refine ⟨by rw [← map_nsmul, hv.1, map_zero], ?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hv.2]
  let T : V →+ V := (pi.comp V.subtype).codRestrict V (fun v => hVpi v.1 v.2)
  have hTcoe : ∀ (n : ℕ) (v : V), ((T^[n] v : V) : A) = pi^[n] (v : A) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  have hTN0 : ∀ v : V, T^[N0] v = v := fun v => Subtype.ext (by rw [hTcoe]; exact v.2.2)
  have hTbij : Function.Bijective T := by
    obtain ⟨n, hn⟩ : ∃ n, N0 = n + 1 := ⟨N0 - 1, by omega⟩
    refine ⟨fun a b hab => ?_, fun v => ⟨T^[n] v, ?_⟩⟩
    · have := congrArg (T^[n]) hab
      rwa [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hn, hTN0,
        hTN0] at this
    · rw [← Function.iterate_succ_apply' T n v, Nat.succ_eq_add_one, ← hn, hTN0]
  have hfixN0 : Nat.card {x : A // pi^[N0] x = x} ≠ 0 := by
    rw [hfix N0 hN0pos]; exact pow_ne_zero _ hl.out.ne_zero
  have : Finite {x : A // pi^[N0] x = x} := Nat.finite_of_card_ne_zero hfixN0
  have : Finite V := Finite.of_injective (fun v : V => (⟨v.1, v.2.2⟩ : {x : A // pi^[N0] x = x}))
    (fun a b h => Subtype.ext (Subtype.mk.inj h))
  have hVl : ∀ v : V, l • v = 0 := fun v => Subtype.ext (by simpa using v.2.1)
  let _ : Module (ZMod l) V := AddCommGroup.zmodModule hVl
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  set D := Module.finrank (ZMod l) V with hDdef
  have hcardV : Nat.card V = l ^ D := by
    let _ : Fintype V := Fintype.ofFinite V
    have hc : Fintype.card V = Fintype.card (ZMod l) ^ Module.finrank (ZMod l) V := Module.card_eq_pow_finrank
    rw [← Nat.card_eq_fintype_card, ZMod.card] at hc
    exact hc
  obtain ⟨N, hN, hTN, hval⟩ := exists_iterate_eq_id_padicValNat_le hVl T hTbij hcardV
  have hfixN : Nat.card {x : A // pi^[N] x = x} ≠ 0 := by
    rw [hfix N hN]; exact pow_ne_zero _ hl.out.ne_zero
  have : Finite {x : A // pi^[N] x = x} := Nat.finite_of_card_ne_zero hfixN
  have hVle : Nat.card V ≤ Nat.card {x : A // pi^[N] x = x} :=
    Nat.card_le_card_of_injective (fun v : V => (⟨v.1, by rw [← hTcoe, hTN]⟩ : {x : A // pi^[N] x = x}))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  rw [hcardV, hfix N hN] at hVle
  have hDnu : D ≤ nu N := (Nat.pow_le_pow_iff_right hl.out.one_lt).mp hVle
  have hDb : D ≤ C + e * (8 * (C + e) + 2) := by
    refine le_of_le_add_mul_clog hl.out.two_le ?_
    calc D ≤ nu N := hDnu
      _ ≤ C + e * padicValNat l N := hnu N hN
      _ ≤ C + e * Nat.clog l D := by gcongr
  have hSV : S.card ≤ Nat.card V := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective (fun x : S => (⟨x.1, (hmemV _).mpr ⟨hS x.1 x.2, hSfix x.1 x.2⟩⟩ : V))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  calc S.card ≤ Nat.card V := hSV
    _ = l ^ D := hcardV
    _ ≤ l ^ (C + e * (8 * (C + e) + 2)) := Nat.pow_le_pow_right hl.out.pos hDb

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CP4a_TrExact =====
section

/-!
# S4-CP4a, part d1: traces are additive along short exact sequences of free modules

`trace_eq_add_of_exact`: for `0 → P → M → Q → 0` exact (`P`, `Q` finite free over a commutative ring) and
compatible endomorphisms `fP, f, fQ`, `Tr f = Tr fP + Tr fQ` (the sequence splits since `Q` is projective; in the
split coordinates `f` is block upper triangular, and the off-diagonal block has trace `0`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.CP4a

variable {R : Type*} [CommRing R] {P M Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]

/-- **Trace additivity** along `0 → P → M → Q → 0` (finite free `P`, `Q`). -/
theorem trace_eq_add_of_exact [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q]
    (i : P →ₗ[R] M) (π : M →ₗ[R] Q) (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : LinearMap.range i = LinearMap.ker π) (f : Module.End R M) (fP : Module.End R P) (fQ : Module.End R Q)
    (hP : ∀ p, f (i p) = i (fP p)) (hQ : ∀ x, π (f x) = fQ (π x)) :
    LinearMap.trace R M f = LinearMap.trace R P fP + LinearMap.trace R Q fQ := by
  obtain ⟨e, he1, he2⟩ := exists_split_of_exact i π hi hπ hex
  have : Module.Free R M := Module.Free.of_equiv e
  have : Module.Finite R M := Module.Finite.equiv e
  rw [← LinearMap.trace_conj' f e.symm]
  set g := e.symm.conj f with hgdef
  have hg1 : ∀ p, g (p, 0) = (fP p, 0) := fun p => by
    rw [hgdef, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, he1, hP, ← he1, LinearEquiv.symm_apply_apply]
  have hg2 : ∀ q, (g (0, q)).2 = fQ q := fun q => by
    rw [hgdef, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, ← he2, hQ, he2, LinearEquiv.symm_apply_apply]
  set h := LinearMap.fst R P Q ∘ₗ g ∘ₗ LinearMap.inr R P Q with hh
  have hsplit : g = LinearMap.prodMap fP fQ + LinearMap.inl R P Q ∘ₗ (h ∘ₗ LinearMap.snd R P Q) := by
    refine LinearMap.prod_ext (LinearMap.ext fun p => ?_) (LinearMap.ext fun q => ?_)
    · simp [hg1]
    · refine Prod.ext ?_ ?_
      · simp [hh]
      · simp [hg2]
  rw [hsplit, map_add, LinearMap.trace_prodMap', LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    LinearMap.snd_comp_inl, LinearMap.comp_zero, map_zero, add_zero]

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Les =====
section

/-!
# S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)

* `trace_les` / `trace_les_pow`: for an exact `0 → H₀ → B → C → P → 0` with compatible endomorphisms
  (`H₀`, `B / H₀`, `P` finite free), `Tr(f_C^m) = Tr(f_B^m) - Tr(f_{H₀}^m) + Tr(f_P^m)`.
* `trace_funLeft`: the trace of `b ↦ b ∘ σ` on `S → R` is `#{s | σ s = s}`.
* Constant coefficients (`Representation.trivial k G k`, generic profinite-style `G`, `Γ`, boundary `I`):
  `trace_frobH0_triv` (`= 1`), `trace_frobBdry_triv` (`= #Fix(τ^m)`), `trace_frobH2c_triv` (`= χ^m`),
  `trace_frobH1c_triv`: `Tr(F^m | H¹_c) = #Fix(τ^m) - 1 + Tr(F^m | H¹_par)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CP4a

open CurveCoh

section Abstract

end Abstract

section Pair

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) [Γ.Normal]

theorem trace_frobH2c_triv (ψ : G) (χ : k) (m : ℕ) :
    LinearMap.trace k (H2c (Representation.trivial k G k) Γ)
      (frobH2c (Representation.trivial k G k) Γ ψ χ ^ m) = χ ^ m := by
  have hf : frobH2c (Representation.trivial k G k) Γ ψ χ = χ • 1 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
    exact frobH2c_mk _ _ _ _ _
  rw [hf, smul_pow, one_pow, map_smul,
    trace_one_of_equiv (h2cConstEquiv (Representation.trivial k G k) Γ (fun _ => rfl)), smul_eq_mul, mul_one]

end Pair

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_IsogDegB_Unram =====
section

/-!
# S4-IsogDegB, algebra part (lemma L27 of S4_COREB_ROUTE.md §3)

`S → R` a local homomorphism of local rings. If `𝔪_R = 𝔪_S R + 𝔪_R²` (the cotangent map is surjective)
and `R = im S + 𝔪_R`, then `Ω[R⁄S] = 0` (Nakayama), so `R` is formally unramified over `S`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.IsogDegB

open IsLocalRing

section Unram

variable {S R : Type*} [CommRing S] [CommRing R] [IsLocalRing S] [IsLocalRing R] [Algebra S R]
  [IsLocalHom (algebraMap S R)]

/-- Nakayama: surjective cotangent map + residue fields generated by `S` give `Ω[R⁄S] = 0`. -/
theorem subsingleton_kaehler [Module.Finite R Ω[R⁄S]]
    (hres : ∀ r : R, ∃ s : S, r - algebraMap S R s ∈ maximalIdeal R)
    (hle : maximalIdeal R ≤ Ideal.map (algebraMap S R) (maximalIdeal S) ⊔ maximalIdeal R ^ 2) :
    Subsingleton Ω[R⁄S] := by
  have hspan : Submodule.span R (Set.range (KaehlerDifferential.D S R)) ≤
      (maximalIdeal R) • (⊤ : Submodule R Ω[R⁄S]) := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    obtain ⟨s, hs⟩ := hres r
    have h := D_mem_smul_of_mem (S := S) (hle hs)
    rwa [map_sub, (KaehlerDifferential.D S R).map_algebraMap, sub_zero] at h
  rw [KaehlerDifferential.span_range_derivation] at hspan
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤
    (Module.Finite.fg_top) hspan (maximalIdeal_le_jacobson _)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hx : x ∈ (⊤ : Submodule R Ω[R⁄S]) := Submodule.mem_top
  rwa [hbot, Submodule.mem_bot] at hx

theorem formallyUnramified_of_le [Module.Finite R Ω[R⁄S]]
    (hres : ∀ r : R, ∃ s : S, r - algebraMap S R s ∈ maximalIdeal R)
    (hle : maximalIdeal R ≤ Ideal.map (algebraMap S R) (maximalIdeal S) ⊔ maximalIdeal R ^ 2) :
    Algebra.FormallyUnramified S R :=
  ⟨subsingleton_kaehler hres hle⟩

end Unram

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_JacFrob_Hom =====
section

/-!
# S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects

Generic (JacComplete context): `ptW` (a `K`-point of `J` inside `jX0(D(φ u0))` comes from a `K`-point of
`S_g[1/u0][1/φ u0]`), `UJ W` (the dense open `fst⁻¹W ∩ snd⁻¹W ∩ μ⁻¹W` of `J × J`), and `isMonHom_of_cls`:
a map `ψ : J ⟶ J` acting on the classes of the `K`-points over a dense open `W` through an additive map `s`
is a homomorphism of group objects. For `J = J_{F-bar}`: **`isMonHom_piJ`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem nonempty_preimage_over {A B : Over (Spec (.of K))} (g : A ⟶ B) (t : B ⟶ A) (h : t ≫ g = 𝟙 B)
    (W : B.left.Opens) (hW : (W : Set B.left).Nonempty) :
    ((g.left ⁻¹ᵁ W : A.left.Opens) : Set A.left).Nonempty := by
  obtain ⟨w, hw⟩ := hW
  refine ⟨t.left w, ?_⟩
  show g.left (t.left w) ∈ W
  rw [← comp_left_apply, h]
  exact hw

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_CoreB_Key =====
section

/-!
# Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)

* Tate matrices are closed under `0`, `-`, `+`, integer constants and polynomial evaluation (`isTateMat_aeval`).
* `h1inj_of_injective`, `h1span_of_card`: the basis hypotheses of CoreA from injectivity of `tateMap 1` and the count
  `#D[l] ≤ l^s`.
* `iotaG`: `D = l^k0 A ↪ Pic⁰(X̄)`, `π`-equivariant; `card_kerD`: `#ker F(π|D) = l ^ v_l(#ker F(π))`.
* `norm_deg_eq_norm_det` (hkey for `deg F ≠ 0`).
-/

set_option autoImplicit false

open Polynomial
open scoped Matrix

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

section Gen

variable {G : Type*} [AddCommGroup G] {l : ℕ} [Fact l.Prime]

omit [Fact l.Prime] in
theorem mem_range_pow (h : ∀ y : G, ∃ z, l • z = y) (k : ℕ) (y : G) : y ∈ (smulHom G (l ^ k)).range := by
  obtain ⟨z, hz⟩ := exists_pow_smul_eq h k y
  exact AddMonoidHom.mem_range.mpr ⟨z, by rw [smulHom_apply, hz]⟩

end Gen

section Spec

end Spec

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_EtLeray_ExtV =====
section

/-!
# S4-EtLeray, part 17: vanishing below the row (`Ext` form)

`adj : L ⊣ R`, `L : D ⥤ C` exact, `C` with enough injectives, `R` left exact.
* `ext1_eq_zero`: `R N` injective and `R¹ N = 0` ⇒ `Ext¹(L A, N) = 0`;
* `ext_row_eq_zero j`: `R N` injective, `R^(q+1) N = 0` for `q ≠ j` ⇒ `Ext^(n+1)(L A, N) = 0` for `n < j`;
* **`ext_eq_zero_of_lt`**: `R^q N = 0` for all `q ≠ i` ⇒ `Ext^n(L A, N) = 0` for `n < i`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable (A : D)

attribute [local instance] Ext.subsingleton_of_injective

include adj in
/-- **Vanishing below the row**: `R^q N = 0` for all `q ≠ i` ⇒ `Ext^n(L A, N) = 0` for `n < i`. -/
theorem ext_eq_zero_of_lt (i : ℕ) (N : C) (hN : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N))
    (n : ℕ) (hn : n < i) (x : Ext (L.obj A) N n) : x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hz : IsZero (R.obj N) := (hN 0 (by omega)).of_iso (R.rightDerivedZeroIsoSelf.app N).symm
  cases n with
  | zero =>
    obtain ⟨y, rfl⟩ := (edge_zero_bijective adj A N).2 x
    rw [(Ext.addEquiv₀.injective (hz.eq_of_tgt _ _) : y = 0), map_zero]
  | succ n =>
    exact ext_row_eq_zero adj A j N hz.injective (fun q hq => hN (q + 1) (by omega)) n (by omega) x

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_CdOne_KumVal =====
section

/-!
# S4-PD (3)(iii)(K), part V: primes and valuations along finite levels `M ≤ L` of `K̄ / K`

`B_M = integralClosure A M` for an intermediate field `M` of `K̄ / K`.
* `underI h w`: the prime of `B_M` under a prime `w` of `B_L` (`h : M ≤ L`), `mem_underI`, `underI_trans`;
* `val_underI`: for `L ∈ unramSet A K` (unramified over `A`), `v_{under w}(x) = v_w(x)` for `x ∈ M`;
* `log_val_mul`, `finite_log_val_ne_zero`: additivity and finite support of `w ↦ log v_w(x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IsDedekindDomain RamanujanPetersson.Kummer

noncomputable section

section Gen

end Gen

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

/-- The prime of `B_M` under a prime of `B_L`, for `M ≤ L`. -/
def underI {M L : IntermediateField K (AlgebraicClosure K)} (h : M ≤ L)
    [IsDedekindDomain (integralClosure A M)] [IsDedekindDomain (integralClosure A L)]
    (w : HeightOneSpectrum (integralClosure A L)) : HeightOneSpectrum (integralClosure A M) where
  asIdeal := w.asIdeal.comap (incl A K h)
  isPrime := by
    have := w.isPrime
    exact Ideal.IsPrime.comap _
  ne_bot := by
    intro h0
    apply (w.under A).ne_bot
    change Ideal.comap (algebraMap A (integralClosure A L)) w.asIdeal = ⊥
    have hc : algebraMap A (integralClosure A L) =
        ((incl A K h : integralClosure A M →+* integralClosure A L)).comp (algebraMap A (integralClosure A M)) :=
      RingHom.ext fun a => ((incl A K h).commutes a).symm
    have h0' : Ideal.comap ((incl A K h : integralClosure A M →+* integralClosure A L)) w.asIdeal = ⊥ := h0
    rw [hc, ← Ideal.comap_comap, h0']
    exact Ideal.comap_bot_of_injective _ (algebraMap_integralClosure_injective A M)

end

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_KumGrp =====
section

/-!
# S4-PD (3)(iii)(K), part G: the decomposition group of a finite level

For a normal finite level `ML ≤ K_U` and an intermediate field `E` of `K_U / E₀`:
* `resML`: restriction `π₁(U) → Gal(ML/K)`, `resML_apply`; `toPi1`: `Gal(K_U/E₀) → π₁(U)`;
* `Hgrp`: the image of `Gal(K_U/E)` in `Gal(ML/K)`; `exists_of_mem_Hgrp`, `Hgrp_fix` (it fixes `ML ∩ E`) and
  `mem_of_Hgrp_fix` (its fixed elements lie in `E`, by infinite Galois theory).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [Algebra A K]

theorem resML_apply {ML : IntermediateField K (AlgebraicClosure K)} (hLU : ML ≤ maxUnram A K) [Normal K ML]
    (σ : Pi1 A K) (y : ML) : ((resML A hLU σ y : ML) : AlgebraicClosure K) =
      ((σ (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K) := by
  letI : Algebra ML (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K ML (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ ML y)

/-- `Gal(K_U/E₀) → π₁(U)` (forget `E₀`-linearity). -/
def toPi1 (E₀ : IntermediateField K (maxUnram A K)) : (maxUnram A K ≃ₐ[E₀] maxUnram A K) →* Pi1 A K where
  toFun ρ := ρ.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl

end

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

lemma IsHigman.apply_inv {E : P →ₗ[R] P} (hE : IsHigman ρ E) (x : P) :
    ∑ h : G, ρ h⁻¹ (E (ρ h x)) = x := by
  conv_rhs => rw [← hE.apply x]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun h => by simp)

end Higman

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_PerfectCx_CxAlg =====
section

/-!
# S4-PD (5), E3 algebra: products, coinvariants of products, and the right regular module

* `repPi`: the pointwise representation on a dependent product; `isProj_prod`, `isProj_pi`;
* `coinvProd`, `coinvPi`: `((P × Q) ⊗ M)_G ≃ (P ⊗ M)_G × (Q ⊗ M)_G` and the same for finite products;
* `rRep`: `Gf` acting on `k[Gf]` by right multiplication by `h⁻¹`; `isProj_rRep`; balancedness `mk_mul_tmul`;
  `coinvA : (k[Gf] ⊗ M)_{Gf} ≃ M`, `⟦a ⊗ m⟧ ↦ a · m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open MonoidAlgebra TensorProduct HattoriStallings Representation

noncomputable section

section Gen

variable {k : Type} [CommRing k] {Gf : Type} [Group Gf]

theorem isProj_prod [Fintype Gf] {P Q : Type} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    {ρ : Representation k Gf P} {σ : Representation k Gf Q} (hρ : IsProj ρ) (hσ : IsProj σ) :
    IsProj (ρ.prod σ) := by
  obtain ⟨E, hE⟩ := hρ
  obtain ⟨F, hF⟩ := hσ
  refine ⟨E.prodMap F, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; exact hE.apply x.1
  · rw [Prod.snd_sum]; exact hF.apply x.2

section Prod

end Prod

section Pi

end Pi

end Gen

section Right

variable (k : Type) [CommRing k] (Gf : Type) [Group Gf]

variable {k Gf}

theorem e1_apply (a : MonoidAlgebra k Gf) : e1 a = single 1 (a.coeff 1) := rfl

end Right

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_HattoriStallings_SES =====
section

/-!
# Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules

* `avg ρ σ f = ∑_g σ g ∘ f ∘ ρ g⁻¹` is always equivariant; `IsHigman ρ E ↔ avg ρ ρ E = id`.
* `exists_equivariant_lift`: a projective (Higman) representation lifts equivariantly along
  equivariant surjections.
* `exists_equivariant_splitting`: a short exact sequence with projective quotient splits equivariantly.
* `hs_ses`: additivity of the HS trace on short exact sequences (and the sub is projective).
* `isHigman_of_basis`, `isProj_permRep`: permutation modules of free `G`-sets are projective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap

section Avg

end Avg

section SES

end SES

section Perm

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P]

/-- **The permutation module of a finite free `G`-set is projective over `R[G]`.** -/
theorem isProj_permRep {X : Type*} [Finite X] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) : IsProj (permRep R G X) := by
  classical
  let rep : X → X := fun x => (Quotient.mk'' x : Quotient (MulAction.orbitRel G X)).out
  have hrep : ∀ x, ∃ g : G, g • x = rep x := fun x =>
    MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.mk_out' x))
  have hrep_smul : ∀ (g : G) (x : X), rep (g • x) = rep x := fun g x =>
    congrArg Quotient.out
      (Quotient.sound' (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x g)) :
        (Quotient.mk'' (g • x) : Quotient (MulAction.orbitRel G X)) = Quotient.mk'' x)
  let S : Set X := {x | rep x = x}
  refine ⟨_, isHigman_of_basis (Pi.basisFun R X) (fun g x => ?_) S fun x => ?_⟩
  · simp [Pi.basisFun_apply, permRep_single]
  · obtain ⟨g, hg⟩ := hrep x
    refine ⟨g⁻¹, ?_, ?_⟩
    · show rep ((g⁻¹)⁻¹ • x) = (g⁻¹)⁻¹ • x
      rw [inv_inv, hrep_smul]
      exact hg.symm
    · intro h hh
      have hh' : rep (h⁻¹ • x) = h⁻¹ • x := hh
      have e2 : h⁻¹ • x = g • x := by rw [← hh', hrep_smul, hg]
      have e3 : (g⁻¹ * h⁻¹) • x = x := by rw [mul_smul, e2, inv_smul_smul]
      have h4 := mul_eq_one_iff_eq_inv.1 (hfree _ _ e3)
      rw [inv_inv] at h4
      exact h4.symm

end Perm

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_PerfectCx_Frob =====
section

/-!
# S4-PD (5), E3: the Frobenius chain map on the cone complex

For `x ∈ G` with `x⁻¹ Δ x ⊆ Δ'`, `conjMap ρ x : Z¹(Δ'; M) → Z¹(Δ; M)`, `c ↦ (g ↦ ρ x (c (x⁻¹ g x)))`. For a Frobenius
lift `ψ` normalising `Γ`, a permutation datum `t : S → S`, `h : S → Γ` compatible with the boundary
(`CurveCoh.BdryCompat`), the maps `ρ ψ` (degree 0), `frob1` (degree 1, the `twistc` of `CurveCoh_Pair`) and `frob2`
(degree 2, `e ↦ (s ↦ conjMap (ψ h_s) (e (t s)))`) form a chain endomorphism of the cone complex `K(M)` (`cx0_frob`,
`cx1_frob`), natural in the coefficients (`frob1_natural`, `frob2_natural`). At `ρ = regRep Λ π` the three maps are
`Gf`-equivariant (`frob0_equiv`, `frob1_equiv`, `frob2_equiv`). `triMap` assembles endomorphisms of a `Tri` family.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings

noncomputable section

section Conj

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N] (ρ : Representation k G M)

theorem conjMap_apply (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ') (c : Z1 ρ Δ') (g : Δ) :
    (conjMap ρ x hx c : Δ → M) g = ρ x ((c : Δ' → M) (conjSub x hx g)) := rfl

end Conj

section Frob

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k G M) (σ : Representation k G N)
  (Γ : Subgroup G) [hΓ : Γ.Normal] {S : Type} (I : S → Subgroup G) (ψ : G) (t : S → S) (h : S → Γ)

/-- Frobenius on `K¹ = Z¹(Γ; M) × M^S`: `(c, b) ↦ (T_ψ c, s ↦ ρ ψ (ρ (h s) (b (t s)) - c (h s)))`. -/
def frob1 : Z1 ρ Γ × (S → M) →ₗ[k] Z1 ρ Γ × (S → M) :=
  (conjMap ρ ψ (conj_mem_normal Γ ψ) ∘ₗ LinearMap.fst k _ _).prod (LinearMap.pi fun s =>
    ρ ψ ∘ₗ (ρ (h s : G) ∘ₗ LinearMap.proj (t s) ∘ₗ LinearMap.snd k _ _ -
      LinearMap.proj (h s) ∘ₗ (Z1 ρ Γ).subtype ∘ₗ LinearMap.fst k _ _))

theorem frob1_fst (p : Z1 ρ Γ × (S → M)) :
    (frob1 ρ Γ ψ t h p).1 = conjMap ρ ψ (conj_mem_normal Γ ψ) p.1 := rfl

theorem frob1_snd (p : Z1 ρ Γ × (S → M)) (s : S) :
    (frob1 ρ Γ ψ t h p).2 s = ρ ψ (ρ (h s : G) (p.2 (t s)) - (p.1 : Γ → M) (h s)) := rfl

/-- Frobenius on `K² = Π_s Z¹(Γ ⊓ I s; M)`: `e ↦ (s ↦ conjMap (ψ h_s) (e (t s)))`. -/
def frob2 (hI : BdryCompat Γ I ψ t h) : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  LinearMap.pi fun s => conjMap ρ (ψ * h s) (bdry_mem Γ I ψ t h hI s) ∘ₗ
    (LinearMap.proj (R := k) (t s) : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] Z1 ρ (Γ ⊓ I (t s)))

theorem frob2_apply (hI : BdryCompat Γ I ψ t h) (e : (s : S) → Z1 ρ (Γ ⊓ I s)) (s : S) (g : ↥(Γ ⊓ I s)) :
    (frob2 ρ Γ I ψ t h hI e s : ↥(Γ ⊓ I s) → M) g =
      ρ (ψ * h s) ((e (t s) : ↥(Γ ⊓ I (t s)) → M) (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) g)) := rfl

variable {ρ σ} in
/-- `frob1` is natural in the coefficients. -/
theorem frob1_natural (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m)) :
    frob1 σ Γ ψ t h ∘ₗ K1map ρ σ Γ q hq = K1map ρ σ Γ q hq ∘ₗ frob1 ρ Γ ψ t h :=
  LinearMap.ext fun p => Prod.ext (Subtype.ext (funext fun g => (hq ψ _).symm)) (funext fun s => by
    show σ ψ (σ (h s : G) (q (p.2 (t s))) - q ((p.1 : Γ → M) (h s))) =
      q (ρ ψ (ρ (h s : G) (p.2 (t s)) - (p.1 : Γ → M) (h s)))
    simp only [map_sub, hq])

variable {ρ σ} in
/-- `frob2` is natural in the coefficients. -/
theorem frob2_natural (hI : BdryCompat Γ I ψ t h) (q : M →ₗ[k] N)
    (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m)) :
    frob2 σ Γ I ψ t h hI ∘ₗ K2map ρ σ Γ I q hq = K2map ρ σ Γ I q hq ∘ₗ frob2 ρ Γ I ψ t h hI :=
  LinearMap.ext fun _ => funext fun _ => Subtype.ext (funext fun _ => (hq _ _).symm)

end Frob

section Model

end Model

section TriMap

end TriMap

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SInd =====
section

/-!
# S4-PD E4S, part 4: sections and induction cocycles

* `secOf π Δ p`: a section of `π` over `π(Δ)` with values in `Δ`.
* `lc_of_cocycle`: a cocycle vanishing on an open neighbourhood of `1` is locally constant.
* `indCoc`: the induction cocycle `g ↦ Σ_p p · χ((sec p)⁻¹ g sec((π g)⁻¹ p))` of a locally constant homomorphism
  `χ : Δ ∩ ker π → Λ`, a locally constant cocycle of `Δ` with values in `Λ[Gf]`.
* `coeff_nrmS`, `sum_single_ind`: norm elements through indicator coefficients.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra

section Sec

end Sec

section LC

end LC

section Ind

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Δ : Subgroup G) (K : Subgroup G)
  (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1)

/-- `(sec p)⁻¹ g sec((π g)⁻¹ p) ∈ Δ ∩ ker π`. -/
def indK (p : Δ.map π) (g : Δ) : K := ⟨_, indK_mem π Δ K hK p g⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem indK_mul (p : Δ.map π) (g h : Δ) :
    indK π Δ K hK p (g * h) = indK π Δ K hK p g * indK π Δ K hK ((gP π Δ g)⁻¹ * p) h := by
  have e : (π ((g : G) * h))⁻¹ * (p : Gf) = (π (h : G))⁻¹ * ((π (g : G))⁻¹ * p) := by
    rw [map_mul, mul_inv_rev, mul_assoc]
  apply Subtype.ext
  show (secOf π Δ p)⁻¹ * ((g * h : Δ) : G) * secOf π Δ ((π ((g * h : Δ) : G))⁻¹ * p) =
    (secOf π Δ p)⁻¹ * (g : G) * secOf π Δ ((π (g : G))⁻¹ * p) *
      ((secOf π Δ ((π (g : G))⁻¹ * p))⁻¹ * (h : G) * secOf π Δ ((π (h : G))⁻¹ * ((π (g : G))⁻¹ * p)))
  rw [Subgroup.coe_mul, e]
  group

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem indK_coe_of_ker (p : Δ.map π) (w : Δ) (hw : π (w : G) = 1) :
    (indK π Δ K hK p w : G) = (secOf π Δ p)⁻¹ * w * secOf π Δ p := by
  show (secOf π Δ p)⁻¹ * (w : G) * secOf π Δ ((π (w : G))⁻¹ * p) = _
  rw [hw, inv_one, one_mul]

variable [Fintype (Δ.map π)]

/-- The induction cochain of `χ : Δ ∩ ker π → Λ`. -/
def indFun (χ : K → Λ) (g : Δ) : MonoidAlgebra Λ Gf :=
  ∑ p : Δ.map π, single (p : Gf) (χ (indK π Δ K hK p g))

end Ind

section Norm

end Norm

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Newton =====
section

/-!
# Tame inertia, part Newton: the Abhyankar trinomial has exactly one small root (S4-PD item (2), T6)

For a valuation `v : L → ℤᵐ⁰` and `F` with `1 < v F` (a pole), every root `w` of `X^(p+1) - F X + 1` has
`log v w = -log v F` (small root) or `p · log v w = log v F` (big root) (`trin_val_cases`, three-term
ultrametric). If the trinomial splits, the product of the roots is `±1`, so the logs sum to `0` and exactly one
root is small (`trin_existsUnique_small`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Trin

variable {L : Type*} [Field L]

/-- **T6.** A split Abhyankar trinomial with `1 < v F` has exactly one root `w` with `v w < 1`. -/
theorem trin_existsUnique_small (v : Valuation L (WithZero (Multiplicative ℤ))) {p : ℕ} (hp : 0 < p) {F : L}
    (hF : 1 < v F) (hs : (trin p F).Splits) : ∃! w, (trin p F).IsRoot w ∧ v w < 1 := by
  classical
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, map_zero] at hF
    exact not_lt_of_ge zero_le' hF
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = WithZero.log (v F) := ⟨_, rfl⟩
  have hcF : v F = WithZero.exp c := by rw [hc, WithZero.exp_log ((Valuation.ne_zero_iff v).2 hF0)]
  have hc0 : 0 < c := by
    rw [hcF, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hF
    exact hF
  have hne : trin p F ≠ 0 := (trin_monic hp F).ne_zero
  obtain ⟨s, hsdef⟩ : ∃ s : Multiset L, s = (trin p F).roots := ⟨_, rfl⟩
  have hcard : Multiset.card s = p + 1 := by
    rw [hsdef, ← hs.natDegree_eq_card_roots, trin_natDegree hp F]
  have hmemr : ∀ w, w ∈ s ↔ (trin p F).IsRoot w := fun w => by rw [hsdef, mem_roots hne]
  have hroot : ∀ w ∈ s, w ^ (p + 1) - F * w + 1 = 0 := fun w hw =>
    (trin_isRoot_iff p F w).1 ((hmemr w).1 hw)
  have hw0 : ∀ w ∈ s, w ≠ 0 := by
    intro w hw h
    have h' := hroot w hw
    rw [h] at h'
    simp at h'
  let ℓ : L → ℤ := fun x => WithZero.log (v x)
  have hexp : ∀ w ∈ s, v w = WithZero.exp (ℓ w) := fun w hw =>
    (WithZero.exp_log ((Valuation.ne_zero_iff v).2 (hw0 w hw))).symm
  have hcases : ∀ w ∈ s, ℓ w = -c ∨ (p : ℤ) * ℓ w = c := fun w hw =>
    trin_val_cases v (hroot w hw) (hexp w hw) hcF hc0
  have hsum : (s.map ℓ).sum = 0 := by
    have h1 := hs.coeff_zero_eq_prod_roots_of_monic (trin_monic hp F)
    rw [trin_coeff_zero, ← hsdef] at h1
    have h3 := congrArg v h1
    rw [map_one, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
      val_prod_eq_exp v s hw0, ← WithZero.exp_zero] at h3
    exact (WithZero.exp_injective h3).symm
  have hcnt := count_small s ℓ hc0 p hcases
  rw [hsum, mul_zero, hcard] at hcnt
  have hr : Multiset.countP (fun x => ℓ x < 0) s = 1 := by
    have h : ((p : ℤ) + 1) * c * (1 - (Multiset.countP (fun x => ℓ x < 0) s : ℤ)) = 0 := by
      push_cast at hcnt
      linear_combination -hcnt
    rcases mul_eq_zero.1 h with h | h
    · exfalso
      have : (0 : ℤ) < ((p : ℤ) + 1) * c := mul_pos (by positivity) hc0
      omega
    · omega
  rw [Multiset.countP_eq_card_filter] at hr
  obtain ⟨w₀, hw₀⟩ := Multiset.card_eq_one.1 hr
  have hmem : ∀ w, w ∈ s.filter (fun x => ℓ x < 0) ↔ w = w₀ := fun w => by
    rw [hw₀, Multiset.mem_singleton]
  have hsmall : ∀ w ∈ s, v w < 1 ↔ ℓ w < 0 := fun w hw => by
    rw [hexp w hw, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  refine ⟨w₀, ?_, ?_⟩
  · have h0 := (hmem w₀).2 rfl
    rw [Multiset.mem_filter] at h0
    exact ⟨(hmemr w₀).1 h0.1, (hsmall w₀ h0.1).2 h0.2⟩
  · rintro w ⟨hw, hwv⟩
    have hws : w ∈ s := (hmemr w).2 hw
    exact (hmem w).1 (Multiset.mem_filter.2 ⟨hws, (hsmall w hws).1 hwv⟩)

end Trin

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_Loc =====
section

/-!
# S4-Swan (K2), part 6: local totally ramified data give a ramification function

`LocData G L`: a finite group `G` acting faithfully on a field `L`, a `G`-invariant discrete valuation
`v : L → ℤ ∪ {⊤}` with a uniformizer `ϖ` (`v ϖ = 1`), and the residue condition `res`: every integral `x` is
congruent mod `𝔭` to a `G`-invariant element (residue field of `L^G` = residue field of `L`, `G` acts trivially on it).
No completeness and no monogenicity are assumed: `res` gives the successive approximation that replaces
`B = A[ϖ]` (Serre, Local Fields IV §1). Then (`lb`) `v(σ ϖ_H - ϖ_H) ≤ v(σ x - x)` for every integral `H`-invariant
`x` and every element `ϖ_H` of `L^H` of minimal valuation, so `i(σ) = v(σ ϖ - ϖ)` is independent of `ϖ` and
defines a `RamFn G` (`LocData.ramFn`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

variable (G L : Type*) [Group G] [Field L] [MulSemiringAction G L]

namespace LocData

variable {G L} (D : LocData G L)

/-- The ramification function `i(σ) = v(σ ϖ - ϖ)`. -/
def ramFn : RamFn G where
  i σ := toENat (D.v (σ • D.ϖ - D.ϖ))
  i_eq_top σ := by
    rw [toENat_eq_top_iff, AddValuation.top_iff, sub_eq_zero]
    exact ⟨D.eq_one_of_fix_ϖ, fun h => by rw [h, one_smul]⟩
  one_le σ := by
    have : (1 : WithTop ℤ) ≤ D.v (σ • D.ϖ - D.ϖ) :=
      D.v.map_le_sub (by rw [D.v_smul, D.v_ϖ]) (by rw [D.v_ϖ])
    have h2 := toENat_mono this
    rwa [show toENat 1 = 1 from rfl] at h2
  le_mul σ τ := by
    rw [← toENat_mono.map_min]
    apply toENat_mono
    have : (σ * τ) • D.ϖ - D.ϖ = σ • (τ • D.ϖ - D.ϖ) + (σ • D.ϖ - D.ϖ) := by
      rw [mul_smul, smul_sub]; ring
    rw [this, min_comm]
    refine le_trans ?_ (D.v.map_add _ _)
    rw [D.v_smul]
  i_inv σ := by
    congr 1
    have : σ⁻¹ • D.ϖ - D.ϖ = σ⁻¹ • (D.ϖ - σ • D.ϖ) := by
      rw [smul_sub, inv_smul_smul]
    rw [this, D.v_smul, AddValuation.map_sub_swap]
  i_conj σ τ := by
    congr 1
    have : (τ * σ * τ⁻¹) • D.ϖ - D.ϖ = τ • (σ • (τ⁻¹ • D.ϖ) - τ⁻¹ • D.ϖ) := by
      rw [mul_smul, mul_smul, smul_sub, smul_inv_smul]
    rw [this, D.v_smul]
    exact D.v_unif_eq (by rw [D.v_smul, D.v_ϖ]) D.v_ϖ σ

theorem ramFn_i (σ : G) : D.ramFn.i σ = toENat (D.v (σ • D.ϖ - D.ϖ)) := rfl

/-- `i(σ)` through any uniformizer. -/
theorem ramFn_i_of_unif {ϖ' : L} (h : D.v ϖ' = 1) (σ : G) :
    D.ramFn.i σ = toENat (D.v (σ • ϖ' - ϖ')) := by
  rw [ramFn_i, D.v_unif_eq D.v_ϖ h]

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_RepQ =====
section

/-!
# S4-Swan (K2), part 4: Swan conductor as an upper-numbering integral; quotient compatibility

`G^v = G_{idxR v}` for real `v` (`idxR v` = least `m` with `v ≤ φ(m)`), and
`Sw(ρ) = ∫_0^T codim V^{G^v} dv` for `T ≥ φ(top)` (`swan_eq_integral`). With Herbrand's theorem (`map_upper`)
this gives the quotient compatibility `Sw_G(Infl ρ) = Sw_{G/H}(ρ)` over any field (`swan_comp`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Module MeasureTheory

namespace RamFn

variable {G : Type*} [Group G] [Fintype G] (R : RamFn G)

theorem exists_le_phiR (v : ℝ) : ∃ m : ℕ, v ≤ (R.phi m : ℝ) := by
  obtain ⟨m, hm⟩ := R.exists_le_phi ((⌈v⌉ : ℤ) : ℚ)
  refine ⟨m, (Int.le_ceil v).trans ?_⟩
  have : (((⌈v⌉ : ℤ) : ℚ) : ℝ) ≤ (R.phi m : ℝ) := by exact_mod_cast hm
  simpa using this

/-- Upper index for real `v`: the least `m` with `v ≤ φ(m)`, so `G^v = G_{idxR v}`. -/
def idxR (v : ℝ) : ℕ := Nat.find (R.exists_le_phiR v)

theorem idxR_le_iff (v : ℝ) (n : ℕ) : R.idxR v ≤ n ↔ v ≤ (R.phi n : ℝ) := by
  constructor
  · intro h
    exact (Nat.find_spec (R.exists_le_phiR v)).trans (by exact_mod_cast R.phi_strictMono.monotone h)
  · intro h
    exact Nat.find_min' _ h

theorem idxR_mono : Monotone R.idxR := fun v w h => by
  rw [R.idxR_le_iff]
  exact h.trans ((R.idxR_le_iff w _).1 le_rfl)

theorem idxR_eq {v : ℝ} {u : ℕ} (h1 : (R.phi u : ℝ) < v) (h2 : v ≤ (R.phi (u + 1) : ℝ)) :
    R.idxR v = u + 1 := by
  apply le_antisymm ((R.idxR_le_iff v _).2 h2)
  by_contra hlt
  have := (R.idxR_le_iff v u).1 (by omega)
  linarith

theorem idxR_ratCast (q : ℚ) : R.idxR q = R.upperIdx q := by
  apply le_antisymm
  · rw [R.idxR_le_iff]
    exact_mod_cast (R.upperIdx_le_iff q _).1 le_rfl
  · rw [R.upperIdx_le_iff]
    exact_mod_cast (R.idxR_le_iff q _).1 le_rfl

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V)

/-- `v ↦ codim V^{G^v}` for real `v`. -/
def codU (v : ℝ) : ℝ := cod ρ (R.lower (R.idxR v))

theorem codU_antitone : Antitone (R.codU ρ) := fun _ _ h => by
  unfold codU
  exact_mod_cast cod_mono ρ (R.lower_antitone (R.idxR_mono h))

theorem integral_codU_piece (u : ℕ) :
    ∫ v in (R.phi u : ℝ)..(R.phi (u + 1) : ℝ), R.codU ρ v =
      ((R.phi (u + 1) : ℝ) - R.phi u) * cod ρ (R.lower (u + 1)) := by
  have hle : (R.phi u : ℝ) ≤ R.phi (u + 1) := by exact_mod_cast (R.phi_lt_succ u).le
  rw [intervalIntegral.integral_congr_ae' (g := fun _ => (cod ρ (R.lower (u + 1)) : ℝ)) ?_ ?_,
    intervalIntegral.integral_const, smul_eq_mul]
  · exact Filter.Eventually.of_forall fun v hv => by
      unfold codU
      rw [R.idxR_eq hv.1 hv.2]
  · exact Filter.Eventually.of_forall fun v hv => absurd (hv.1.trans_le hv.2) (not_lt.2 hle)

theorem integral_codU_tail {T : ℝ} (hT : (R.phi R.top : ℝ) ≤ T) :
    ∫ v in (R.phi R.top : ℝ)..T, R.codU ρ v = 0 := by
  rw [intervalIntegral.integral_congr_ae' (g := fun _ => (0 : ℝ)) ?_ ?_, intervalIntegral.integral_zero]
  · exact Filter.Eventually.of_forall fun v hv => by
      unfold codU
      have h : R.top + 1 ≤ R.idxR v := by
        by_contra h
        have := (R.idxR_le_iff v R.top).1 (by omega)
        linarith [hv.1]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd, show R.top + 1 + d = (R.top + d) + 1 by omega, R.lower_eq_bot (by omega), cod_bot]
      simp
  · exact Filter.Eventually.of_forall fun v hv => absurd (hv.1.trans_le hv.2) (not_lt.2 hT)

/-- `Sw(ρ) = ∫_0^T codim V^{G^v} dv` for any `T ≥ φ(top)`. -/
theorem swan_eq_integral {T : ℝ} (hT : (R.phi R.top : ℝ) ≤ T) :
    (R.swan ρ : ℝ) = ∫ v in (0 : ℝ)..T, R.codU ρ v := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (R.codU ρ) volume a b := fun _ _ =>
    (R.codU_antitone ρ).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (R.phi R.top)) (hI _ T),
    R.integral_codU_tail ρ hT, add_zero]
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := R.codU ρ)
    (a := fun u => (R.phi u : ℝ)) (n := R.top) (fun u _ => hI _ _)
  simp only [R.phi_zero, Rat.cast_zero] at hs
  rw [← hs, R.swan_eq_phi ρ le_rfl]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [R.integral_codU_piece ρ u]

section Quot

end Quot

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobT =====
section

/-!
# S4-Swan (K2), part 11: towers of local data (independence of the level)

`LocData.Tower D D' ι r`: local data `D` on `L` (group `G`) and `D'` on `L'` (group `G'`), a field embedding
`ι : L → L'` and a surjection `r : G' → G` with `σ • ι x = ι (r σ • x)`, such that `v' ∘ ι = |ker r| · v` and
`v'` takes values in `|ker r| ℤ` on `ker r`-invariants. Then `ι ϖ` is `QData` for `ker r`, Serre's quotient formula
holds for `(D'.ramFn, D.ramFn, r)`, and the Swan conductor and the upper numbering are compatible with `r`.
This is the level-independence step of the global theory (`L ⊆ L'` two finite levels at a place over `∞`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

namespace LocData

variable {G L G' L' : Type*} [Group G] [Field L] [MulSemiringAction G L]
  [Group G'] [Field L'] [MulSemiringAction G' L']
  (D : LocData G L) (D' : LocData G' L') (ι : L →+* L') (r : G' →* G) [Fintype r.ker]

variable {D D' ι r}

theorem Tower.nq_eq (hT : Tower D D' ι r) {s : G} (hs : s ≠ 1) (σ : G') (hσ : r σ = s) :
    D'.nq (ι D.ϖ) σ = (D.ramFn.i s).toNat * Fintype.card r.ker := by
  have hne : s • D.ϖ - D.ϖ ≠ 0 := by
    intro h0
    exact hs (D.eq_one_of_fix_ϖ (sub_eq_zero.1 h0))
  have h0 : 0 ≤ D.v (s • D.ϖ - D.ϖ) := D.v_sub_smul_nonneg s (by rw [D.v_ϖ]; exact zero_le_one)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, D.v (s • D.ϖ - D.ϖ) = m := by
    induction h : D.v (s • D.ϖ - D.ϖ) with
    | top => exact absurd ((AddValuation.top_iff _).1 h) hne
    | coe a => exact ⟨a, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm] at h0; exact_mod_cast h0
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  have h1 : σ • ι D.ϖ - ι D.ϖ = ι (s • D.ϖ - D.ϖ) := by rw [hT.compat, hσ, map_sub]
  rw [LocData.nq, h1, hT.v_iota _ _ hm, D.ramFn_i, hm, toENat_coe, toENat_coe]
  have : ((Fintype.card r.ker : ℤ) * (k : ℤ)) = ((Fintype.card r.ker * k : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast, Int.toNat_natCast, ENat.toNat_natCast, ENat.toNat_natCast, mul_comm]

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Count =====
section

/-!
# Tame inertia, part Count: the inertia orbit of an `N`-th root of the small root is full (S4-PD item (2), T8 count)

Let `S / R` be a finite Galois extension of Dedekind domains with group `G`, `P` a prime of `S` with finite residue
field, `F = a ∈ K = Frac R` a pole of order `c` at `P ∩ R` with `gcd(c, N) = 1`, `w` the unique root of
`X^(p+1) - F X + 1` with `v_P(w) < 1`, and `z^N = w`. Then `v_P(w) = |I| c` (`adicAdd_small_root`), while `v_P(z)`
is divisible by the order of the stabilizer `H` of `z` in `I = I(P)` (Swan `exists_adicAdd_fixed_eq`), so
`N |H| k = |I| c = |I : H| |H| c`, hence `N ∣ |I z|`; the orbit lies in the `N`-th roots of `w`, so it is all of them:
`∃ τ ∈ I, τ z = ζ z` for every `ζ` with `ζ^N = 1` (`exists_inertia_smul_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain WithZero

namespace RamanujanPetersson
namespace TameInertia

open Swan

noncomputable section

section Small

variable {S L : Type*} [CommRing S] [IsDedekindDomain S] [Field L] [Algebra S L] [IsFractionRing S L]

/-- The small root of the trinomial has `v_P(w) = -v_P(F)` (additive valuations). -/
theorem adicAdd_small_root (P : HeightOneSpectrum S) {p : ℕ} (hp : 0 < p) {F w : L}
    (hF : 1 < P.valuation L F) (hw : (trin p F).IsRoot w) (hwv : P.valuation L w < 1) (t : ℤ)
    (ht : adicAdd P F = ((-t : ℤ) : WithTop ℤ)) : adicAdd P w = (t : WithTop ℤ) := by
  have hw' := (trin_isRoot_iff p F w).1 hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw'
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact not_lt_of_ge zero_le hF
  have hwv0 : P.valuation L w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  have hFv0 : P.valuation L F ≠ 0 := (Valuation.ne_zero_iff _).2 hF0
  have hc0 : 0 < log (P.valuation L F) := by
    rw [← exp_log hFv0, ← exp_zero, exp_lt_exp] at hF
    exact hF
  have ha0 : log (P.valuation L w) < 0 := by
    rw [← exp_log hwv0, ← exp_zero, exp_lt_exp] at hwv
    exact hwv
  rcases trin_val_cases (P.valuation L) hw' (exp_log hwv0).symm (exp_log hFv0).symm hc0 with h | h
  · rw [adicAdd_apply, negLogV_of_ne P hF0] at ht
    have ht' := WithTop.coe_inj.1 ht
    rw [adicAdd_apply, negLogV_of_ne P hw0, h, WithTop.coe_inj]
    linarith
  · exfalso
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    have := mul_neg_of_pos_of_neg hp' ha0
    linarith

end Small

section Count

end Count

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LocNorm =====
section

/-!
# S4-PD (4), E4L part 4: the normalised tame generator at a finite level

* `zmod_exists_mul_of_nsmul`, `zmod_exists_unit_mul`: in `ℤ/N`, `ord(c) • g = 0` makes `g` a multiple of `c`, and
  elements of the same additive order differ by a unit.
* `exists_norm_tau` (N): for a boundary prime `Q`, a finite level `M ≤ K_U` with the prime `v = Q ∩ B_M`, and
  `J = I(Q) ∩ Fix(M)` (of finite exponent-index in `I(Q)`), there are `τ ∈ J` and a locally constant character
  `θ : J → ℤ/N` with `θ τ = 1`, invariant under `I(Q)`-conjugation, such that every locally constant character
  `χ : J → ℤ/N` is `χ(τ) • θ`, and `τ` is normalised by valuations: `kchar(α)(τ) = v(α ^ N) mod N` whenever
  `α ^ N ∈ M`. Uses `tame_inertia_le`, the valuation criterion `kchar_eq_of_val_lev` and the ramification converse
  `dvd_val_of_fix_lev`, through the cyclic subgroup of `ℤ/N` of valuations of level-`M` radicands.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section ZModAux

/-- In `ℤ/N`, elements killing each other's additive orders differ by a unit. -/
theorem zmod_exists_unit_mul {N : ℕ} [NeZero N] {c g : ZMod N} (h1 : addOrderOf c • g = 0)
    (h2 : addOrderOf g • c = 0) : ∃ u : (ZMod N)ˣ, g = u * c := by
  obtain ⟨x, hx⟩ := zmod_exists_mul_of_nsmul c g h1
  obtain ⟨y, hy⟩ := zmod_exists_mul_of_nsmul g c h2
  have hmN : addOrderOf c ∣ N :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  have : NeZero (addOrderOf c) := ⟨(addOrderOf_pos c).ne'⟩
  have hz : ∀ z : ZMod N, z * c = 0 ↔ ZMod.castHom hmN (ZMod (addOrderOf c)) z = 0 := by
    intro z
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, addOrderOf_dvd_iff_nsmul_eq_zero,
      nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hxy : ZMod.castHom hmN (ZMod (addOrderOf c)) x * ZMod.castHom hmN (ZMod (addOrderOf c)) y = 1 := by
    have h3 : (x * y - 1) * c = 0 := by linear_combination -hy - y * hx
    have h4 := (hz _).1 h3
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h4
    exact h4
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hmN ⟨_, _, hxy, by rw [mul_comm]; exact hxy⟩
  refine ⟨u, ?_⟩
  have hu' : ZMod.castHom hmN (ZMod (addOrderOf c)) (u : ZMod N) = ZMod.castHom hmN (ZMod (addOrderOf c)) x :=
    congrArg Units.val hu
  have h5 : ((u : ZMod N) - x) * c = 0 := (hz _).2 (by rw [map_sub, hu', sub_self])
  linear_combination hx - h5

end ZModAux

end

end TameInertia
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

end Transport

section Level

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (M : IntermediateField F (AlgebraicClosure F))

instance isScalarTower_FqM : IsScalarTower Fq Fq[X] M :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext <| by
    show algebraMap Fq (AlgebraicClosure F) c =
      algebraMap Fq[X] (AlgebraicClosure F) (algebraMap Fq Fq[X] c)
    rw [IsScalarTower.algebraMap_apply Fq F (AlgebraicClosure F),
      IsScalarTower.algebraMap_apply Fq[X] F (AlgebraicClosure F),
      ← IsScalarTower.algebraMap_apply Fq Fq[X] F]

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SDat =====
section

/-!
# S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data

`ResDat` collects data in the shape the arithmetic side produces: normalised generators `σ s` with `LocGen`,
cover points `t : T` over `sh t : S` with conjugators `x t ∈ Γ` and `y t = x t σ (sh t) (x t)⁻¹ ∈ Γ_H = Γ ∩ ker π`,
the coset condition `hrep`, the residue theorem `hR` and the existence statement `hE` (both `ℤ/N`-valued).
`ResDat.toResHyp` builds the `ResHyp` of part 2 over any `Λ` with `N = 0` in `Λ`
(`GR` via `conj_x`, `GE1`/`GE2` via the global induction cocycle `exists_glob` and `conj_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra TameInertia

section Dat

variable {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (π : G →* Gf) (Γ : Subgroup G) {S : Type} [Fintype S] [DecidableEq S] (I : S → Subgroup G)
  (N : ℕ) (T : Type) [Fintype T]

variable {π Γ I N T}

namespace ResDat

variable (D : ResDat π Γ I N T) {Λ : Type} [CommRing Λ] [Fintype (Γ.map π)]
  [∀ s, Fintype ((Γ ⊓ I s).map π)]

theorem hσJ (s : S) : D.σ s ∈ D.J s := (D.hJ s _).2 ⟨D.hσ s, D.hσπ s⟩

/-- `σ s` in `Γ`. -/
def sG (s : S) : Γ := ⟨D.σ s, (Subgroup.mem_inf.1 (D.hσ s)).1⟩

variable (Λ) in
/-- `N_s = Σ_{t over s} π(x_t)`. -/
def Ns (s : S) : MonoidAlgebra Λ Gf :=
  ∑ t ∈ Finset.univ.filter (fun t => D.sh t = s), single (π (D.x t)) (1 : Λ)

theorem hNs (s : S) : D.Ns Λ s * nrmS Λ ((Γ ⊓ I s).map π) = nrmS Λ (Γ.map π) := by
  ext z
  rw [coeff_nrmS (Γ.map π) z, Ns, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single_mul_apply, one_mul, coeff_nrmS]
  by_cases hz : z ∈ Γ.map π
  · obtain ⟨t0, ht0, hu⟩ := D.hrep s z hz
    rw [if_pos hz, Finset.sum_eq_single t0
      (fun t ht htne => if_neg fun h => htne (hu t ⟨(Finset.mem_filter.1 ht).2, h⟩))
      (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht0.1⟩)).elim), if_pos ht0.2]
  · rw [if_neg hz]
    exact Finset.sum_eq_zero fun t _ => if_neg fun h => hz (by
      have := (Γ.map π).mul_mem (Subgroup.mem_map_of_mem π (D.hx t)) (Subgroup.map_mono inf_le_left h)
      rwa [mul_inv_cancel_left] at this)

theorem cmem (t : T) (s : S) (j : G) (hj : j ∈ D.J s) : D.x t * j * (D.x t)⁻¹ ∈ D.ΓH := by
  obtain ⟨hjΔ, hjπ⟩ := (D.hJ s j).1 hj
  exact (D.hΓH _).2 ⟨Γ.mul_mem (Γ.mul_mem (D.hx t) (Subgroup.mem_inf.1 hjΔ).1) (Γ.inv_mem (D.hx t)), by
    rw [map_mul, map_mul, map_inv, hjπ, mul_one, mul_inv_cancel]⟩

/-- `j ↦ χ(x_t j x_t⁻¹)` on `J s`. -/
def cfun {M : Type*} (χ : D.ΓH → M) (t : T) (s : S) (j : D.J s) : M :=
  χ ⟨D.x t * j * (D.x t)⁻¹, D.cmem t s j j.2⟩

/-- The cover point over `s` of the coset of `q`. -/
def tOf (s : S) (q : Γ.map π) : T := (D.hrep s q q.2).exists.choose

theorem tOf_spec (s : S) (q : Γ.map π) :
    D.sh (D.tOf s q) = s ∧ (π (D.x (D.tOf s q)))⁻¹ * (q : Gf) ∈ (Γ ⊓ I s).map π :=
  (D.hrep s q q.2).exists.choose_spec

end ResDat

end Dat

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Lim =====
section

/-!
# S4-CurveCoh, part 6: functoriality in the coefficients and the `λ`-adic limit

Review END-2 / decision R19: the cohomology of parts 1-5 is stated over ANY commutative ring `k`, so it applies to
each level `O_λ ⧸ λⁿ` of an S4-Coeffs `CoeffTower` (`O_λ` the ring of integers of a finite `E_λ/ℚ_l`). For the
`λ`-adic limit we work over the one ring `k = O_λ`: an inverse system of `k`-representations `M n` of `G` (each
killed by `λⁿ`, i.e. an `O ⧸ λⁿ`-module viewed over `O`) with equivariant transition maps `f n : M (n+1) → M n`.

* `IsEquivariant`, `mapH0`, `mapH1`, `mapH1c`: functoriality of `H⁰`, `H¹`, `H¹_c` in the coefficients;
  `mapH1c_frobH1c`: it commutes with the operators `T_ψ` (so with the geometric Frobenius `F = T_{φ⁻¹}`);
  `mapH1c_bdryToH1c`, `h1cToH1_mapH1c`: it commutes with the maps of the exact sequence.
* `H0Lim`, `H1Lim`, `H1cLim`: the inverse limits `lim_n Hⁱ(M n)` (submodules of `Π n, Hⁱ(M n)`), and
  `frobH1cLim`: the geometric Frobenius on `lim_n H¹_c(M n)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {ρ : Representation k G M} {ρ' : Representation k G N} (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-! ## Functoriality -/

theorem pushc_mem_B1c {f : M →ₗ[k] N} (hf : IsEquivariant ρ ρ' f) {p : (Γ → M) × (S → M)}
    (hp : p ∈ B1c ρ Γ I) : pushc Γ f p ∈ B1c ρ' Γ I := by
  obtain ⟨hz, m, hm, hm'⟩ := hp
  refine ⟨pushc_mem_Z1c Γ I hf hz, f m, fun g => ?_, fun s => ?_⟩
  · show f (p.1 g) = ρ' g (f m) - f m
    rw [hm, map_sub, hf]
  · show f (p.2 s) = f m
    rw [hm']

/-- `H¹_c(f)`. -/
def mapH1c {f : M →ₗ[k] N} (hf : IsEquivariant ρ ρ' f) : H1c ρ Γ I →ₗ[k] H1c ρ' Γ I :=
  Submodule.mapQ _ _ ((pushc Γ f).restrict (fun p hp => pushc_mem_Z1c Γ I hf hp))
    (fun p hp => pushc_mem_B1c Γ I hf hp)

theorem mapH1c_mk {f : M →ₗ[k] N} (hf : IsEquivariant ρ ρ' f) (p : Z1c ρ Γ I) :
    mapH1c Γ I hf (H1c.mk ρ Γ I p) = H1c.mk ρ' Γ I ⟨pushc Γ f p, pushc_mem_Z1c Γ I hf p.2⟩ := rfl

section Frob

end Frob

/-! ## The `λ`-adic limit -/

section Lim

section Frob

end Frob

end Lim

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelAlg =====
section

/-!
# S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)

For an extension `0 → M →i E →p Λ → 0` of representations (`IsRepExt`), a lift `w` of `1` and, for every
boundary index `s`, an `I_s`-fixed lift `w'_s` of `1`:

* `relB` (`b_s := i⁻¹ (w - w'_s)`), `relPair` (`(c_w, b)` with `c_w = extCocycle`), **`relPair_mem`** (it is a
  relative cocycle of `CurveCoh.Z1c`), `relClass` (its class in `CurveCoh.H1c`);
* **`relClass_congr`**: the class does not depend on the lift `w`;
* **`relPair_eq_of`**: a characterization through any linear `φ : E → I₀` that restricts to an injective `ι` on `M`
  and intertwines the actions with operators `T τ`; consequences **`relPair_add`**, **`relPair_eq_zero`**,
  **`relClass_add`**.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact.RelAlg

open RamanujanPetersson.EtCompact

variable {Λ : Type} [CommRing Λ] {P : Type} [Group P] [TopologicalSpace P]
  {M : Type} [AddCommGroup M] [Module Λ M] {ρ : Representation Λ P M}
  {E : Type} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ P E} {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}
  {S : Type}

variable (I : S → Subgroup P)

/-- The class of the relative data in `H¹_c`. -/
def relClass (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (hfix : ∀ s, ∀ τ ∈ I s, ρE τ (w' s) = w' s) (hcl : IsLocallyConstant (extCocycle h w)) :
    CurveCoh.H1c ρ ⊤ I :=
  CurveCoh.H1c.mk ρ ⊤ I ⟨relPair h w w' hp, relPair_mem I h w w' hp hfix hcl⟩

/-- **The class does not depend on the lift `w`.** -/
theorem relClass_congr (h : IsRepExt ρ ρE i p) (w₁ w₂ : E) (w' : S → E) (h12 : p w₁ = p w₂)
    (hp₁ : ∀ s, p (w' s) = p w₁) (hp₂ : ∀ s, p (w' s) = p w₂)
    (hfix : ∀ s, ∀ τ ∈ I s, ρE τ (w' s) = w' s) (hcl₁ : IsLocallyConstant (extCocycle h w₁))
    (hcl₂ : IsLocallyConstant (extCocycle h w₂)) :
    relClass I h w₁ w' hp₁ hfix hcl₁ = relClass I h w₂ w' hp₂ hfix hcl₂ := by
  have hk : w₁ - w₂ ∈ LinearMap.range i := by
    rw [h.exact, LinearMap.mem_ker, map_sub, h12, sub_self]
  obtain ⟨m, hm⟩ := hk
  refine (Submodule.Quotient.eq _).2 ?_
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
  refine (CurveCoh.mem_B1c _ _ _ _).2 ⟨(CurveCoh.Z1c ρ ⊤ I).sub_mem (relPair_mem I h w₁ w' hp₁ hfix hcl₁)
    (relPair_mem I h w₂ w' hp₂ hfix hcl₂), m, fun g => h.inj ?_, fun s => h.inj ?_⟩
  · show i (extCocycle h w₁ g.1 - extCocycle h w₂ g.1) = i (ρ (g : P) m - m)
    have e1 : i (ρ (g : P) m) = ρE (g : P) (i m) := by
      rw [← LinearMap.comp_apply i (ρ (g : P)), h.equiv_i (g : P), LinearMap.comp_apply]
    rw [map_sub, i_extCocycle, i_extCocycle, map_sub, e1, hm, map_sub]
    abel
  · show i (relB h w₁ w' hp₁ s - relB h w₂ w' hp₂ s) = i m
    rw [map_sub, i_relB, i_relB, hm]
    abel

section Phi

variable {I₀ : Type} [AddCommGroup I₀] [Module Λ I₀]

variable {E₁ E₂ : Type} [AddCommGroup E₁] [Module Λ E₁] [AddCommGroup E₂] [Module Λ E₂]
  {ρE₁ : Representation Λ P E₁} {ρE₂ : Representation Λ P E₂} {i₁ : M →ₗ[Λ] E₁} {i₂ : M →ₗ[Λ] E₂}
  {p₁ : E₁ →ₗ[Λ] Λ} {p₂ : E₂ →ₗ[Λ] Λ}

/-- **Additivity of the class.** -/
theorem relClass_add (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (hfix : ∀ s, ∀ τ ∈ I s, ρE τ (w' s) = w' s) (hcl : IsLocallyConstant (extCocycle h w))
    (h₁ : IsRepExt ρ ρE₁ i₁ p₁) (w₁ : E₁) (w₁' : S → E₁) (hp₁ : ∀ s, p₁ (w₁' s) = p₁ w₁)
    (hfix₁ : ∀ s, ∀ τ ∈ I s, ρE₁ τ (w₁' s) = w₁' s) (hcl₁ : IsLocallyConstant (extCocycle h₁ w₁))
    (h₂ : IsRepExt ρ ρE₂ i₂ p₂) (w₂ : E₂) (w₂' : S → E₂) (hp₂ : ∀ s, p₂ (w₂' s) = p₂ w₂)
    (hfix₂ : ∀ s, ∀ τ ∈ I s, ρE₂ τ (w₂' s) = w₂' s) (hcl₂ : IsLocallyConstant (extCocycle h₂ w₂))
    (hadd : relPair h w w' hp = relPair h₁ w₁ w₁' hp₁ + relPair h₂ w₂ w₂' hp₂) :
    relClass I h w w' hp hfix hcl = relClass I h₁ w₁ w₁' hp₁ hfix₁ hcl₁ + relClass I h₂ w₂ w₂' hp₂ hfix₂ hcl₂ := by
  unfold relClass
  rw [← map_add]
  exact congrArg _ (Subtype.ext hadd)

/-- **The class vanishes** when the relative data does. -/
theorem relClass_eq_zero (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (hfix : ∀ s, ∀ τ ∈ I s, ρE τ (w' s) = w' s) (hcl : IsLocallyConstant (extCocycle h w))
    (h0 : relPair h w w' hp = 0) : relClass I h w w' hp hfix hcl = 0 := by
  unfold relClass
  rw [← map_zero (CurveCoh.H1c.mk ρ ⊤ I)]
  exact congrArg _ (Subtype.ext h0)

end Phi

end RamanujanPetersson.EtCompact.RelAlg

end

end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `j^* X₁ ≅ G` for `X₁ = j_! j^* j_* G`, with `hom = j^*(cnt) ≫ ε_G`. -/
def aIso (G : EtSh Λ U) : (res j Λ).obj (bdSC j G).X₁ ≅ G :=
  asIso ((res j Λ).map (cnt j G) ≫ (resAdj j Λ).counit.app G)

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- The boundary points `b ∉ U`. -/
abbrev Bd : Type := {b : P1 k // b ∉ Set.range j}

variable (Λ) in
/-- The scalar `v` with `ψ⁻¹ 1 = v • γ` in `(j^* Λ)_η̄` (`γ = resTrIso⁻¹ 1`). -/
def vS : Λ := Classical.choose (FixLift.resUnit_stalk_span j (genPt A)
  ((((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).inv).hom (oneStalk Λ (genPt A))))

omit [IsAlgClosed k] in
theorem psi_inv_one : (((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).hom).hom
    ((((geomPtAt (genPt A)).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).inv).hom (oneStalk Λ (genPt A))) =
    oneStalk Λ (genPt A) :=
  congrArg (fun φ => ModuleCat.Hom.hom φ (oneStalk Λ (genPt A)))
    ((((geomPtAt (genPt A)).stalkF Λ).map_comp (resUnitIsoOf (Λ := Λ) j).inv (resUnitIsoOf (Λ := Λ) j).hom).symm.trans
      ((congrArg (((geomPtAt (genPt A)).stalkF Λ).map) (resUnitIsoOf (Λ := Λ) j).inv_hom_id).trans
        (((geomPtAt (genPt A)).stalkF Λ).map_id _)))

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] [IsDomain A] in
theorem exists_eps (b : P1 k) : ∃ ε : stalk Λ (pbSES s).X₂ b,
    (((geomPtAt b).stalkF Λ).map (pbSES s).g).hom ε = oneStalk Λ b :=
  (ModuleCat.epi_iff_surjective _).1 ((epi_iff_stalk Λ _).1 (pbSES_shortExact s).epi_g b) (oneStalk Λ b)

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelAdd =====
section

/-!
# S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`

Everything is read off the images in the injective hull `I` (`φ_s := (j^* fst)_η̄`, `ι : G_η̄ → (j^* I)_η̄`, the
Galois operators `Top τ` on `(j^* I)_η̄`), then `RelAlg.relPair_eq_of`:

* generic: `stalk_lift`, `stalk_g_injective` (stalks of a short exact sequence);
* `iota`, `iota_injective`, `phi`, `phi_i`, `phi_f`, `Top`, `phi_fib`, `gam` (`ψ⁻¹ 1`), `lift_g`, `pi_phi`,
  **`exists_lift_of`** (a lift of `1` with prescribed image in `(j^* I)_η̄`), `pib_injective`, `pi_fst_apply`,
  `phi_wb`;
* **`relD_add`**: `Φ₀ (s₁ + s₂) = Φ₀ s₁ + Φ₀ s₂`; **`relD_comp_pi`**: `Φ₀ (t ≫ π) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- If the stalk of `T.X₁` vanishes, the stalk of `T.g` is injective. -/
theorem stalk_g_injective {T : ShortComplex (EtSh Λ X)} (hT : T.ShortExact) (x : X)
    (h0 : IsZero (stalk Λ T.X₁ x)) : Function.Injective (((geomPtAt x).stalkF Λ).map T.g).hom := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨z, rfl⟩ := stalk_lift hT x y hy
  exact (congrArg (fun φ => ModuleCat.Hom.hom φ z) (h0.eq_of_src (((geomPtAt x).stalkF Λ).map T.f) 0)).trans
    (LinearMap.zero_apply z)

end Gen

section P1

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelBd =====
section

/-!
# S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2

* `rr : j_* G ⟶ I` extends `ι` along `X₁ ↪ j_* G`; `rbar : Q ⟶ I/X₁`; `bdHom : bdSC ⟶ injPres`;
  **`bdδ_eq_cls`**: `bdδ (mk₀ q) = cls (q ≫ rbar)`;
* `isZero_res_bdQ`: `j^* Q = 0`; `gs_res_zero`;
* `g_bdStk`, `g_bdStk_apply`: `bdStkIso` inverts `(Q ← j_* G)_s̄`;
* `iota_cu`: `(j^* rr)_η̄ = ι ∘ (counit)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ] (G : EtSh Λ U)

theorem rbar_spec : (bdSC j G).g ≫ rbar j G = rr j G ≫ cokernel.π (Injective.ι (bdSC j G).X₁) :=
  cokernel.π_desc _ _ _

/-- `bdSC` maps to `0` under `j^*` on the quotient. -/
theorem res_g_zero : (res j Λ).map (bdSC j G).g = 0 := by
  refine (cancel_epi ((res j Λ).map (cnt j G))).1 ?_
  rw [comp_zero, ← Functor.map_comp]
  exact ((res j Λ).congr_map (bdSC j G).zero).trans ((res j Λ).map_zero _ _)

theorem isZero_res_bdQ : IsZero ((res j Λ).obj (bdQ j G)) := by
  have he : Epi ((res j Λ).map (bdSC j G).g) := ((bd_shortExact j G).map_of_exact (res j Λ)).epi_g
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi ((res j Λ).map (bdSC j G).g)).1 (by rw [res_g_zero, zero_comp, zero_comp])

end Gen

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLin_RelA =====
section

/-!
# S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)

* generic (`RelAlg`): `relPair_smul`, `relClass_smul` (scaled lifts in a common injective hull);
* `gs_smul_apply`, `fst_eps_smul`, **`relD_smul`**: `relD j (r • s) = r • relD j s` (same argument as
  S4-EtCompact's `relD_add`, through `exists_lift_of` and `RelAlg.relPair_eq_of`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelAlg

open RamanujanPetersson.EtCompact

variable {Λ : Type} [CommRing Λ] {P : Type} [Group P] [TopologicalSpace P]
  {M : Type} [AddCommGroup M] [Module Λ M] {ρ : Representation Λ P M}
  {E : Type} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ P E} {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}
  {S : Type} {I₀ : Type} [AddCommGroup I₀] [Module Λ I₀]
  {E₁ : Type} [AddCommGroup E₁] [Module Λ E₁] {ρE₁ : Representation Λ P E₁} {i₁ : M →ₗ[Λ] E₁}
  {p₁ : E₁ →ₗ[Λ] Λ}

variable (I : S → Subgroup P)

/-- **Scaling of the class.** -/
theorem relClass_smul (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (hfix : ∀ s, ∀ τ ∈ I s, ρE τ (w' s) = w' s) (hcl : IsLocallyConstant (extCocycle h w))
    (h₁ : IsRepExt ρ ρE₁ i₁ p₁) (w₁ : E₁) (w₁' : S → E₁) (hp₁ : ∀ s, p₁ (w₁' s) = p₁ w₁)
    (hfix₁ : ∀ s, ∀ τ ∈ I s, ρE₁ τ (w₁' s) = w₁' s) (hcl₁ : IsLocallyConstant (extCocycle h₁ w₁)) (r : Λ)
    (hsm : relPair h w w' hp = r • relPair h₁ w₁ w₁' hp₁) :
    relClass I h w w' hp hfix hcl = r • relClass I h₁ w₁ w₁' hp₁ hfix₁ hcl₁ := by
  unfold relClass
  rw [← map_smul]
  exact congrArg _ (Subtype.ext hsm)

end RamanujanPetersson.EtCompact.RelAlg

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_GOS_B_Loc2 =====
section

/-!
# S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)

Same setting as `Def_RP_GOS_B_Loc` (`A → B` Dedekind, `B` integral closure of `A` in `L`, `L / K` separable).
* `exists_mul_mem_not_mem`: for `v_P(x) ≤ 1` there is `s ∈ A \ P` with `s x ∈ A`;
* `exists_sub_mul_val_le` (R): if `v_P(z) ≤ exp (n+1) = v_P(w)` then `v_P(z - c w) ≤ exp n` for some `c ∈ A`;
* **`exists_val_trace_eq`** (F4): for `Q0` over `P` there is `y` with `v_Q(y) ≤ exp (e_Q n + d_Q)` over `P`
  (one more at `Q0`) and `v_P(Tr y) = exp (n + 1)`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section Resid

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- **R.** Residue approximation. -/
theorem exists_sub_mul_val_le (P : HeightOneSpectrum A) {z w : K} (n : ℤ)
    (hz : P.valuation K z ≤ exp (n + 1)) (hw : P.valuation K w = exp (n + 1)) :
    ∃ c : A, P.valuation K (z - algebraMap A K c * w) ≤ exp n := by
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero] at hw; exact exp_ne_zero hw.symm
  have hx : P.valuation K (z / w) ≤ 1 := by
    rw [map_div₀, hw]
    calc P.valuation K z / exp (n + 1) ≤ exp (n + 1) / exp (n + 1) := by
          gcongr; exact zero_le
      _ = 1 := div_self (exp_ne_zero)
  obtain ⟨s, hsP, c', hc'⟩ := exists_mul_mem_not_mem P hx
  obtain ⟨s', i, hi, hsi⟩ := P.isMaximal.exists_inv hsP
  refine ⟨c' * s', ?_⟩
  have hsK : algebraMap A K s ≠ 0 := by
    intro h; rw [map_eq_zero_iff _ (IsFractionRing.injective A K)] at h; exact hsP (h ▸ Submodule.zero_mem _)
  have heq : z - algebraMap A K (c' * s') * w = (z / w) * algebraMap A K i * w := by
    have h1 : algebraMap A K i = 1 - algebraMap A K s' * algebraMap A K s := by
      rw [← map_mul, ← map_one (algebraMap A K), ← map_sub]; congr 1; rw [← hsi]; ring
    rw [h1, map_mul, hc']
    field_simp
  rw [heq, map_mul, map_mul, hw, HeightOneSpectrum.valuation_of_algebraMap]
  have hi1 : P.intValuation i ≤ exp (-1) := by
    have := (HeightOneSpectrum.intValuation_le_pow_iff_mem P i 1).2 (by rwa [pow_one])
    simpa using this
  calc P.valuation K (z / w) * P.intValuation i * exp (n + 1) ≤ 1 * exp (-1) * exp (n + 1) := by
        gcongr
    _ = exp n := by rw [one_mul, ← exp_add]; congr 1; ring

end Resid

section OrdLemmas

end OrdLemmas

section ValOne

end ValOne

section Sharp

end Sharp

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Cot =====
section

/-!
# S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)

A `Cotrace dK dL` packages the place map `pr : ιL → ιK` (with a section), ramification indices `e`,
the different exponents `d ≥ 0`, a `K`-linear trace `tr : L → K`, and the local facts
F2 (`trace_le`), F4 (`trace_sharp`), R (`resid`) and fibrewise approximation (`approx`).
Here: the conorm `con`, the semilocal adeles `S` (constant on fibres), the trace `Tfun` on them, and
* `Tfun_mem_AD`: `α ∈ S ∩ A_L(con D + d) → T α ∈ A_K(D)`;
* `Tfun_mem_adeles`: `α ∈ S → T α ∈ adeles_K`;
* `exists_S_sub_mem_AD` (F1): every adele of `L` is `s + a` with `s ∈ S`, `a ∈ A_L(E)`.
-/

set_option autoImplicit false

noncomputable section

open WithZero RamanujanPetersson.RR

namespace RamanujanPetersson.GOS

variable {Fq K L ιK ιL : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
  [Algebra K L]

namespace Cotrace

variable {dK : Data Fq K ιK} {dL : Data Fq L ιL} (c : Cotrace dK dL)

/-- The conorm of a divisor: `(con D)(Q) = e_Q D(pr Q)`. -/
def con (D : ιK →₀ ℤ) : ιL →₀ ℤ :=
  Finsupp.ofSupportFinite (fun Q => (c.e Q : ℤ) * D (c.pr Q)) (by
    apply (D.support.finite_toSet.biUnion fun P _ => c.fib_finite P).subset
    intro Q hQ
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hQ
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hQ.2)) rfl)

theorem con_apply (D : ιK →₀ ℤ) (Q : ιL) : c.con D Q = (c.e Q : ℤ) * D (c.pr Q) := rfl

variable [IsScalarTower Fq K L]

/-- The trace on functions `ιL → L`: `(T α)(P) = tr (α (sec P))`. -/
def Tfun : (ιL → L) →ₗ[Fq] (ιK → K) :=
  LinearMap.pi fun P => (c.tr.restrictScalars Fq).comp (LinearMap.proj (c.sec P))

@[simp] theorem Tfun_apply (α : ιL → L) (P : ιK) : c.Tfun α P = c.tr (α (c.sec P)) := rfl

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Cot3 =====
section

/-!
# S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula

* `degD_con`: if `Σ_{Q | P} e_Q deg Q = n deg P` for every `P`, then `deg (con D) = n deg D`;
* **`riemannHurwitz_data`**: `2 g_L - 2 ℓ_L(0) = n (2 g_K - 2 ℓ_K(0)) + deg d`.
-/

set_option autoImplicit false

noncomputable section

open WithZero RamanujanPetersson.RR

namespace RamanujanPetersson.GOS

variable {Fq K L ιK ιL : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
  [Algebra K L]

namespace Cotrace

variable {dK : Data Fq K ιK} {dL : Data Fq L ιL} (c : Cotrace dK dL)

theorem con_zero : c.con 0 = 0 := by
  ext Q; simp [con_apply]

theorem con_add (D E : ιK →₀ ℤ) : c.con (D + E) = c.con D + c.con E := by
  ext Q; simp [con_apply, mul_add]

theorem con_single (P : ιK) (m : ℤ) :
    c.con (Finsupp.single P m) =
      ∑ Q ∈ (c.fib_finite P).toFinset, Finsupp.single Q ((c.e Q : ℤ) * m) := by
  classical
  ext Q'
  rw [con_apply, Finsupp.finsetSum_apply]
  by_cases h : c.pr Q' = P
  · rw [Finset.sum_eq_single Q']
    · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · intro Q _ hQ; rw [Finsupp.single_apply, if_neg hQ]
    · intro hQ'; exact absurd (by simpa using h) hQ'
  · rw [Finsupp.single_apply, if_neg (Ne.symm h), mul_zero, Finset.sum_eq_zero]
    intro Q hQ
    have hQ : c.pr Q = P := by simpa using hQ
    rw [Finsupp.single_apply, if_neg]
    rintro rfl; exact h hQ

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Gal =====
section

/-!
# S4-GOS-B, part Gal: the charts of a Galois extension of function fields

For function fields `K → L` over `Fq` and a finite group `G` with `IsGaloisGroup G K L`: the action of `G` on
the charts `Rfin Fq L`, `Rinf Fq L`, and `IsGaloisGroup G (Rfin Fq K) (Rfin Fq L)`, `IsGaloisGroup G (Rinf Fq K) (Rinf Fq L)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Oinf)
open RamanujanPetersson.CupDuality

section Gal

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]

include K in
theorem smulCommClass_oinf_gal : SMulCommClass G (Oinf Fq) L :=
  ⟨fun g p x => by
    rw [← algebraMap_smul K p x, ← algebraMap_smul K p (g • x), smul_comm]⟩

end Gal

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Swan_AS =====
section

/-!
# S4-Swan (K2), part 11: Artin-Schreier elements have one ramification jump

`LocData.ramFn_i_of_as`: if `σ y = y + c` with `v c = 0`, `v y = -N` (`N ≥ 1`), and `x y^b` is a uniformizer
for some `σ`-fixed `x` and some `b` with `v b = 0` (`p ∤ b`), then `i(σ) = N + 1` (the `L_ψ(f)` computation at
`∞`, `N = deg f`). `RamFn.ConstI R N` (every `σ ≠ 1` has `i σ = N + 1`) gives `G_u = G` for `u ≤ N`,
`G_{N+1} = 1`, `φ(m) = m` for `m ≤ N`, `G^v = G` exactly for `v ≤ N`, `Sw(ρ) = N codim V^G`, and every character
nontrivial on `G` has all breaks `N` (`ConstI.chiAllBrk`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Swan

noncomputable section

section Val

end Val

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

/-- **Artin-Schreier jump**: `σ y = y + c`, `v c = 0`, `v y = -N`, `x y^b` a uniformizer with `σ x = x` and
`v b = 0` give `i(σ) = N + 1`. -/
theorem ramFn_i_of_as {σ : G} {x y c : L} {N b : ℕ} (hN : 1 ≤ N) (hx : σ • x = x) (hy : σ • y = y + c)
    (hc : D.v c = 0) (hyv : D.v y = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hb : D.v (b : L) = 0)
    (hϖ : D.v (x * y ^ b) = 1) : D.ramFn.i σ = (N + 1 : ℕ) := by
  have hy0 : y ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hyv; exact WithTop.top_ne_coe hyv
  set u := c * y⁻¹ with hu
  have huv : D.v u = ((N : ℤ) : WithTop ℤ) := by
    rw [hu, AddValuation.map_mul, hc, zero_add, AddValuation.map_inv, hyv,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, neg_neg]
  have hyc : y + c = y * (1 + u) := by
    rw [hu, mul_add, mul_one, ← mul_assoc, mul_comm y c, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  have hσ : σ • (x * y ^ b) - x * y ^ b = (x * y ^ b) * ((1 + u) ^ b - 1) := by
    rw [smul_mul', smul_pow', hx, hy, hyc, mul_pow]; ring
  rw [D.ramFn_i_of_unif hϖ σ, hσ, AddValuation.map_mul, hϖ, v_one_add_pow_sub_one D.v huv hN hb,
    ← WithTop.coe_one, ← WithTop.coe_add, toENat_coe]
  congr 1; omega

end LocData

namespace RamFn

end RamFn

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobAS2 =====
section

/-!
# S4-Swan (K2), part 23: Artin-Schreier covers at `∞`

For a Galois cover `C` whose function field `L` is generated over `Fq(X)` by `y` with `y^q = y - f`,
`deg f = N ≥ 1`, `p ∤ N`, and a place `P` of `L` over `∞`: every `σ` moves `y` by a constant of `Fq`, so
`|G| ≤ q`; the valuation `v_P(y^q) = v_P(f) = -e N` forces `q ∣ e`, hence the inertia group at `P` is all of
`G` (`e = |G| = q`) and `v_P(y) = -N`; with `q m = 1 + N b` the element `π^m y^b` is a uniformizer and
`LocData.ramFn_i_of_as` gives one ramification jump at `N` (`infRamFn_constI_as`). Headlines:
`swanInf_as` (`Sw_∞(ρ) = N · codim V^G`) and `chiAllBrk_as` (a nontrivial character has all breaks `N`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ASVal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable (L : Type) [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]

variable {C Fq L}

/-- Each `σ` moves an Artin-Schreier root by a constant: `σ y = y + c`, `c ∈ Fq`. -/
theorem exists_smul_sub {y : L} {f : RatFunc Fq}
    (hy : y ^ Fintype.card Fq = y - algebraMap (RatFunc Fq) L f) (σ : C.G) :
    ∃ c : Fq, σ • y = y + algebraMap (RatFunc Fq) L (algebraMap Fq (RatFunc Fq) c) := by
  let : Algebra Fq L := ((algebraMap (RatFunc Fq) L).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have hz : (σ • y - y) ^ Fintype.card Fq = σ • y - y := by
    rw [sub_pow_card_Fq Fq, ← smul_pow', hy, smul_sub, smul_algebraMap_K C Fq L σ f]; ring
  obtain ⟨c, hc⟩ := ArtinSchreier.exists_algebraMap_eq_of_pow_card Fq hz
  have hc' : algebraMap (RatFunc Fq) L (algebraMap Fq (RatFunc Fq) c) = σ • y - y := hc
  exact ⟨c, by rw [hc']; ring⟩

end ASVal

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Lefschetz_UnrMax =====
section

/-!
# S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`

* `unram_normalClosure`: the normal closure `M` of `P` is unramified as soon as every automorphism of `K̄` with
  inertial restriction to `M` fixes `P` (conjugates of an inertia element are inertial at translated primes).
* `le_maxUnram_of_unrIn` (D2): for `E ⊆ K_U` finite over `K`, every finite Galois `L'/E` unramified over `A` lies in
  `K_U` (take `N ⊇ E` in `unramSet`, `M` = normal closure of `L' ⊔ N`).
* `mem_maxUnram_iff_of_sub`: `y ∈ maxUnram A E ↔ ι y ∈ maxUnram A K` for any `ι : Ē ≃ₐ[E] K̄` (D1 + D2).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Max

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- The normal closure of `P` is unramified if every automorphism with inertial restriction fixes `P`. -/
theorem unram_normalClosure (P : IntermediateField K (AlgebraicClosure K))
    (hkey : ∀ (Q : Ideal (integralClosure A (IntermediateField.normalClosure K P (AlgebraicClosure K)))), Q.IsPrime →
      ∀ ρ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      AlgEquiv.restrictNormalHom (IntermediateField.normalClosure K P (AlgebraicClosure K)) ρ ∈
        Q.inertia (IntermediateField.normalClosure K P (AlgebraicClosure K) ≃ₐ[K] IntermediateField.normalClosure K P (AlgebraicClosure K)) →
      ∀ x ∈ P, ρ x = x) :
    IsUnramifiedSub A K (IntermediateField.normalClosure K P (AlgebraicClosure K)) := by
  intro Q hQ
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  obtain ⟨σ, hσ⟩ : ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ∀ y : ↥(IntermediateField.normalClosure K P (AlgebraicClosure K)),
      σ (y : AlgebraicClosure K) = ((τ y : IntermediateField.normalClosure K P (AlgebraicClosure K)) : AlgebraicClosure K) :=
    ⟨τ.liftNormal (AlgebraicClosure K), fun y => τ.liftNormal_commutes (AlgebraicClosure K) y⟩
  have hrσ : AlgEquiv.restrictNormalHom (IntermediateField.normalClosure K P (AlgebraicClosure K)) σ = τ := by
    ext y
    rw [AlgEquiv.restrictNormalHom_apply, hσ]
  have key : ∀ φ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ x ∈ P, (φ⁻¹ * σ * φ) x = x := by
    intro φ
    refine hkey (Q.comap (MulSemiringAction.toRingHom _ _
      (AlgEquiv.restrictNormalHom (IntermediateField.normalClosure K P (AlgebraicClosure K)) φ))) (Ideal.IsPrime.comap _) _ ?_
    rw [map_mul, map_mul, map_inv, hrσ]
    exact conj_mem_inertia _ Q hτ
  have hfixM : σ ∈ (IntermediateField.normalClosure K P (AlgebraicClosure K)).fixingSubgroup := by
    rw [IntermediateField.normalClosure_def'', mem_fixingSubgroup_iSup]
    intro φ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
    have h2 : φ ((φ⁻¹ * σ * φ) y) = φ y := congrArg φ (key φ y hy)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
    exact (AlgEquiv.apply_symm_apply φ _).symm.trans h2
  ext y
  rw [AlgEquiv.one_apply, ← hσ]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfixM y y.2

end Max

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ConeComp =====
section

/-!
# S4-Lefschetz, L3a: composition law for the cone Frobenius

Generic (any topological group `G`, normal `Γ`, boundary subgroups `I`, any representation `ρ`):
* `conjMap_comp_eq`, `conjMap_one_eq`: `conjMap x ∘ conjMap y = conjMap (x y)`, `conjMap 1 = id`;
* `frob1_comp`, `frob2_comp`, `frobPC_comp`: the composite of two cone Frobenii is the cone Frobenius of the product,
  with the correcting elements `s ↦ ψ'⁻¹ h_s ψ' · h'_{t s}` of `FrobCong.twistc_comp`;
* `frobPC_pow`: `frobPC(ψ, t, h)^m = frobPC(ψ^m, t^[m], hpow m)` on every term of the perfect complex.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx

section Gen

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M)

theorem conjMap_comp_eq {Δ Δ' Δ'' : Subgroup G} {x y z : G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ')
    (hy : ∀ g ∈ Δ', y⁻¹ * g * y ∈ Δ'') (hz : ∀ g ∈ Δ, z⁻¹ * g * z ∈ Δ'') (hxyz : z = x * y) (c : Z1 ρ Δ'') :
    conjMap ρ x hx (conjMap ρ y hy c) = conjMap ρ z hz c := by
  subst hxyz
  refine Subtype.ext (funext fun g => ?_)
  have e : conjSub y hy (conjSub x hx g) = conjSub (x * y) hz g := Subtype.ext (by
    simp only [conjSub_val]
    group)
  show ρ x (ρ y ((c : Δ'' → M) (conjSub y hy (conjSub x hx g)))) = ρ (x * y) ((c : Δ'' → M) (conjSub (x * y) hz g))
  rw [e, map_mul, Module.End.mul_apply]

theorem conjMap_one_eq {Δ : Subgroup G} {x : G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ) (h1 : x = 1) (c : Z1 ρ Δ) :
    conjMap ρ x hx c = c := by
  subst h1
  refine Subtype.ext (funext fun g => ?_)
  have e : conjSub (1 : G) hx g = g := Subtype.ext (by simp only [conjSub_val]; group)
  show ρ 1 ((c : Δ → M) (conjSub (1 : G) hx g)) = (c : Δ → M) g
  rw [e, map_one, Module.End.one_apply]

variable (Γ : Subgroup G) [Γ.Normal] {S : Type}

/-- The cone Frobenius on `K¹` is `twistc` on the underlying pairs. -/
theorem frob1_val (ψ : G) (t : S → S) (h : S → Γ) (p : Z1 ρ Γ × (S → M)) :
    ((((frob1 ρ Γ ψ t h p).1 : Z1 ρ Γ) : Γ → M), (frob1 ρ Γ ψ t h p).2) =
      twistc ρ Γ ψ t h (((p.1 : Z1 ρ Γ) : Γ → M), p.2) := rfl

end Gen

section Model

end Model

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ZFin1 =====
section

/-!
# S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part

* `HomLC D A`: locally constant homomorphisms `D → A`.
* `z1_eq_of_reps`: a cocycle on `Δ` is determined by its values on `Δ ∩ ker π` and on representatives of `π(Δ)`.
* `finite_Z1_regRep`: `Z¹(Δ, Λ[Gf])` is finite once `Hom_lc(Δ ∩ ker π, Λ)` is (`Λ`, `Gf` finite).
* `finite_Z1_inertia`: from a residue hypothesis (`Ldet`), every `Z¹(Γ ⊓ I_s, Λ[Gf])` is finite.
* `finite_Z1_triv`: `Z¹(Γ, Λ)` (trivial action) is finite once `H¹_c(Γ, {I_s}; Λ)` and all `Z¹(Γ ⊓ I_s, Λ)` are.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx

section Gen

end Gen

section Triv

variable {Λ : Type} [CommRing Λ] [Finite Λ] {G : Type} [Group G] [TopologicalSpace G]

/-- `Z¹(Γ, Λ)` (trivial action) is finite once `H¹_c(Γ, {I_s}; Λ)` and all `Z¹(Γ ⊓ I_s, Λ)` are. -/
theorem finite_Z1_triv {S : Type} [Finite S] (Γ : Subgroup G) (I : S → Subgroup G)
    (hH : Finite (H1c (Representation.trivial Λ G Λ) Γ I))
    (hI : ∀ s, Finite (Z1 (Representation.trivial Λ G Λ) (Γ ⊓ I s))) :
    Finite (Z1 (Representation.trivial Λ G Λ) Γ) := by
  haveI := hI
  let res : Z1 (Representation.trivial Λ G Λ) Γ →+
      ((s : S) → Z1 (Representation.trivial Λ G Λ) (Γ ⊓ I s)) :=
    { toFun := fun c s => ⟨fun g => (c : Γ → Λ) ⟨(g : G), (Subgroup.mem_inf.1 g.2).1⟩,
        ((mem_Z1 _ _ _).1 c.2).1.comp_continuous (continuous_subtype_val.subtype_mk _),
        fun g h => by
          beta_reduce
          exact ((mem_Z1 _ _ _).1 c.2).2 ⟨(g : G), (Subgroup.mem_inf.1 g.2).1⟩ ⟨(h : G), (Subgroup.mem_inf.1 h.2).1⟩⟩
      map_zero' := funext fun s => Subtype.ext (funext fun g => rfl)
      map_add' := fun _ _ => funext fun s => Subtype.ext (funext fun g => rfl) }
  have hker : ∀ c : Z1 (Representation.trivial Λ G Λ) Γ, c ∈ res.ker →
      ∀ s (g : Γ), (g : G) ∈ I s → (c : Γ → Λ) g = 0 := by
    intro c hc s g hg
    exact congrArg (fun f => ((f s : Z1 (Representation.trivial Λ G Λ) (Γ ⊓ I s)) : ↥(Γ ⊓ I s) → Λ)
      ⟨g, Subgroup.mem_inf.2 ⟨g.2, hg⟩⟩) ((AddMonoidHom.mem_ker).1 hc)
  let ψ : res.ker → H1c (Representation.trivial Λ G Λ) Γ I := fun c =>
    Submodule.Quotient.mk ⟨(((c : Z1 (Representation.trivial Λ G Λ) Γ) : Γ → Λ), (0 : S → Λ)),
      (mem_Z1c _ _ _ _).2 ⟨(c : Z1 (Representation.trivial Λ G Λ) Γ).2, fun s g hg => by
        first
          | (dsimp only; rw [hker _ c.2 s g hg]; simp)
          | simp [hker _ c.2 s g hg]⟩⟩
  have hψ : Function.Injective ψ := by
    intro c1 c2 h
    have h' := (Submodule.Quotient.eq _).1 h
    obtain ⟨-, m, hm, -⟩ := (mem_B1c _ _ _ _).1 (Submodule.mem_comap.1 h')
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    have := hm g
    simp only [Submodule.coe_subtype, Submodule.coe_sub, Prod.fst_sub, Pi.sub_apply,
      Representation.trivial_apply, sub_self, sub_eq_zero] at this
    exact this
  have : Finite res.ker := Finite.of_injective ψ hψ
  exact finite_of_ker_range res inferInstance

end Triv

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_CupDuality_KumPicDiv =====
section

/-!
# S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`

CB1 (`CoreB.divisible_Aℓ`) divides only the `l`-primary part. Here:
* `exists_pow_smul_of_torsion` (generic): in an abelian group whose `l`-primary part is `l`-divisible, a torsion element
  of a subgroup `H ⊇ G[l^∞]` is `l^n`-divisible inside `H`;
* `ofBar_mem_fixedBar`, **`torsion_PicBar0`**: `Pic⁰(X̄)` is torsion (each class lies in the finite `Pic⁰(X̄)^(π^m)`);
* **`pic0Bar_divisible`**, **`pic0K_divisible`**: every class of `Pic⁰(X̄)`, resp. of `Pic⁰(F̄ / k̄)`, is `l^n`-divisible.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

section Gen

variable {G : Type*} [AddCommGroup G]

/-- A torsion element of `H ⊇ G[l^∞]` is `l^n`-divisible in `H` when `G[l^∞]` is `l`-divisible. -/
theorem exists_pow_smul_of_torsion {l : ℕ} (hl : l.Prime)
    (hA : ∀ y : AddCommGroup.primaryComponent G l, ∃ z, l • z = y) (H : AddSubgroup G)
    (hle : AddCommGroup.primaryComponent G l ≤ H) {x : G} (hx : x ∈ H) {m : ℕ} (hm : 0 < m)
    (hmx : m • x = 0) (n : ℕ) : ∃ z ∈ H, l ^ n • z = x := by
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' l hl.ne_one
  have hcop : ∀ k : ℕ, Nat.Coprime (l ^ k) b := fun k =>
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hl).2 hb)
  have bez : ∀ k : ℕ, ((l ^ k : ℕ) : ℤ) * Nat.gcdA (l ^ k) b + (b : ℤ) * Nat.gcdB (l ^ k) b = 1 := by
    intro k
    have h := Nat.gcd_eq_gcd_ab (l ^ k) b
    rw [Nat.Coprime.gcd_eq_one (hcop k), Nat.cast_one] at h
    exact h.symm
  have hAB : (((l ^ a : ℕ) : ℤ) * (b : ℤ)) • x = 0 := by
    rw [← Nat.cast_mul, natCast_zsmul]; exact hmx
  set u := Nat.gcdA (l ^ a) b
  set v := Nat.gcdB (l ^ a) b
  have huv : ((l ^ a : ℕ) : ℤ) * u + (b : ℤ) * v = 1 := bez a
  set x1 : G := ((b : ℤ) * v) • x with hx1def
  set x2 : G := (((l ^ a : ℕ) : ℤ) * u) • x with hx2def
  have hsum : x1 + x2 = x := by
    rw [hx1def, hx2def, ← add_smul, add_comm, huv, one_smul]
  have hx1 : x1 ∈ AddCommGroup.primaryComponent G l := by
    refine AddCommGroup.mem_primaryComponent.2 ⟨a, ?_⟩
    rw [hx1def, ← natCast_zsmul, smul_smul,
      show ((l ^ a : ℕ) : ℤ) * ((b : ℤ) * v) = v * (((l ^ a : ℕ) : ℤ) * (b : ℤ)) by ring, ← smul_smul, hAB,
      smul_zero]
  have hbx2 : (b : ℤ) • x2 = 0 := by
    rw [hx2def, smul_smul,
      show (b : ℤ) * (((l ^ a : ℕ) : ℤ) * u) = u * (((l ^ a : ℕ) : ℤ) * (b : ℤ)) by ring, ← smul_smul, hAB,
      smul_zero]
  obtain ⟨z1, hz1⟩ := CoreB.exists_pow_smul_eq hA n ⟨x1, hx1⟩
  have e1 : l ^ n • (z1 : G) = x1 := by
    have h1 := congrArg (AddSubgroup.subtype (AddCommGroup.primaryComponent G l)) hz1
    rw [map_nsmul] at h1
    exact h1
  set s := Nat.gcdA (l ^ n) b
  set t := Nat.gcdB (l ^ n) b
  have hst : ((l ^ n : ℕ) : ℤ) * s + (b : ℤ) * t = 1 := bez n
  have hx2 : l ^ n • (s • x2) = x2 := by
    rw [← natCast_zsmul, smul_smul, show ((l ^ n : ℕ) : ℤ) * s = 1 - t * (b : ℤ) by linarith, sub_smul, one_smul,
      ← smul_smul, hbx2, smul_zero, sub_zero]
  refine ⟨(z1 : G) + s • x2, H.add_mem (hle z1.2) (H.zsmul_mem (H.zsmul_mem hx _) _), ?_⟩
  rw [smul_add, e1, hx2, hsum]

end Gen

section Pic

end Pic

end RamanujanPetersson.CupDuality


end

-- ===== S4.Def_RP_Lefschetz_PDiv3 =====
section

/-!
# S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`

`Ω = K̄ = AlgebraicClosure K`; `F_n(M) = Fc k' M Ω n`.
* `eBase`: `integralClosure (Rfin Fq K) M ≃+* Rfin k' M` (same elements).
* `restrictScalars_Fc_eq`: `F_n(M) = M ⊔ constLevel K p (e' n)` in `Ω` (`#k' = p ^ e'`); `levEquiv`.
* `eLev`: `Rfin (L_n) (F_n(M)) ≃+* integralClosure (Rfin Fq K) (M ⊔ constLevel K p (e' n))` (same elements).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer

section Gen

theorem coe_ifEquiv {k1 k2 Ω : Type*} [Field k1] [Field k2] [Field Ω] [Algebra k1 Ω] [Algebra k2 Ω]
    (E1 : IntermediateField k1 Ω) (E2 : IntermediateField k2 Ω) (h : ∀ x, x ∈ E1 ↔ x ∈ E2) (x : E1) :
    ((ifEquiv E1 E2 h x : E2) : Ω) = x := rfl

end Gen

section MSetup

end MSetup

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv4 =====
section

/-!
# S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds

`picDivU`: for `K` a function field over `𝔽_q` with full constant field and `l ∤ q`, `CdOne.PicDivU (Rfin Fq K) K p l`:
every divisor `D` on the finite places of a finite `M ⊆ K_U` becomes `l`-divisible up to `div a` at some constant level
`M ⊔ constLevel K p m`. Proof: view `M` as a function field over its constant field `k'` (`PDiv3`), apply
`exists_base_fin_div` (`Pic⁰(X̄_M)` is `l`-divisible, a degree-one place at infinity absorbs the degree) and transport
places and valuations along `eBase`, `eLev`, `levEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section GenA

variable {K : Type} [Field K] (A : Type) [CommRing A] [Algebra A K]

/-- A Dedekind model of `integralClosure A L` (generic instance), via a field isomorphism onto `L`. -/
def eIC (L : IntermediateField K (AlgebraicClosure K)) {R1 L1 : Type*} [CommRing R1] [Field L1] [Algebra R1 L1]
    (S1 : Subalgebra R1 L1) (φ : L1 ≃+* L) (h : ∀ x, x ∈ S1 ↔ IsIntegral A ((φ x : L) : AlgebraicClosure K)) :
    S1 ≃+* IC A L :=
  subalgEquiv S1 (integralClosure A L) φ fun x => (h x).trans (isIntegral_IC_iff A L (φ x)).symm

end GenA

section PicU

end PicU

section PicU2

end PicU2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_WILD =====
section

/-!
# S4-GOS-C, part WILD: wild ramification groups are `p`-groups

For local data `D` (valuation `v`, uniformizer `ϖ`, `G` acting with trivial residue action) on a field `L` of
characteristic `p`: if `i(σ) = k + 1 ≥ 2` then `σ^n ϖ - ϖ ≡ n (σ ϖ - ϖ)` modulo valuation `k + 2`, so `p ∣ orderOf σ`
(**`dvd_orderOf_of_mem_lower`**); hence **`not_dvd_card_lower`**: `l ∤ |G_u|` for `u ≥ 1` and primes `l ≠ p`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

open Swan

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

variable {σ : G} {k : ℕ} (hσ : ((k + 1 : ℕ) : WithTop ℤ) ≤ D.v (σ • D.ϖ - D.ϖ))
include hσ

theorem v_smul_sub_ge {x : L} {m : ℕ} (hx : (m : WithTop ℤ) ≤ D.v x) :
    ((m + k : ℕ) : WithTop ℤ) ≤ D.v (σ • x - x) := by
  set y := x * (D.ϖ ^ m)⁻¹ with hy
  have hy0 : 0 ≤ D.v y := D.nonneg_shift hx
  have hxy : x = y * D.ϖ ^ m := by rw [hy, inv_mul_cancel_right₀ (pow_ne_zero _ D.ϖ_ne_zero)]
  have hdec : σ • x - x = (σ • y - y) * σ • D.ϖ ^ m + y * (σ • D.ϖ ^ m - D.ϖ ^ m) := by
    rw [hxy, smul_mul']; ring
  rw [hdec]
  apply AddValuation.map_le_add
  · rw [AddValuation.map_mul, D.v_smul, AddValuation.map_pow, D.v_ϖ, nsmul_one,
      show ((m + k : ℕ) : WithTop ℤ) = ((k : ℕ) : WithTop ℤ) + (m : WithTop ℤ) by rw [← Nat.cast_add, add_comm]]
    refine add_le_add (le_trans ?_ (hσ.trans (D.lb_bot D.v_ϖ σ hy0))) le_rfl
    exact_mod_cast Nat.le_succ k
  · rw [AddValuation.map_mul]
    calc ((m + k : ℕ) : WithTop ℤ) = 0 + ((m + k : ℕ) : WithTop ℤ) := (zero_add _).symm
      _ ≤ _ := add_le_add hy0 (v_smul_pow_sub D hσ m)

theorem v_pow_smul_sub (hk : 1 ≤ k) : ∀ n : ℕ, ((k + 1 : ℕ) : WithTop ℤ) ≤ D.v (σ ^ n • D.ϖ - D.ϖ) ∧
    ((k + 2 : ℕ) : WithTop ℤ) ≤ D.v (σ ^ n • D.ϖ - D.ϖ - (n : L) * (σ • D.ϖ - D.ϖ))
  | 0 => by
    simp only [pow_zero, one_smul, sub_self, Nat.cast_zero, zero_mul, AddValuation.map_zero]
    exact ⟨le_top, le_top⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := v_pow_smul_sub hk n
    have h3 := v_smul_sub_ge D hσ h1
    have h3' : ((k + 2 : ℕ) : WithTop ℤ) ≤ D.v (σ • (σ ^ n • D.ϖ - D.ϖ) - (σ ^ n • D.ϖ - D.ϖ)) :=
      le_trans (by exact_mod_cast (by omega : k + 2 ≤ k + 1 + k)) h3
    have he : σ ^ (n + 1) • D.ϖ - D.ϖ = (σ • D.ϖ - D.ϖ) + (σ ^ n • D.ϖ - D.ϖ) +
        (σ • (σ ^ n • D.ϖ - D.ϖ) - (σ ^ n • D.ϖ - D.ϖ)) := by
      rw [pow_succ', mul_smul, smul_sub]; ring
    refine ⟨?_, ?_⟩
    · rw [he]
      refine AddValuation.map_le_add _ (AddValuation.map_le_add _ hσ h1) (le_trans ?_ h3')
      exact_mod_cast (by omega : k + 1 ≤ k + 2)
    · have he' : σ ^ (n + 1) • D.ϖ - D.ϖ - ((n + 1 : ℕ) : L) * (σ • D.ϖ - D.ϖ) =
          (σ ^ n • D.ϖ - D.ϖ - (n : L) * (σ • D.ϖ - D.ϖ)) +
            (σ • (σ ^ n • D.ϖ - D.ϖ) - (σ ^ n • D.ϖ - D.ϖ)) := by
        rw [he]; push_cast; ring
      rw [he']
      exact AddValuation.map_le_add _ h2 h3'

omit hσ

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_SwB =====
section

/-!
# S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`

S4-GOS-C states K4 with `swanQ` (S4-Swan's ramification function of the inertia local data on the `Rinf` chart,
base ring `Rinf Fq Fq(X)`), S4-Swan's `swanInf_Lpsi` is about `GalCover.swanInf` (inertia local data on
`infChart`, base ring `O_∞`). Both charts are `integralClosure O_∞ Mf`, the valuations and the chosen uniformizers
agree, and the two inertia groups agree; **`swanQ_eq_swanInf`** is the bridge for `coverOf Rfin Fq(X) Mf hM`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.EtPi1Geo

open Places GalCover GOS

/-- The Swan conductor of local data depends only on the inertia subgroup, the valuation and the uniformizer. -/
theorem locData_swan_congr {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] {H₁ H₂ : Subgroup G}
    {f₁ : Fintype H₁} {f₂ : Fintype H₂} (h : H₁ = H₂) (D₁ : Swan.LocData H₁ L) (D₂ : Swan.LocData H₂ L) (hv : D₁.v = D₂.v) (hϖ : D₁.ϖ = D₂.ϖ)
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    D₁.ramFn.swan (ρ.comp H₁.subtype) = D₂.ramFn.swan (ρ.comp H₂.subtype) := by
  subst h
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  obtain ⟨v₁, _, _, ϖ₁, _, _⟩ := D₁
  obtain ⟨v₂, _, _, ϖ₂, _, _⟩ := D₂
  dsimp only at hv hϖ
  subst hv hϖ
  rfl

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_ChA =====
section

/-!
# S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap

`Lx K = K[X][1/X]`. The chart `chartA1'` (coordinate `X = X₀/X₁`, the chart at `∞`) restricted to the overlap is
`Spec` of `algebraMap K[X] → K[X][1/X]`; the chart `chartA1` (coordinate `T = X₁/X₀`) restricted to the overlap is
`Spec` of **`betaA1 : T ↦ 1/X`**. **`chart_square`**: these two maps `Spec K[X][1/X] ⟶ P¹` agree (both are
`Spec (gammaA1) ≫ awayι (X₀X₁)`, Mathlib's `Proj.SpecMap_awayMap_awayι`).
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtCompact

attribute [local instance] MvPolynomial.gradedAlgebra

section ChA

variable (K : Type) [Field K]

theorem gammaA1_mk {d : ℕ} (hf : x01 K ∈ homogeneousSubmodule (Fin 2) K d) (n : ℕ) (a : MvPolynomial (Fin 2) K)
    (ha : a ∈ homogeneousSubmodule (Fin 2) K (n • d)) (v : Lx K)
    (hv : algebraMap (Polynomial K) (Lx K) (dehom' a) =
      algebraMap (Polynomial K) (Lx K) Polynomial.X ^ n * v) :
    gammaA1 K (Away.mk _ hf n a ha) = v := by
  rw [gammaA1, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
  simpa [map_pow, dehom'_X0, dehom'_X1] using hv

end ChA

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1_FunB =====
section

/-!
# S4-EtPi1, O8 (part 2): functoriality of `π₁`

`A → A'`, `K → K'` compatible, `ι : K̄ →ₐ[K] K̄'`.

* `jι : K_U(A) →ₐ[K] K_U(A')` (`map_mem_maxUnram`);
* `pi1Fun ι : π₁(A') →* π₁(A)`, `σ ↦ σ|_{K_U(A)}` (restriction to the normal subextension `jι(K_U(A))`),
  characterized by `jι (pi1Fun ι σ y) = σ (jι y)` (`pi1Fun_apply`, `pi1Fun_eq_iff`);
* `pi1Fun_continuous`; `pi1Fun_mem_pi1geo` (geometric to geometric); `pi1Fun_isFrobLift` (Frobenius lifts to
  Frobenius lifts); `pi1Fun_comp` (composition along `A → A' → A''`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open GalCover CurveCoh

noncomputable section

section FunB

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K]
  [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K'] [Algebra A A'] [Algebra A K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K')

/-- **Functoriality of `π₁`**: `π₁(A') → π₁(A)`. -/
def pi1Fun : Pi1 A' K' →* Pi1 A K :=
  letI : Algebra (maxUnram A K) (maxUnram A' K') := (jι ι).toRingHom.toAlgebra
  haveI : IsScalarTower K (maxUnram A K) (maxUnram A' K') := IsScalarTower.of_algHom (jι ι)
  (AlgEquiv.restrictNormalHom (maxUnram A K)).comp
    (MonoidHom.mk' (fun σ : Pi1 A' K' => σ.restrictScalars K) (fun _ _ => AlgEquiv.ext fun _ => rfl))

end FunB

section Comp

end Comp

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

/-- The identification `F̄ ≃ F̄K`, `FK`-linear for `phiFK`. -/
def iotaK : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure FK :=
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).restrictScalars F

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_CupDuality_VFrobA =====
section

/-!
# S4-CurveDuality, O9b (Route G at `V`) part 5: the Frobenius scalar is a unit, generic form

`H²(K)` of the constant cone is `≅ k` (`h2kEquiv`), so every `k`-linear endomorphism of it is a scalar
(`endo_eq_smul`), and the scalar is a unit when the endomorphism is onto (`isUnit_of_surjective`). Frobenius on
`H²(K)` is onto when `frob2` is, which holds when `τ` is bijective and conjugation by `ψ h_s` maps
`Γ ⊓ I (τ s)` back into `I s` (exact boundary conjugation, `hex`). **`constPair_frob_unit`**: then
`⟨F x, F y⟩ = c ⟨x, y⟩` with `c` a unit, which is all `inR_conj` needs (no twist identity).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open CurveCoh PerfectCx

noncomputable section

section H

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M)

/-- `conjMap x` is onto when `x` also conjugates `Δ'` back into `Δ`. -/
theorem conjMap_conjMap_inv (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ')
    (hx' : ∀ g ∈ Δ', x⁻¹⁻¹ * g * x⁻¹ ∈ Δ) (d : Z1 ρ Δ) : conjMap ρ x hx (conjMap ρ x⁻¹ hx' d) = d := by
  apply Subtype.ext
  funext g
  rw [conjMap_apply, conjMap_apply]
  have e : conjSub x⁻¹ hx' (conjSub x hx g) = g := Subtype.ext (by
    simp only [conjSub_val]
    group)
  rw [e, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

variable (Γ : Subgroup G) [hΓ : Γ.Normal] {S : Type} (I : S → Subgroup G) (ψ : G) (τ : S → S) (h : S → Γ)

/-- `frob2` is onto for exact boundary conjugation and bijective `τ`. -/
theorem frob2_surjective (hI : BdryCompat Γ I ψ τ h) (hτ : Function.Bijective τ)
    (hex : ∀ s (g : G), g ∈ Γ → g ∈ I (τ s) → (ψ * h s) * g * (ψ * h s)⁻¹ ∈ I s) :
    Function.Surjective (frob2 ρ Γ I ψ τ h hI) := by
  intro f
  have hx' : ∀ s, ∀ g ∈ Γ ⊓ I (τ s), (ψ * (h s : G))⁻¹⁻¹ * g * (ψ * (h s : G))⁻¹ ∈ Γ ⊓ I s := by
    intro s g hg
    rw [inv_inv]
    obtain ⟨hgΓ, hgI⟩ := Subgroup.mem_inf.1 hg
    exact Subgroup.mem_inf.2 ⟨hΓ.conj_mem g hgΓ _, hex s g hgΓ hgI⟩
  let gs : (s : S) → Z1 ρ (Γ ⊓ I (τ s)) := fun s => conjMap ρ (ψ * (h s : G))⁻¹ (hx' s) (f s)
  let eτ : S ≃ S := Equiv.ofBijective τ hτ
  let e : (u : S) → Z1 ρ (Γ ⊓ I u) := Equiv.piCongrLeft (fun u => Z1 ρ (Γ ⊓ I u)) eτ gs
  refine ⟨e, funext fun s => ?_⟩
  have he : e (τ s) = gs s := Equiv.piCongrLeft_apply_apply (fun u => Z1 ρ (Γ ⊓ I u)) eτ gs s
  show conjMap ρ (ψ * h s) (bdry_mem Γ I ψ τ h hI s) (e (τ s)) = f s
  rw [he]
  exact conjMap_conjMap_inv ρ _ _ _ (f s)

end H

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_LIFTa =====
section

/-!
# S4-GOS-C, part LIFTa: permutation modules and reduction maps for lifting projective modules

* `leftAct`: `G` acts on `G × ι` by left multiplication on `G` (freely, `leftAct_free`);
* `permRepM`: the permutation representation on `X → M` over `Λ`;
* `red X : (X → Λ) → (X → Λ')` (coefficientwise `algebraMap`): equivariant, onto, kernel `t • _`;
* `pMap σ' b : (G × ι → Λ') → Y'`, `f ↦ ∑ f (h, i) • σ' h (b i)`: equivariant and onto for a basis `b`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

attribute [local instance] leftAct

section Red

end Red

section PMap

variable {Λ' : Type*} [CommRing Λ'] {G : Type*} [Group G] [Fintype G] {Y' : Type*} [AddCommGroup Y']
  [Module Λ' Y'] {ι : Type*} [Fintype ι]

theorem pMap_equivariant (σ' : Representation Λ' G Y') (b : ι → Y') :
    IsEquivariant (permRep Λ' G (G × ι)) σ' (pMap σ' b) := by
  intro g
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply, pMap, Fintype.linearCombination_apply, permRep_apply, map_sum, map_smul]
  refine Fintype.sum_equiv (MulAction.toPerm g⁻¹ : Equiv.Perm (G × ι)) _ _ (fun x => ?_)
  simp only [MulAction.toPerm_apply, leftAct_smul, rep_apply_apply, mul_inv_cancel_left]

end PMap

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_BETA =====
section

/-!
# S4-GOS-C, part BETA: the Brauer trace function `β`

* `isProj_of_card_unit`: `|G|` a unit ⇒ every representation is projective (Higman element `|G|⁻¹ • 1`);
* `isProj_tprod`: `P` projective ⇒ `P ⊗ M` projective;
* `resRep τ`: a `Λ'`-representation viewed as a `Λ`-representation;
* **`IsBeta t l τ β`**: `β g = 0` for `l`-singular `g`; for `l`-regular `g`, `β g` is the trace of `g` on every free
  finite lift of `τ|⟨g⟩` to `Λ` (well defined by C0);
* **`exists_beta`**: such a `β` exists (projective lifts of `τ|⟨g⟩` exist by LIFT, `|⟨g⟩|` a unit in `Λ'`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

section Gen

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module R V]

theorem isProj_of_card_unit {ρ : Representation R G V} (hu : IsUnit (Fintype.card G : R)) : IsProj ρ := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨((u⁻¹ : Rˣ) : R) • LinearMap.id, ?_⟩
  unfold IsHigman
  refine LinearMap.ext fun x => ?_
  have hx : ∀ h : G, ρ h (ρ h⁻¹ x) = x := fun h => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hx, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← hu, Units.mul_inv, one_smul]

end Gen

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {G : Type} [Group G]
  {M : Type} [AddCommGroup M] [Module Λ' M] [Module Λ M] [IsScalarTower Λ Λ' M]

/-- `|⟨g⟩|` is a unit in `Λ'` for `l`-regular `g`, so `τ|⟨g⟩` is projective. -/
theorem isProj_zpowers [Finite G] {l : ℕ} (hl' : ∀ n : ℕ, ¬ l ∣ n → IsUnit (n : Λ')) (τ : Representation Λ' G M)
    (g : G) (hg : ¬ l ∣ orderOf g) [Fintype (Subgroup.zpowers g)] :
    IsProj (τ.comp (Subgroup.zpowers g).subtype) :=
  isProj_of_card_unit (by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]; exact hl' _ hg)

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_GOSI =====
section

/-!
# S4-GOS-C, part GOSI: the integer Grothendieck-Ogg-Shafarevich identity on the concrete cover

`K = RatFunc 𝔽_q`, `G = Gal(M_f/K) ≅ Gf` (via `iotaG`), `τ` a representation of `Gf` on a finite `ℤ/l`-module `M`
(`l ∤ q`). With `χ(τ) = Σ_i (-1)^i dim (PC i ⊗ M)_{Gf}`, `W_Q(j) = G_{Q,j+1}` and `d_{Q,j} = dim M_{ι W_Q(j)}`:
**`gos_int`**: `|Gf| χ(τ) = |G| χ_c(K) dim M - Σ_{Q | ∞} Σ_{j < J} deg Q |W_Q(j)| (dim M - d_{Q,j})` in `ℤ`,
from Brauer's formula at every level `ℤ/l^n` (`brauer_lev`), `chiPC_eq_Phi`, `Φ = Σ_Q Σ_j [· ∈ W_Q(j)] deg Q`,
`Σ Φ = |G| χ_c(K)` and the wild groups being `p`-groups.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Transfer

variable {G Gf : Type*} [Group G] [Group Gf] [Fintype G] {Λ : Type*} [AddCommMonoid Λ]

theorem card_finset_eq_card_map (e : G →* Gf) (he : Function.Injective e) (H : Subgroup G) [Fintype (H.map e)]
    (s : Finset G) (hs : ∀ g, g ∈ s ↔ g ∈ H) : s.card = Fintype.card (H.map e) := by
  rw [Finset.card_eq_sum_ones, Fintype.card_eq_sum_ones]
  exact sum_finset_comp_map e he H s hs (fun _ => 1)

end Transfer

section GOSI

end GOSI

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_Dev =====
section

/-!
# S4-EtOrth, part 15 (COUNT, C7): dévissage of `H¹_c = 0` along `l`-power torsion

`H¹_c` vanishing is ring-free: **`subsingleton_H1c_iff`** (every relative cocycle is a coboundary) and
**`subsingleton_H1c_congr`** (two representations with the same action, over different rings). `toIntRep` views a
representation over `ℤ`, `toZModRep` one over `ℤ/n`. **`dev_subsingleton`**: if `H¹_c(τ ∘ π) = 0` for every
finite `G_f`-module killed by `l`, then also for every finite `G_f`-module `W` with `l^m W = 0` (induction on `m` along
`0 → lW → W → W/lW → 0`, middle exactness `exact_mapH1c`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtOrth

open CurveCoh CupDuality

section Ring

variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [AddCommGroup W]
  (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- `H¹_c = 0` iff every relative cocycle is a relative coboundary. -/
theorem subsingleton_H1c_iff {k : Type} [CommRing k] [Module k W] (ρ : Representation k G W) :
    Subsingleton (H1c ρ Γ I) ↔ ∀ p, p ∈ Z1c ρ Γ I → p ∈ B1c ρ Γ I := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h p.1 p.2⟩

/-- `H¹_c = 0` does not depend on the coefficient ring. -/
theorem subsingleton_H1c_congr {k k' : Type} [CommRing k] [CommRing k'] [Module k W] [Module k' W]
    (ρ : Representation k G W) (ρ' : Representation k' G W) (h : ∀ g x, ρ g x = ρ' g x) :
    Subsingleton (H1c ρ Γ I) ↔ Subsingleton (H1c ρ' Γ I) := by
  rw [subsingleton_H1c_iff, subsingleton_H1c_iff]
  simp only [mem_B1c, mem_Z1c, mem_Z1, h]

/-- `H¹_c = 0` for a representation on a trivial group. -/
theorem subsingleton_H1c_of_subsingleton {k : Type} [CommRing k] [Module k W] [Subsingleton W]
    (ρ : Representation k G W) : Subsingleton (H1c ρ Γ I) := by
  rw [subsingleton_H1c_iff]
  intro p hp
  rw [mem_B1c]
  exact ⟨hp, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

end Ring

section Dev

end Dev

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_Surj =====
section

/-!
# S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula

* `card_eq_mul_of_exact`: `|B| = |A|·|C|` for a short exact sequence `0 → A → B → C → 0` of additive groups;
* `exists_pull_Z1`: cocycles with values in the image of an injective `f` come from the source;
* **`mapH1c_surjective_of_cx1`**: `H¹_c(X) → H¹_c(Q)` is surjective for `0 → M → X → Q → 0` when `H2All` holds for
  `Γ` and `d¹` of the cone of `M` is surjective (`H2K(M) = 0`; snake lemma on the cone);
* `card_h1c_eq_mul`: `|H¹_c(X)| = |H¹_c(M)|·|H¹_c(Q)|` given that surjectivity (`cx1_surjective_of_h2K` feeds it);
* `h1cCongrEquiv`: `H¹_c` does not depend on the coefficient ring (as a set).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtOrth

open CurveCoh PerfectCx CupDuality

noncomputable section

section Ring

variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [AddCommGroup W]
  (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- `H¹_c` does not depend on the coefficient ring: the identity on relative cocycles. -/
def h1cCongrEquiv {k k' : Type} [CommRing k] [CommRing k'] [Module k W] [Module k' W]
    (ρ : Representation k G W) (ρ' : Representation k' G W) (h : ∀ g x, ρ g x = ρ' g x) :
    H1c ρ Γ I ≃ H1c ρ' Γ I :=
  Quotient.congr (Equiv.subtypeEquivRight fun p => by simp only [mem_Z1c, mem_Z1, h]) fun a b => by
    rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Equiv.subtypeEquivRight_apply_coe,
      Submodule.coe_sub, mem_B1c, mem_Z1c, mem_Z1, h]

theorem card_h1c_congr {k k' : Type} [CommRing k] [CommRing k'] [Module k W] [Module k' W]
    (ρ : Representation k G W) (ρ' : Representation k' G W) (h : ∀ g x, ρ g x = ρ' g x) :
    Nat.card (H1c ρ Γ I) = Nat.card (H1c ρ' Γ I) :=
  Nat.card_congr (h1cCongrEquiv Γ I ρ ρ' h)

end Ring

section Pull

end Pull

end

end RamanujanPetersson.EtOrth


end

-- ===== S4.Def_RP_EtOrth_LFib =====
section

/-!
# S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`

`S` over `Spec K`, `F_q ⊆ K`. On `A^1_S = A^1_K ×_K S`:
* `ιOf Fq K gY : F_q →+* Γ(Y, ⊤)` (the `F_q`-structure through `gY : Y ⟶ Spec K`), `ιOf_comp`, `ιOf_A1`;
* `tP` (the coordinate `t`), `liftP g` (`pr^* g`), `linP g h = pr^* g + t · pr^* h`;
* `exists_const_of_field`: a ring map from a field to `Γ(A^1_K, ⊤) = K[T]` takes constant values;
* `fibSec_tP`, `exists_fibSec_liftP`: on the fibre section `fibSec` at a `K`-rational `s`, `t ↦ T` and
  `pr^* g ↦ a` for some `a ∈ K`;
* **`fibLpsiIso`**: `fibSec^* L_psi(g + t·h) ≅ L_psi(a + T·b)` on `A^1_K`;
* **`LpsiLin`** (the `N = 1` case of COUNT, as a proposition): `H^q_c(A^1_K, L_psi(a + T·b)) = 0` for `b ≠ 0`
  and `q ≤ 1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.C2 Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K]

variable {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

variable (s : GeomPt S) [IsIso (s.pt ≫ gS)]

theorem fibSec_tP : (fibSec K gS s).appTop.hom (tP K gS) = γA K[X] X := by
  rw [tP, ← appTop_comp_apply, fibSec_fst]
  rfl

omit [Fintype Fq] in
theorem fibSec_ιP : (fibSec K gS s).appTop.hom.comp (ιP Fq K gS) = ιA Fq K[X] := by
  rw [ιOf_comp, ← pullback.condition, ← Category.assoc, fibSec_fst, Category.id_comp, ιOf_A1]

variable (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **`L_psi(g + t·h)` on the fibre**: `fibSec^* L_psi(g + t·h) ≅ L_psi(a + T·b)`. -/
def fibLpsiIso (g h : Γ(S, ⊤)) (a b : K)
    (ha : (fibSec K gS s).appTop.hom (liftP K gS g) = γA K[X] (C a))
    (hb : (fibSec K gS s).appTop.hom (liftP K gS h) = γA K[X] (C b)) :
    (pull (fibSec K gS s) Λ).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g h)) ≅
      Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a + X * C b)) :=
  pullLpsiIso Fq Λ ψ (fibSec K gS s) _ _ ≪≫
    lpsiCongr Fq Λ ψ (fibSec_ιP Fq K gS s) (by
      rw [linP, map_add, map_mul, ha, hb, fibSec_tP, map_add, map_mul])

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineBC =====
section

/-!
# S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`

* `bcbcIso`: the iterated base change `(c ×_B S) ×_S Y` and `c ×_B Y` are isomorphic compactification data;
* **`lineBcIso`**: for a family `F` on `A¹_T × S` and a line `g : A¹_s ⟶ S` over `K`,
  `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)` (S4-EtPBC-C3 `bcIsoBC` + `cptTr` along `bcbcIso`);
* `hcIsoOfIso`: `H^n_c` along an isomorphism of sheaves;
* **`fovLine_bc`**: `H⁰_c(A¹_s, g^* R¹ pr_! F) = 0` whenever `(1 × g)^* F ≅ L_ψ(P(T) + s·l(T)) ⊗ pr_T^* M`
  (FOV-LINE for `lineSh`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

universe u

section BcBc

variable {X B S Y : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : S ⟶ B) (φ : Y ⟶ S) {h : Y ⟶ B}
  (hφ : φ ≫ g = h)

set_option backward.isDefEq.respectTransparency false in
/-- **Iterated base change**: `(c ×_B S) ×_S Y ≅ c ×_B Y` along `φ ≫ g = h`. -/
def bcbcIso : CptIso ((c.baseChange g).baseChange φ) (c.baseChange h) where
  eX := pullbackLeftPullbackSndIso f g φ ≪≫ pullback.congrHom rfl hφ
  eB := Iso.refl Y
  eZ := pullback.congrHom (bc_i_fbar c g) rfl ≪≫ pullbackLeftPullbackSndIso (c.i ≫ c.fbar) g φ ≪≫
    pullback.congrHom rfl hφ
  eP := pullbackLeftPullbackSndIso c.fbar g φ ≪≫ pullback.congrHom rfl hφ
  hj := by
    dsimp only [Cpt.baseChange]
    ext <;> simp [pullback.congrHom_hom]
  hi := by
    dsimp only [Cpt.baseChange]
    ext <;> simp [pullback.congrHom_hom]
  hf := by
    dsimp only [Cpt.baseChange]
    simp [pullback.congrHom_hom]

end BcBc

section Line

end Line

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineFam =====
section

/-!
# S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`

* `liftT Q` (the function `Q(T)` on `A¹_T × S`), `famSh Fn M := L_ψ(Fn) ⊗ pr_T^* M`;
* `lineMap_fst`, `lineMap_snd`, `lineMap_ι`: `1 × g` on coordinates;
* **`lineFamIso`**: `(1 × g)^* famSh Fn M ≅ lineSh P l M` when `(1 × g)^* Fn = P(T) + s·l(T)`;
* **`fovLine_fam`**: `H⁰_c(A¹_s, g^* R¹ pr_! famSh Fn M) = 0` under that hypothesis;
* `famFn P₀ Q₁ Q₂ z₁ z₂ := P₀(T) + z₁·Q₁(T) + z₂·Q₂(T)` and **`fovLine_famFn`**: the line hypothesis for every line
  `g` with `g^* z_i = a_i + s·b_i` (instances (a), (b) take `P₀ = T^N`, `Q₁ = T`, `Q₂ = T^2` or `T^3`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtLpsi

section Coord

variable (K : Type) [Field K] [IsAlgClosed K] {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (hg : g ≫ gS = A1.toSpecK K)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem lineMap_fst : lineMap K gS g hg ≫ pullback.fst (A1.toSpecK K) gS =
    pullback.fst (A1.toSpecK K) (A1.toSpecK K) := by
  simp [lineMap]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem lineMap_snd : lineMap K gS g hg ≫ pullback.snd (A1.toSpecK K) gS =
    pullback.snd (A1.toSpecK K) (A1.toSpecK K) ≫ g := by
  simp [lineMap]

end Coord

section Swap

end Swap

section Fam

end Fam

section Line

end Line

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_Lisse2D_Fam =====
section

/-!
# S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise

* `isLisse_famSh`; **`isZero_rshriek_zero_fam`**: `R^0 pr_! famSh = 0` (fibrewise S4-EtPD2-A `H^0_c` of a lisse
  sheaf on `A^1`); **`isZero_rshriek_fam_add_three`**: `R^(q+3) pr_! famSh = 0`;
* `fibSec_liftT`, **`fibSec_famFn`**: on the fibre at a `K`-rational `s`, `P₀ + z₁·Q₁ + z₂·Q₂ ↦ P₀ + a·Q₁ + b·Q₂`;
* **`fibFamIso`**: `fibSec^* (L_ψ(Fn) ⊗ pr_T^* Λ) ≅ L_ψ(f)` when `fibSec^* Fn = f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.EtMV

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

section Fib

variable (s : GeomPt S) [IsIso (s.pt ≫ gS)]

omit [IsAlgClosed K] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
theorem fibSec_liftT (Q : K[X]) : (fibSec K gS s).appTop.hom (liftT K gS Q) = γA K[X] Q := by
  rw [liftT, ← appTop_comp_apply, fibSec_fst]
  rfl

omit [IsAlgClosed K] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
/-- On the fibre at `s`: `P₀ + z₁·Q₁ + z₂·Q₂ ↦ P₀ + a·Q₁ + b·Q₂` with `a = z₁(s)`, `b = z₂(s)`. -/
theorem fibSec_famFn (P₀ Q₁ Q₂ : K[X]) (z₁ z₂ : Γ(S, ⊤)) (a b : K)
    (ha : (fibSec K gS s).appTop.hom (liftP K gS z₁) = γA K[X] (C a))
    (hb : (fibSec K gS s).appTop.hom (liftP K gS z₂) = γA K[X] (C b)) :
    (fibSec K gS s).appTop.hom (famFn K gS P₀ Q₁ Q₂ z₁ z₂) = γA K[X] (P₀ + C a * Q₁ + C b * Q₂) := by
  simp only [famFn, map_add, map_mul, ha, hb, fibSec_liftT]

omit [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
/-- **The fibre of the family sheaf**: `fibSec^* (L_ψ(Fn) ⊗ pr_T^* Λ) ≅ L_ψ(f)` when `fibSec^* Fn = f`. -/
def fibFamIso (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (f : K[X])
    (hFn : (fibSec K gS s).appTop.hom Fn = γA K[X] f) :
    (pull (fibSec K gS s) Λ).obj (famSh Fq K Λ ψ gS Fn (unitSh Λ (A1 K))) ≅
      Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f) :=
  pullTensIsoGen Λ (fibSec K gS s) _ _ ≪≫
    tensorIso (pullLpsiIso Fq Λ ψ (fibSec K gS s) (ιP Fq K gS) Fn ≪≫
        lpsiCongr Fq Λ ψ (fibSec_ιP Fq K gS s) hFn)
      ((pull (fibSec K gS s) Λ).mapIso (pullUnit Λ (pullback.fst (A1.toSpecK K) gS)).symm ≪≫
        (pullUnit Λ (fibSec K gS s)).symm) ≪≫
    ρ_ _

end Fib

end RamanujanPetersson.Lisse2D

end

end


