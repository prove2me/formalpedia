-- Prove2me | Definitions.hex_7a.hex_66.Def_RPLib_FX_Lisse2D_028
-- name    : RPLib_FX_Lisse2D_028
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:03:48.255048+00:00
-- url     : https://prove2.me/theorems/7a665f57-fef5-550d-96a9-14924af94a79
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 028
-- statement:
--   File 028 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
--   * `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
--   * `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
--   * `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
--   * `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
--   * `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacComplete_PicT`: The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)
--   * `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
--   * `S4.Def_RP_JacDivisors_J`: S4-JacDivisors J (O12b: algebraic Hartogs at points with factorial stalks)
--   * `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
--   * `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
--   * `S4.Def_RP_IntersectB_Add_Ring`: S4-IntersectB, file Add_Ring: the chart step of additivity (L33, B3 core)
--   * `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
--   * `S4.Def_RP_JacDivisors_C`: S4-JacDivisors C (O2 and helpers for Serre's hard direction)
--   * `S4.Def_RP_IntersectB_Prime`: S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)
--   * `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
--   * `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
--   * `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
--   * `S4.Def_RP_IntersectC_Len`: S4-IntersectC, file Len: length under a finite flat endomorphism (L35, O2)
--   * `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
--   * `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
--   * `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
--   * `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_Sep`: S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity
--   * `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
--   * `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
--   * `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
--   * `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
--   * `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
--   * `S4.Def_RP_ThetaCube_GrC`: S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_ArtinSchreier_Field`: S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
--   * `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
--   * `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
--   * `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
--   * `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
--   * `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
--   * `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
--   * `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
--   * `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
--   * `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
--   * `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
--   * `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
--   * `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
--   * `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
--   * `S4.Def_RP_Lefschetz_BlockCone1`: S4-Lefschetz, L3e1a: the block decomposition of the perfect complex
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--   * `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
--   * `S4.Def_RP_Lefschetz_ConeComp`: S4-Lefschetz, L3a: composition law for the cone Frobenius
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
--   * `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
--   * `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
--   * `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
--   * `S4.Def_RP_GOS_C_WILD`: S4-GOS-C, part WILD: wild ramification groups are `p`-groups
--   * `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
--   * `S4.Def_RP_GOS_B_Bij`: S4-GOS-B, part Bij: the Frobenius of the perfect complex is bijective
--   * `S4.Def_RP_LisseDuality_Exact`: S4-CurveDuality O7b: exactness of `H¹_c` and `H¹` in the coefficients, and the dévissage chase
--   * `S4.Def_RP_EtOrth_FreeA`: S4-EtOrth, part 23 (COUNT, freeness): a counting criterion for freeness over a finite local ring
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_86.hex_68.Def_RPLib_FX_Lisse2D_023
import Definitions.hex_56.hex_73.Def_RPLib_FX_Lisse2D_024

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 028

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
* `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
* `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
* `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
* `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
* `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacComplete_PicT`: The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)
* `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
* `S4.Def_RP_JacDivisors_J`: S4-JacDivisors J (O12b: algebraic Hartogs at points with factorial stalks)
* `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
* `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
* `S4.Def_RP_IntersectB_Add_Ring`: S4-IntersectB, file Add_Ring: the chart step of additivity (L33, B3 core)
* `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
* `S4.Def_RP_JacDivisors_C`: S4-JacDivisors C (O2 and helpers for Serre's hard direction)
* `S4.Def_RP_IntersectB_Prime`: S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)
* `S4.Def_RP_IntersectB_Form`: S4-IntersectB, file Form: intersection numbers of prime-divisor products (O7, part 1)
* `S4.Def_RP_ThetaCube_Pull`: S4-ThetaCube, T7a: the ideal sheaf of a pulled-back effective divisor
* `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
* `S4.Def_RP_IntersectC_Len`: S4-IntersectC, file Len: length under a finite flat endomorphism (L35, O2)
* `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
* `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
* `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
* `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_Sep`: S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity
* `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
* `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
* `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
* `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
* `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
* `S4.Def_RP_ThetaCube_GrC`: S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_ArtinSchreier_Field`: S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
* `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
* `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
* `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
* `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
* `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
* `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
* `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
* `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
* `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
* `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
* `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
* `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
* `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
* `S4.Def_RP_Lefschetz_BlockCone1`: S4-Lefschetz, L3e1a: the block decomposition of the perfect complex
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
* `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
* `S4.Def_RP_Lefschetz_ConeComp`: S4-Lefschetz, L3a: composition law for the cone Frobenius
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
* `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
* `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
* `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
* `S4.Def_RP_GOS_C_WILD`: S4-GOS-C, part WILD: wild ramification groups are `p`-groups
* `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
* `S4.Def_RP_GOS_B_Bij`: S4-GOS-B, part Bij: the Frobenius of the perfect complex is bijective
* `S4.Def_RP_LisseDuality_Exact`: S4-CurveDuality O7b: exactness of `H¹_c` and `H¹` in the coefficients, and the dévissage chase
* `S4.Def_RP_EtOrth_FreeA`: S4-EtOrth, part 23 (COUNT, freeness): a counting criterion for freeness over a finite local ring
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

/-- The uniformizer `1/x` of `Oinf`. -/
def piInf : Oinf Fq := ⟨1 / RatFunc.X, by
  rw [mem_Oinf_iff, RatFunc.inftyValuation.X_inv, ← WithZero.exp_zero, WithZero.exp_le_exp]
  norm_num⟩

@[simp] theorem coe_piInf : ((piInf Fq : Oinf Fq) : RatFunc Fq) = 1 / RatFunc.X := rfl

theorem intDegree_div_polys {p d : Fq[X]} (hp : p ≠ 0) (hd : d ≠ 0) :
    RatFunc.intDegree (algebraMap Fq[X] (RatFunc Fq) p / algebraMap Fq[X] (RatFunc Fq) d) =
      (p.natDegree : ℤ) - d.natDegree := by
  have hp' : algebraMap Fq[X] (RatFunc Fq) p ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr hp
  have hd' : (algebraMap Fq[X] (RatFunc Fq) d)⁻¹ ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr hd
  rw [div_eq_mul_inv, RatFunc.intDegree_mul hp' hd', RatFunc.intDegree_inv,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, sub_eq_add_neg]

theorem mem_span_piInf_iff (z : Oinf Fq) :
    z ∈ Ideal.span {piInf Fq} ↔ (z : RatFunc Fq) = 0 ∨ RatFunc.intDegree (z : RatFunc Fq) < 0 := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨w, rfl⟩
    by_cases hw : (w : RatFunc Fq) = 0
    · left; simp [hw]
    · right
      have hw' := (mem_Oinf_iff' Fq hw).mp w.2
      simp only [MulMemClass.coe_mul, coe_piInf]
      rw [RatFunc.intDegree_mul hw (by simpa using X_ne_zero' Fq), one_div, RatFunc.intDegree_inv,
        RatFunc.intDegree_X]
      omega
  · rintro (h | h)
    · exact ⟨0, by ext; simp [h]⟩
    · have hz : (z : RatFunc Fq) ≠ 0 := fun h0 => by simp [h0] at h
      have hzX : (z : RatFunc Fq) * RatFunc.X ∈ Oinf Fq := by
        rw [mem_Oinf_iff' Fq (mul_ne_zero hz (X_ne_zero' Fq)),
          RatFunc.intDegree_mul hz (X_ne_zero' Fq), RatFunc.intDegree_X]
        omega
      refine ⟨⟨_, hzX⟩, ?_⟩
      ext
      simp only [MulMemClass.coe_mul, coe_piInf]
      field_simp [X_ne_zero' Fq]

theorem piInf_ne_zero : piInf Fq ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [X_ne_zero' Fq] at this

variable [Fintype Fq]

/-- The order at infinity of a nonzero element of `Oinf` is `-intDegree`. -/
theorem span_eq_pow {y : Oinf Fq} (hy : y ≠ 0) :
    Ideal.span {y} = Ideal.span {piInf Fq} ^ (-(y : RatFunc Fq).intDegree).toNat := by
  set n := (-(y : RatFunc Fq).intDegree).toNat
  have hy' : (y : RatFunc Fq) ≠ 0 := fun h => hy (Subtype.ext h)
  have hdeg := (mem_Oinf_iff' Fq hy').mp y.2
  have hn : (n : ℤ) = -(y : RatFunc Fq).intDegree := Int.toNat_of_nonneg (by omega)
  have hXn : (RatFunc.X ^ n : RatFunc Fq).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]
  have hu0 : (y : RatFunc Fq) * RatFunc.X ^ n ≠ 0 := mul_ne_zero hy' (pow_ne_zero _ (X_ne_zero' Fq))
  have hudeg : ((y : RatFunc Fq) * RatFunc.X ^ n).intDegree = 0 := by
    rw [RatFunc.intDegree_mul hy' (pow_ne_zero _ (X_ne_zero' Fq)), hXn]
    omega
  have hu : (y : RatFunc Fq) * RatFunc.X ^ n ∈ Oinf Fq := (mem_Oinf_iff' Fq hu0).mpr hudeg.le
  have hui : ((y : RatFunc Fq) * RatFunc.X ^ n)⁻¹ ∈ Oinf Fq :=
    (mem_Oinf_iff' Fq (inv_ne_zero hu0)).mpr (by rw [RatFunc.intDegree_inv, hudeg]; simp)
  let u : Oinf Fq := ⟨_, hu⟩
  have h1 : u * ⟨_, hui⟩ = 1 := by
    ext
    show ((y : RatFunc Fq) * RatFunc.X ^ n) * ((y : RatFunc Fq) * RatFunc.X ^ n)⁻¹ = 1
    exact mul_inv_cancel₀ hu0
  have hunit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  have hyu : y = u * piInf Fq ^ n := by
    ext
    simp only [u, MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_piInf]
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (X_ne_zero' Fq)), mul_one]
  rw [hyu, Ideal.span_singleton_pow, Ideal.span_singleton_mul_left_unit hunit]

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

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

theorem bdryToH1c_surjective (hpar : H1par ρ Γ I = ⊥) : Function.Surjective (bdryToH1c ρ Γ I) := by
  intro x
  have hx : h1cToH1 ρ Γ I x = 0 := by
    have h : h1cToH1 ρ Γ I x ∈ H1par ρ Γ I := range_h1cToH1 ρ Γ I ▸ LinearMap.mem_range_self _ x
    rw [hpar] at h
    exact (Submodule.mem_bot k).1 h
  exact (exact_bdryToH1c_h1cToH1 ρ Γ I x).1 hx

/-! ## Constant coefficients -/

section Constant

end Constant

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_CurveCoh_Curve =====
section

/-!
# S4-CurveCoh, part 7: the curve instance

`U = Spec A` with function field `K` (for the project's curves `K = 𝔽_q(X)`), `π₁(U) = Gal(K_U/K)`
(`Pi1 A K`, S4-GalCover, Krull topology, compact).

* Constants: `IsConst q x` (`x ∈ 𝔽_{qⁿ}` for some `n ≥ 1`); the geometric fundamental group
  `pi1geo A K q = π₁(U ⊗ 𝔽̄_q)`, the automorphisms fixing every constant: closed (`pi1geo_isClosed`), normal,
  compact (`pi1geo_compactSpace`, used by the colimit description `curveH1_exists_finite_level`).
* Frobenius lifts `IsFrobLift A K q φ` (`φ x = x^q` on constants): two lifts differ by `π₁^geo`
  (`IsFrobLift.inv_mul_mem`). The EXISTENCE of a lift (the constant-field extensions are unramified, so lie in `K_U`)
  is not proved here: every statement takes the lift `φ` as an argument (supplied by S4-Kummer / CP4a).
* Boundary: for a chart ring `R0` with fraction field `K` (for `∞`: `R0 = O_∞`, S3-Places `Places.Oinf`), the
  pro-chart `proChart A K R0 = integralClosure R0 K_U` with its `π₁(U)`-action; `BdryData` chooses representatives
  `P s` of the `π₁^geo`-orbits of the boundary points (a `π₁(U)`-stable predicate `B`, for `∞` the nonzero primes);
  `I s = BdryData.inertia s` is the inertia group (review R5). `conj_mem_inertia_smul`: inertia is transported by
  conjugation, so every `ψ` permutes the boundary (`BdryData.exists_compat`, giving the data of `frobH1c`).
  Two boundary families (e.g. `∞` and finite removed points) combine with `bdryCompat_sum`.
* Curve cohomology (any commutative coefficient ring `Λ`, review R19): `curveH0/H1/H1c/H1par/H2c` and the
  GEOMETRIC Frobenius `geomFrobH0/H1/H1c/Bdry/H2c` (`F = T_{φ⁻¹}`, `q` on `H²_c`), the exact sequence `curve_les`,
  Frobenius compatibility `geomFrob_les`.
* Lisse coefficients `IsLisse ρ` (open kernel): they factor through a finite Galois etale cover
  (`IsLisse.exists_cover`, via S4-GalCover `exists_cover_of_isOpen`).
* Sanity: `curveH0_trivialEquiv` (`H⁰(Λ) = Λ`, e.g. `Λ = ℤ/lⁿ`), `curveH2c_trivialEquiv` with
  `geomFrobH2c_trivial` (`F = q` on `H²_c(Λ) = Λ(-1)`), `finrank_curveH1c_trivial` (rank of `H¹_c(Λ)` is
  `#boundary - 1` when `H¹_par = 0`, e.g. on `U_j` where S4-Kummer gives `Pic(Ū_j) = 0`).
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

/-! ## Constants and the geometric fundamental group -/

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

theorem pi1geo_isClosed : IsClosed (pi1geo A K q : Set (Pi1 A K)) := by
  have h : (pi1geo A K q : Set (Pi1 A K)) =
      ⋂ (x : maxUnram A K) (_ : IsConst q x), (fixElt A K x : Set (Pi1 A K)) := by
    ext σ
    simp only [Set.mem_iInter, SetLike.mem_coe]
    rfl
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => Subgroup.isClosed_of_isOpen _ (fixElt_isOpen A K x)

/-! ## Boundary points and their inertia -/

section Boundary

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

/-! ## Lisse coefficients -/

end Cohomology

/-! ## Sanity checks for the constant sheaf -/

section Sanity

end Sanity

end Geo

/-! ## The boundary at infinity (S3-Places) -/

section Infinity

end Infinity

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S3.SB_ClosA =====
section

/-!
# S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension

`K = RatFunc Fq`. `GalE0 Fq F` is the splitting field of the minimal polynomial of a primitive element of `F / K`;
`GalE Fq F n` is the splitting field over `GalE0` of `X ^ (q ^ (n+1)) - X`. Both carry the function-field instance
list; `GalE Fq F n` is Galois over `K` and `closureEmb Fq F n : F →ₐ[K] GalE Fq F n`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

section Closure

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (n : ℕ)

instance : IsScalarTower (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n) := inferInstance

instance : FunctionField Fq (GalE Fq F n) :=
  Module.Finite.trans (GalE0 Fq F) (GalE Fq F n)

theorem charP_ringChar (R : Type*) [Field R] [Algebra Fq R] : CharP R (ringChar Fq) :=
  charP_of_injective_algebraMap (algebraMap Fq R).injective (ringChar Fq)

theorem ringChar_dvd_card_pow : ringChar Fq ∣ Fintype.card Fq ^ (n + 1) :=
  Dvd.dvd.mul_left ((CharP.cast_eq_zero_iff Fq (ringChar Fq) _).mp (FiniteField.cast_card_eq_zero Fq)) _

theorem one_lt_card_pow : 1 < Fintype.card Fq ^ (n + 1) :=
  Nat.one_lt_pow (Nat.succ_ne_zero n) Fintype.one_lt_card

theorem frobPoly_separable (R : Type*) [Field R] [Algebra Fq R] [Algebra (RatFunc Fq) R] :
    ((frobPoly Fq n).map (algebraMap (RatFunc Fq) R)).Separable := by
  haveI := charP_ringChar Fq R
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
  exact galois_poly_separable (ringChar Fq) _ (ringChar_dvd_card_pow Fq n)

end Closure

end RamanujanPetersson.ZetaSB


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

/-! ### (b) Growth -/

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

/-- **(d)** for a multiset along `m = d * N`: `O(R ^ m)` power sums force every element to have
modulus at most `R`. -/
theorem multiset_norm_le_of_powerSum_isBigO_ap (A : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R) {d : ℕ}
    (hd : 0 < d)
    (h : (fun N : ℕ => (A.map (· ^ (d * N))).sum) =O[atTop] (fun N : ℕ => R ^ (d * N))) :
    ∀ x ∈ A, ‖x‖ ≤ R := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have h' : (fun N : ℕ => ∑ z ∈ A.toFinset, ((A.count z : ℝ) : ℂ) * z ^ (d * N)) =O[atTop]
      (fun N : ℕ => R ^ (d * N)) :=
    h.congr_left fun N => by rw [powerSum_eq_sum_count]; simp only [Complex.ofReal_natCast]
  have h0 : (A.count x : ℝ) = 0 := coeff_eq_zero_of_nonneg_ap A.toFinset (fun z => (A.count z : ℝ))
    hR hd (fun _ _ _ => Nat.cast_nonneg _) h' x (Multiset.mem_toFinset.2 hx) hlt
  have : A.count x = 0 := by exact_mod_cast h0
  exact (Multiset.count_eq_zero.1 this) hx

/-! ### Sanity checks -/

end RamanujanPetersson.ExpSum


end

-- ===== S4.Def_RP_PicDescent_C1 =====
section

/-!
# S4-PicDescent, part C1: the rings of a constant field extension are tensor products

For a constant field extension `F' / L` of `F / Fq` in the coordinates of `RR.IsConstExt`, the rings
of places are `Rfin L F' ≃ L ⊗[Fq] Rfin Fq F` and `Rinf L F' ≃ L ⊗[Fq] Rinf Fq F` (`tensorEquiv`, one
generic statement for both rings). Hence `B_1(F') = N_m(F)` with `m = [L : Fq]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial TensorProduct

namespace RamanujanPetersson.PicDescent

open Polynomial

section TensorIso

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']

variable (hA' : Function.Injective (algebraMap A' F')) (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔ ∀ j, f j ∈ (algebraMap A F).range)

/-- The tensor map as an algebra map into `A'`. -/
noncomputable def tensorToA' : L ⊗[Fq] A →ₐ[L] A' :=
  (AlgEquiv.ofInjective (IsScalarTower.toAlgHom L A' F') hA').symm.toAlgHom.comp
    ((tensorMap Fq L F F' A).codRestrict _ (tensorMap_mem hc))

end TensorIso

section Instances

end Instances

end RamanujanPetersson.PicDescent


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

theorem galTrR_fix (σ : Gal (g y)) (r : U.residueField y) :
    galTrR g y σ (algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) r) =
      algebraMap (U.residueField y) (SeparableClosure (U.residueField y)) r := by
  obtain ⟨r', rfl⟩ : ∃ r', (g.residueFieldMap y).hom r' = r :=
    ⟨(inv (g.residueFieldMap y)).hom r, congrArg (fun f => f.hom r) (IsIso.inv_hom_id (g.residueFieldMap y))⟩
  rw [galTrR_apply, ← sepO_algebraMap, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- **The Galois transport** `Gal(g y) → Gal(y)` along the open immersion `g`. -/
def galTr (σ : Gal (g y)) : Gal y :=
  AlgEquiv.ofRingEquiv (f := galTrR g y σ) (fun r => galTrR_fix g y σ r)

theorem galTr_apply (σ : Gal (g y)) (x : SeparableClosure (U.residueField y)) :
    galTr g y σ x = sepO g y (σ ((sepO g y).symm x)) := rfl

end Open

end RamanujanPetersson.EtCompact.GalTr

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

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem galTrInv_fix (τ : Gal y) (r : X.residueField (g y)) :
    (sepO g y).symm (τ (sepO g y (algebraMap _ (SeparableClosure (X.residueField (g y))) r))) =
      algebraMap _ (SeparableClosure (X.residueField (g y))) r := by
  rw [sepO_algebraMap, AlgEquiv.commutes, ← sepO_algebraMap, RingEquiv.symm_apply_apply]

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_CP4a_Newton =====
section

/-!
# S4-CP4a, part b: Newton's identity for matrices over any commutative ring

For a square matrix `A` over a commutative ring `R`, with `C = charpolyRev A = det (1 - X A)`:
* `coe_derivative_charpolyRev`: `C' = - C · Σ_k tr(A^(k+1)) X^k` in `R⟦X⟧` (log-derivative / Jacobi at all points;
  proof: `det (1 - (t + X) A) = det (1 - t A) det (1 + X M')` over `R⟦t⟧[X]`, `M' = -(1 - t A)⁻¹ A`).
* `coe_derivative_prod_one_sub`: the same for `Π_i (1 - c_i X)` and the power sums `Σ_i c_i^(k+1)`.
* `trace_pow_eq_of_charpolyRev_eq`: equal `charpolyRev` gives equal traces of all positive powers.
* `exists_trace_pow_eq_sum_pow`: if `charpolyRev A = L` and `Π (1 - c_i X) = L` for one integer polynomial `L`,
  then `tr(A^(k+1))` and `Σ c_i^(k+1)` are the images of one integer `s k`.
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

section Mat

end Mat

section Transfer

/-- **Newton transfer.** If `charpolyRev A` and `Π (1 - c_i X)` are images of one integer polynomial `L`, then for
every `k` there is one integer `s k` with `tr(A^(k+1)) = s k` and `Σ_i c_i^(k+1) = s k`. -/
theorem exists_trace_pow_eq_sum_pow {R K : Type*} [CommRing R] [CommRing K] {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (L : ℤ[X]) (c : Multiset K)
    (hL : L.coeff 0 = 1) (hA : A.charpolyRev = L.map (Int.castRingHom R))
    (hc : L.map (Int.castRingHom K) = (c.map fun r => 1 - Polynomial.C r * X).prod) :
    ∃ s : ℕ → ℤ, ∀ k : ℕ, trace (A ^ (k + 1)) = (s k : R) ∧ (c.map (· ^ (k + 1))).sum = (s k : K) := by
  have hL0 : (L.map (Int.castRingHom R)).coeff 0 = 1 := by
    rw [← hA, Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev]
  have hLK0 : (L.map (Int.castRingHom K)).coeff 0 = 1 := by
    rw [Polynomial.coeff_map, hL, map_one]
  obtain ⟨s, hs⟩ := exists_powerSums L hL
  refine ⟨s, fun k => ⟨?_, ?_⟩⟩
  · have h1 := logDeriv_unique (S₁ := PowerSeries.mk fun k => trace (A ^ (k + 1))) hL0
      (by rw [← hA]; exact coe_derivative_charpolyRev A) (map_powerSums L s hs)
    simpa using congrArg (PowerSeries.coeff k) h1
  · have h2 := logDeriv_unique (S₁ := PowerSeries.mk fun k => (c.map (· ^ (k + 1))).sum) hLK0
      (by rw [hc]; exact coe_derivative_prod_one_sub c) (map_powerSums L s hs)
    simpa using congrArg (PowerSeries.coeff k) h2

end Transfer

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CoreA_ValZ =====
section

/-!
# S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`

`K` an algebraically closed ultrametric normed field of characteristic `0` with `‖l‖ < 1` (e.g. `PadicAlgCl l`).
`c ⊆ ℂ` a multiset with `Π_i c_i = Q` (`l ∤ Q`) and `Π_i (1 - c_i X)` the image of an integer polynomial `L`.
Let `P := reflect (#c) L`, so `P ↦ Π_i (X - c_i)` in `ℂ[X]`; `P` is monic over `ℤ`. Its roots `β_i` in `K` satisfy
`‖β_i‖ = 1`, `‖β_i ^ M - 1‖ < 1` for some `M ≥ 1` (pigeonhole on `X ^ k %ₘ P` mod `l`), and
`Π_i (1 - β_i ^ N) = Res(P, 1 - X ^ N) = Π_i (1 - c_i ^ N)` (resultant transfer).
* **`valuation_growth`**: for `h : ℕ → ℕ` with `h N = Π_i (1 - c_i ^ N) ≠ 0` (`N ≥ 1`):
  `v_l(h N) ≤ C₀ + #c v_l(N)`, and `v_l(h (d l^j)) = C' + #c j` for all `d` divisible by some `d0 ≥ 1`.
* `valuation_growth_padic`: the same with `K = PadicAlgCl l` and `Q = q ^ g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CoreA

open Polynomial

section Ultra

end Ultra

section Res

end Res

section Main

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]

/-- **V2.** Valuation bounds and exact growth for `h N = Π_i (1 - c_i ^ N)`. -/
theorem valuation_growth {l : ℕ} (hl : l.Prime) (hl1 : ‖(l : K)‖ < 1) {Q : ℕ} (hQ : ¬ l ∣ Q)
    (c : Multiset ℂ) (hprod : c.prod = (Q : ℂ)) (L : ℤ[X])
    (hL : L.map (Int.castRingHom ℂ) = (c.map fun r => 1 - C r * X).prod)
    (h : ℕ → ℕ) (hh : ∀ N, 0 < N → (h N : ℂ) = (c.map fun z => 1 - z ^ N).prod)
    (hh0 : ∀ N, 0 < N → h N ≠ 0) :
    (∃ C₀ : ℕ, ∀ N, 0 < N → padicValNat l (h N) ≤ C₀ + Multiset.card c * padicValNat l N) ∧
    (∃ d0, 0 < d0 ∧ ∀ d, 0 < d → d0 ∣ d →
      ∃ C', ∀ j, padicValNat l (h (d * l ^ j)) = C' + Multiset.card c * j) := by
  classical
  obtain ⟨P, hPdef⟩ : ∃ P : ℤ[X], P = reflect (Multiset.card c) L := ⟨_, rfl⟩
  have hPC : P.map (Int.castRingHom ℂ) = (c.map fun r => X - C r).prod := by
    rw [hPdef, ← reflect_map, hL, (reflect_prod_one_sub c).1]
  have hinjC : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hmonC : (P.map (Int.castRingHom ℂ)).Monic :=
    hPC ▸ monic_multiset_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)
  have hP : P.Monic := by
    have h1 := (leadingCoeff_map_of_injective hinjC P).symm.trans hmonC.leadingCoeff
    exact hinjC (h1.trans (map_one _).symm)
  have hdeg : P.natDegree = Multiset.card c := by
    rw [← hP.natDegree_map (Int.castRingHom ℂ), hPC, natDegree_multiset_prod_X_sub_C_eq_card]
  have hrootsC : (P.map (Int.castRingHom ℂ)).roots = c := by rw [hPC, roots_multiset_prod_X_sub_C]
  have hZ : ∀ N, 0 < N → ((h N : ℕ) : ℤ) = resultant P (1 - X ^ N) P.natDegree N := by
    intro N hN
    have h1 := prod_roots_one_sub_pow (F := ℂ) hP (IsAlgClosed.splits _) N
    rw [hrootsC, ← hh N hN] at h1
    apply Int.cast_injective (α := ℂ)
    rw [← h1]
    simp
  obtain ⟨B, hB⟩ : ∃ B, B = (P.map (Int.castRingHom K)).roots := ⟨_, rfl⟩
  have hsK : (P.map (Int.castRingHom K)).Splits := IsAlgClosed.splits _
  have hcardB : Multiset.card B = Multiset.card c := by
    rw [hB, ← hsK.natDegree_eq_card_roots, hP.natDegree_map, hdeg]
  have htrans : ∀ N, 0 < N → (B.map fun β => 1 - β ^ N).prod = (h N : K) := by
    intro N hN
    rw [hB, prod_roots_one_sub_pow hP hsK N, ← hZ N hN]
    simp
  have haeval : ∀ β ∈ B, aeval β P = 0 := by
    intro β hβ
    rw [hB] at hβ
    rw [aeval_def, algebraMap_int_eq, ← eval_map]
    exact (mem_roots (hP.map _).ne_zero).mp hβ
  have hC0 : ((P.eval 0 : ℤ) : ℂ) = (-1) ^ Multiset.card c * (Q : ℂ) := by
    have h1 := (IsAlgClosed.splits (P.map (Int.castRingHom ℂ))).eval_eq_prod_roots_of_monic (hP.map _) 0
    rw [eval_zero_map, hrootsC, eq_intCast] at h1
    rw [h1, ← hprod]
    simp
  have hP0 : P.eval 0 = (-1) ^ Multiset.card c * (Q : ℤ) :=
    Int.cast_injective (α := ℂ) (hC0.trans (by simp))
  have hBprod : B.prod = (Q : K) := by
    have h1 := hsK.eval_eq_prod_roots_of_monic (hP.map _) 0
    rw [eval_zero_map, eq_intCast, hP0, ← hB] at h1
    simp only [zero_sub, Multiset.prod_map_neg, hcardB, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast] at h1
    exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h1).symm
  have hle1 : ∀ β ∈ B, ‖β‖ ≤ 1 := fun β hβ => norm_le_one_of_monic hP (haeval β hβ)
  have hQ1 : ‖(Q : K)‖ = 1 := norm_natCast_eq_one_of_not_dvd hl hl1 hQ
  have hnorm1 : ∀ β ∈ B, ‖β‖ = 1 := norm_eq_one_of_prod hle1 (by rw [hBprod, hQ1])
  have hl0 : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have hpow : ∀ β ∈ B, ∀ N, 0 < N → β ^ N ≠ 1 := by
    intro β hβ N hN hβN
    have h1 := htrans N hN
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨β, hβ, by rw [hβN, sub_self]⟩)] at h1
    exact Nat.cast_ne_zero.mpr (hh0 N hN) h1.symm
  have hdata : ∀ β : K, ∃ d0 : ℕ, ∃ r : ℝ, β ∈ B → (0 < d0 ∧ 0 < r ∧
      (∀ n : ℕ, 0 < n → ‖β ^ (d0 * n) - 1‖ = r * ‖(n : K)‖) ∧
      (∀ N : ℕ, 0 < N → r * ‖(N : K)‖ ≤ ‖β ^ N - 1‖)) := by
    intro β
    by_cases hβ : β ∈ B
    · obtain ⟨M, hM, hM1⟩ := exists_norm_pow_sub_one_lt hl hl1 hP (haeval β hβ) (hnorm1 β hβ)
      obtain ⟨d0, hd0, r, hr, h1, h2⟩ := exists_norm_pow_sub_one_eq hl hl0 hl1 (hpow β hβ) hM hM1
      exact ⟨d0, r, fun _ => ⟨hd0, hr, h1, h2⟩⟩
    · exact ⟨1, 1, fun h' => absurd h' hβ⟩
  choose d0 r hdr using hdata
  have hρ0 : 0 < ‖(l : K)‖ := norm_pos_iff.mpr hl0
  have hnormh : ∀ N, 0 < N →
      ‖(l : K)‖ ^ padicValNat l (h N) = (B.map fun β => ‖β ^ N - 1‖).prod := by
    intro N hN
    rw [← norm_natCast_eq_pow_padicValNat hl hl1 (hh0 N hN), ← htrans N hN, norm_multiset_prod_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl (fun β _ => norm_sub_rev _ _))
  refine ⟨?_, ?_⟩
  · have hR : 0 < (B.map r).prod := Multiset.prod_pos (fun a ha => by
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp ha
      exact (hdr β hβ).2.1)
    obtain ⟨C₀, hC₀⟩ := exists_pow_lt_of_lt_one hR hl1
    refine ⟨C₀, fun N hN => ?_⟩
    have hlow : (B.map r).prod * (‖(l : K)‖ ^ padicValNat l N) ^ Multiset.card c ≤
        ‖(l : K)‖ ^ padicValNat l (h N) := by
      rw [hnormh N hN, ← norm_natCast_eq_pow_padicValNat hl hl1 hN.ne', ← hcardB]
      calc (B.map r).prod * ‖(N : K)‖ ^ Multiset.card B
          = (B.map fun β => r β * ‖(N : K)‖).prod := by
            rw [Multiset.prod_map_mul]
            simp
        _ ≤ (B.map fun β => ‖β ^ N - 1‖).prod :=
            Multiset.prod_map_le_prod_map₀ _ _
              (fun β hβ => mul_nonneg (hdr β hβ).2.1.le (norm_nonneg _))
              (fun β hβ => (hdr β hβ).2.2.2 N hN)
    by_contra hcon
    rw [not_le] at hcon
    have h1 : ‖(l : K)‖ ^ padicValNat l (h N) ≤
        ‖(l : K)‖ ^ (C₀ + Multiset.card c * padicValNat l N) :=
      pow_le_pow_of_le_one hρ0.le hl1.le hcon.le
    rw [pow_add, pow_mul'] at h1
    have h2 : ‖(l : K)‖ ^ C₀ * (‖(l : K)‖ ^ padicValNat l N) ^ Multiset.card c <
        (B.map r).prod * (‖(l : K)‖ ^ padicValNat l N) ^ Multiset.card c :=
      mul_lt_mul_of_pos_right hC₀ (pow_pos (pow_pos hρ0 _) _)
    linarith
  · refine ⟨(B.map d0).prod, Multiset.prod_pos (fun a ha => by
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp ha
      exact (hdr β hβ).1), fun d hd hdvd => ?_⟩
    have hdβ : ∀ β ∈ B, d0 β ∣ d := fun β hβ =>
      (Multiset.dvd_prod (Multiset.mem_map_of_mem d0 hβ)).trans hdvd
    have hkey : ∀ j : ℕ, ‖(l : K)‖ ^ padicValNat l (h (d * l ^ j)) =
        (B.map fun β => r β * ‖((d / d0 β : ℕ) : K)‖).prod * (‖(l : K)‖ ^ j) ^ Multiset.card c := by
      intro j
      have hpos : 0 < d * l ^ j := Nat.mul_pos hd (pow_pos hl.pos j)
      rw [hnormh _ hpos, ← hcardB]
      calc (B.map fun β => ‖β ^ (d * l ^ j) - 1‖).prod
          = (B.map fun β => r β * ‖((d / d0 β : ℕ) : K)‖ * ‖(l : K)‖ ^ j).prod := by
            refine congrArg Multiset.prod (Multiset.map_congr rfl (fun β hβ => ?_))
            have hn : 0 < d / d0 β * l ^ j :=
              Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hd (hdβ β hβ)) (hdr β hβ).1) (pow_pos hl.pos j)
            have he : d * l ^ j = d0 β * (d / d0 β * l ^ j) := by
              rw [← mul_assoc, Nat.mul_div_cancel' (hdβ β hβ)]
            rw [he, (hdr β hβ).2.2.1 _ hn, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, mul_assoc]
        _ = _ := by
            rw [Multiset.prod_map_mul]
            simp
    refine ⟨padicValNat l (h d), fun j => ?_⟩
    have h0 := hkey 0
    simp only [pow_zero, mul_one, one_pow] at h0
    have hj := hkey j
    rw [← h0, ← pow_mul, ← pow_add] at hj
    rw [pow_right_injective₀ hρ0 hl1.ne hj, mul_comm]

end Main

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CP4a_FrobLift =====
section

/-!
# S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist

For a function field `F/𝔽_q` (`q = p ^ e`) with `constField = 𝔽_q`:
* `cast_ne_zero_of_not_dvd`, `isUnit_cast_Rfin`, `isUnit_cast_Rinf`: `N = l ^ n` with `l ∤ q` is a unit;
* `exists_zeta_geo`: a primitive `N`-th root of unity `ζ ∈ K_U` fixed by `π₁^geo`;
* `exists_zeta_level`: primitive `(q ^ a - 1)`-th roots of unity in `K_U`;
* `exists_frobLift`: there is `φ ∈ π₁(U)` with `φ x = x ^ q` on all constants (a compactness argument over the
  closed sets `T_m = {σ | σ x = x ^ q whenever x ^ (q ^ m) = x}`, each nonempty by lifting `frobF` on `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places PicDescent CurveCoh Kummer GalCover

noncomputable section

section FrobSet

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- `{σ | σ x = y}` is closed in `π₁(U)`. -/
theorem isClosed_setOf_apply_eq (x y : maxUnram A K) : IsClosed {σ : Pi1 A K | σ x = y} := by
  by_cases h : ∃ σ0 : Pi1 A K, σ0 x = y
  · obtain ⟨σ0, hσ0⟩ := h
    have hs : {σ : Pi1 A K | σ x = y} = (fun σ => σ0⁻¹ * σ) ⁻¹' (fixElt A K x : Set (Pi1 A K)) := by
      ext σ
      show σ x = y ↔ σ0.symm (σ x) = x
      rw [AlgEquiv.symm_apply_eq, hσ0]
    rw [hs]
    exact (Subgroup.isClosed_of_isOpen _ (fixElt_isOpen A K x)).preimage (continuous_mul_left _)
  · push_neg at h
    have hs : {σ : Pi1 A K | σ x = y} = ∅ := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact h σ
    rw [hs]
    exact isClosed_empty

end FrobSet

section Exist

end Exist

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacComplete_GenF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)

* `ratHom K hh : K(X) →ₐ[K] F`, `X ↦ h` (`h` transcendental), `ratEquiv K hh : K(X) ≃+* K⟮h⟯`;
* bridge for the package coordinate `x`: `FiniteDimensional K⟮x⟯ F`, `Algebra.IsSeparable K⟮x⟯ F`;
* `GenF K F h`: a type synonym of `F` with the function-field package whose coordinate is `h`
  (`genAlg_apply`, `genAlg_X`, `FunctionField`, separability from `Algebra.IsSeparable K⟮h⟯ F`);
* `genEquiv`, `genPlace` (places of `F` and of `GenF K F h`, preserving `ord`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.JacComplete

section RatHom

variable (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] {h : F}

/-- `K(X) → K⟮h⟯`. -/
noncomputable def ratRestr (hh : Transcendental K h) : RatFunc K →+* K⟮h⟯ :=
  (ratHom K hh).toRingHom.codRestrict K⟮h⟯ (ratHom_mem K hh)

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacChunkA_Germ =====
section

/-!
# Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup

* `comp_isOver`, `comp_eq_comp_of_apply`: composition of partial `k`-maps, checked on closed points.
* `DomRat k X`: the monoid of dominant rational `k`-self-maps of `X` (`a * b = a ∘ b`); `Bir k X` its units.
* `toBir f hf`: a partial `k`-isomorphism `X ⇢ X` as an element of `Bir k X`.
* `StrictChunk.lamB` / `rhoB`: the left and right translations of a strict chunk in `Bir k X`; they commute,
  and every element of the subgroup `C.H` generated by the left translations commutes with every `rhoB`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

section Germ

end Germ

section PartialIso

end PartialIso

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

variable [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma lamB_mem_H (a : X) (ha : IsClosed {a}) : C.lamB a ha ∈ C.H :=
  Subgroup.subset_closure ⟨⟨a, ha⟩, rfl⟩

/-- Every element of `H` commutes with every right translation. -/
lemma H_comm_rhoB (σ : Bir k X) (hσ : σ ∈ C.H) (b : X) (hb : IsClosed {b}) :
    σ * C.rhoB b hb = C.rhoB b hb * σ := by
  have hle : C.H ≤ Subgroup.centralizer
      (Set.range fun b : {b : X // IsClosed ({b} : Set X)} => C.rhoB b.1 b.2) := by
    rw [H, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    exact (C.lamB_comm_rhoB a.1 a.2 b.1 b.2).symm
  exact ((Subgroup.mem_centralizer_iff.1 (hle hσ)) _ ⟨⟨b, hb⟩, rfl⟩).symm

end StrictChunk

end Chunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_Dom =====
section

/-!
# Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle

For `σ : Bir k X`, `rep σ` is the representative of `σ` on its maximal domain of definition.
* `rep_of_rep` (KL): any representative of `σ` defined at `x` shows `x ∈ dom σ`, with the same value.
* `rep_comp_apply`: KL for a composite `τ ∘ σ`.
* `W σ`: the open where `σ` is defined and `σ⁻¹` is defined at the image; `tW σ τ h : W σ ⟶ W τ`
  (`τ = σ⁻¹`), `x ↦ σ x`.
* `mem_W_cocycle` / `apply_cocycle`: for `ρ = τσ` and `x ∈ W σ ∩ W ρ`: `σ x ∈ W τ` and `τ (σ x) = ρ x`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

variable [X.IsSeparated] [IrreducibleSpace X]

lemma tW_apply (σ τ : Bir k X) (h : τ = σ⁻¹) (x : W σ) :
    (tW σ τ h x).1 = (rep σ).hom ⟨x.1, W_le σ x.2⟩ := by
  unfold tW
  refine (val_eq_of_comp_ι (ψ := X.homOfLE (W_le σ) ≫ (rep σ).hom) (liftO_ι _ _ _) x).trans ?_
  exact homOfLE_comp_apply (W_le σ) (rep σ).hom x

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_G =====
section

/-!
# Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`

For a subgroup `H` of `Bir k X`: charts `X` indexed by `H`, overlaps `V σ τ := W (τ⁻¹ σ)` and transitions
`x ↦ (τ⁻¹ σ) x` form pointwise gluing data `gD H`. `G H` is the glued scheme, `ι H σ : X ⟶ G H` the charts
(open immersions), `sG H` the structure morphism to `Spec k` (lft), `G H` is reduced and irreducible, and
`L H h` (chart `σ ↦ h σ`) is the left action of `H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

lemma tW_ι (σ τ : Bir k X) (h : τ = σ⁻¹) :
    tW σ τ h ≫ (W τ).ι = X.homOfLE (W_le σ) ≫ (rep σ).hom := liftO_ι _ _ _

lemma tW_over (σ τ : Bir k X) (h : τ = σ⁻¹) :
    tW σ τ h ≫ (W τ).ι ≫ X ↘ Spec (.of k) = (W σ).ι ≫ X ↘ Spec (.of k) := by
  rw [← Category.assoc, tW_ι, Category.assoc]
  refine (congrArg (X.homOfLE (W_le σ) ≫ ·)
    (HomIsOver.comp_over (f := (rep σ).hom) (S := Spec (.of k)))).trans ?_
  change X.homOfLE (W_le σ) ≫ (rep σ).domain.ι ≫ X ↘ Spec (.of k) = _
  rw [← Category.assoc, Scheme.homOfLE_ι]

/-- The transition `W (b⁻¹ a) ⟶ W (a⁻¹ b)`, `x ↦ (b⁻¹ a) x`. -/
noncomputable def tH (a b : Bir k X) : (W (b⁻¹ * a)).toScheme ⟶ (W (a⁻¹ * b)).toScheme :=
  tW _ _ (inv_mul_eq_inv a b)

lemma tH_apply (a b : Bir k X) (x : W (b⁻¹ * a)) :
    (tH a b x).1 = (rep (b⁻¹ * a)).hom ⟨x.1, W_le _ x.2⟩ := tW_apply _ _ _ x

lemma tH_self (a : Bir k X) (x : W (a⁻¹ * a)) : (tH a a x).1 = x.1 := by
  rw [tH_apply]
  obtain ⟨_, hv⟩ := rep_eq_one (a⁻¹ * a) (inv_mul_cancel a) x.1
  exact hv

lemma tH_mem (a b c : Bir k X) (x : X) (h1 : x ∈ W (b⁻¹ * a)) (h2 : x ∈ W (c⁻¹ * a)) :
    (tH a b ⟨x, h1⟩).1 ∈ W (c⁻¹ * b) := by
  rw [tH_apply]
  exact mem_W_cocycle (b⁻¹ * a) (c⁻¹ * b) (c⁻¹ * a) (by rw [mul_assoc, mul_inv_cancel_left]) x h1 h2 _

lemma tH_cocycle (a b c : Bir k X) (x : X) (h1 : x ∈ W (b⁻¹ * a)) (h2 : x ∈ W (c⁻¹ * a))
    (h : (tH a b ⟨x, h1⟩).1 ∈ W (c⁻¹ * b)) :
    (tH b c ⟨(tH a b ⟨x, h1⟩).1, h⟩).1 = (tH a c ⟨x, h2⟩).1 := by
  have hy : (rep (b⁻¹ * a)).hom ⟨x, W_le _ h1⟩ ∈ (rep (c⁻¹ * b)).domain :=
    (congrArg (· ∈ (rep (c⁻¹ * b)).domain) (tH_apply a b ⟨x, h1⟩)).mp (W_le _ h)
  calc (tH b c ⟨(tH a b ⟨x, h1⟩).1, h⟩).1
      = (rep (c⁻¹ * b)).hom ⟨(tH a b ⟨x, h1⟩).1, W_le _ h⟩ := tH_apply b c _
    _ = (rep (c⁻¹ * b)).hom ⟨(rep (b⁻¹ * a)).hom ⟨x, W_le _ h1⟩, hy⟩ :=
        hom_congr _ (tH_apply a b _) _ _
    _ = (rep (c⁻¹ * a)).hom ⟨x, W_le _ h2⟩ :=
        apply_cocycle (b⁻¹ * a) (c⁻¹ * b) (c⁻¹ * a) (by rw [mul_assoc, mul_inv_cancel_left]) x h1
          (W_le _ h1) hy (W_le _ h2)
    _ = (tH a c ⟨x, h2⟩).1 := (tH_apply a c ⟨x, h2⟩).symm

variable (H : Subgroup (Bir k X))

/-- Transitions `V σ τ ⟶ V τ σ`. -/
noncomputable def tHH (σ τ : H) : (VH H σ τ).toScheme ⟶ (VH H τ σ).toScheme := tH (σ : Bir k X) τ

lemma tHH_over (σ τ : H) :
    tHH H σ τ ≫ (VH H τ σ).ι ≫ X ↘ Spec (.of k) = (VH H σ τ).ι ≫ X ↘ Spec (.of k) :=
  tW_over ((τ : Bir k X)⁻¹ * (σ : Bir k X)) ((σ : Bir k X)⁻¹ * (τ : Bir k X)) (inv_mul_eq_inv _ _)

lemma tHH_self (σ : H) (x : VH H σ σ) : (tHH H σ σ x).1 = x.1 := tH_self (σ : Bir k X) x

lemma tHH_mem (σ τ ρ : H) (x : X) (h1 : x ∈ VH H σ τ) (h2 : x ∈ VH H σ ρ) :
    (tHH H σ τ ⟨x, h1⟩).1 ∈ VH H τ ρ := tH_mem (σ : Bir k X) τ ρ x h1 h2

lemma tHH_cocycle (σ τ ρ : H) (x : X) (h1 : x ∈ VH H σ τ) (h2 : x ∈ VH H σ ρ)
    (h : (tHH H σ τ ⟨x, h1⟩).1 ∈ VH H τ ρ) :
    (tHH H τ ρ ⟨(tHH H σ τ ⟨x, h1⟩).1, h⟩).1 = (tHH H σ ρ ⟨x, h2⟩).1 :=
  tH_cocycle (σ : Bir k X) τ ρ x h1 h2 h

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Ext =====
section

/-!
# Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise

* `G_ext`: two `k`-morphisms from a reduced `k`-scheme locally of finite type into `G H` that agree on closed
  points are equal (the charts of `G H` are separated, `G H` itself need not be known separated);
* `glueG`: morphisms into `G H` on the members of a family of open immersions covering the closed points glue,
  once they agree on closed points;
* `PtT`, `lamT`: total versions of `Pt` and `lamB` (value `1` away from closed points).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Ext

end Ext

section Glue

end Glue

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma lamT_eq (x : X) (hx : IsClosed {x}) : C.lamT x = C.lamB x hx := by rw [lamT, dif_pos hx]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Inv =====
section

/-!
# Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point

* `Uv v`: the open `{x | (v, x) ∈ range Ψ}` of `X`; on it `sv v := trS (secL v) Ψ` picks `z ∈ Ω` with
  `m z = v`, `pr₂ z = x`, so `λ_{pr₁ z} = λ_v λ_x⁻¹`;
* `ginv`: glued over the charts `ι σ` restricted to `Uv v`, from `x ↦ R_{σ⁻¹} (ι λ_v⁻¹ (pr₁ z))`;
  `PtT (ginv g) = (PtT g)⁻¹` at closed points;
* `ptH h`: the closed point of `G` named by `h ∈ H`; `eta`: the `k`-point at `ptH 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- The charts of the inverse: `Uv v` for `v` closed, inside the chart `ι σ`. -/
noncomputable abbrev invP (i : C.H × {v : X // IsClosed ({v} : Set X)}) : Scheme.{u} :=
  (C.Uv i.2.1 i.2.2).toScheme

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_PicH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)

For a strict group chunk `C` with commutative group `H` and a function `ψ : X → A` to an additive group that is
additive for the chunk law at closed points (`ChunkAdd C ψ`):
* `lam_add`: `ψ (λ_a z) = ψ a + ψ z`; `add_eq_of_lamB`: `λ_a λ_b = λ_c λ_d → ψ a + ψ b = ψ c + ψ d`;
* `Phi ψ σ = ψ y - ψ x` for any closed `x`, `y` with `σ x = y` (`Phi_spec`); `Phi_mul`, `Phi_lamB`;
* `PhiHom : C.H →* Multiplicative A`; `PhiHom_injective` when `ψ` is rigid at the outputs of the law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section PicH

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

variable {C : StrictChunk (X ↘ Spec (.of k))} {A : Type*} [AddCommGroup A] {ψ : X → A}

lemma add_eq_of_lamB (hψ : ChunkAdd C ψ) (a : X) (ha : IsClosed {a}) (b : X) (hb : IsClosed {b})
    (c : X) (hc : IsClosed {c}) (d : X) (hd : IsClosed {d})
    (h : C.lamB a ha * C.lamB b hb = C.lamB c hc * C.lamB d hd) : ψ a + ψ b = ψ c + ψ d := by
  haveI := pi_isDominant (C.lam b hb)
  haveI := pi_isDominant (C.lam d hd)
  haveI := pi_isOver _ (C.lam_isOver b hb)
  haveI := pi_isOver _ (C.lam_isOver d hd)
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  obtain ⟨z, h1, h2, hz⟩ := exists_closed_inter
    ((C.lam b hb).toPartialMap.comp (C.lam a ha).toPartialMap).domain
    ((C.lam d hd).toPartialMap.comp (C.lam c hc).toPartialMap).domain
    ((C.lam b hb).toPartialMap.comp (C.lam a ha).toPartialMap).dense_domain.nonempty
    ((C.lam d hd).toPartialMap.comp (C.lam c hc).toPartialMap).dense_domain.nonempty
  obtain ⟨hz1, hz2⟩ := (mem_comp_domain _ _).1 h1
  obtain ⟨hz3, hz4⟩ := (mem_comp_domain _ _).1 h2
  have hu := isClosed_hom_apply (k := k) (C.lam b hb).toPartialMap z hz1 hz
  have hv := isClosed_hom_apply (k := k) (C.lam d hd).toPartialMap z hz3 hz
  have t1 := Takes.comp (C.lamB_takes b hb z hz1) (C.lamB_takes a ha _ hz2) rfl
  have t2 := Takes.comp (C.lamB_takes d hd z hz3) (C.lamB_takes c hc _ hz4) rfl
  have e2 := congrArg ψ (Takes.unique t1 (t2.of_eq h.symm))
  rw [lam_add hψ a ha _ hz2 hu, lam_add hψ b hb z hz1 hz, lam_add hψ c hc _ hz4 hv,
    lam_add hψ d hd z hz3 hz, ← add_assoc, ← add_assoc] at e2
  exact add_right_cancel e2

end PicH

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicT =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)

* `chunkRigid_of_m`; `psiS ψ` reads a function on `K`-points of `R` on `Spec R` (`psiS_kpt`);
* `AffAdd`, `AffRigid` pass to `toStrict` (`chunkAdd_toStrict`, `rigid_toStrict`); `PreAdd`, `PreRigid` pass to
  the shrunken `toAff` (`affAdd_toAff`, `affRigid_toAff`, with `psiA`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

/-- Rigidity at the outputs of the law gives `ChunkRigid`. -/
theorem chunkRigid_of_m (C : StrictChunk (X ↘ Spec (.of k))) {A : Type*} [AddCommGroup A] {ψ : X → A}
    (h : ∀ w : C.Ω, IsClosed {w.1} → ∀ y : X, IsClosed {y} → ψ y = ψ (C.m w) → y = C.m w) :
    ChunkRigid C ψ := by
  intro a ha z hz hzc y hy e
  rw [C.lam_apply a ha z hz] at e ⊢
  exact h ⟨secL a ha z, hz⟩ (secL_isClosed a ha z hzc) y hy e

end Strict

section Aff

end Aff

section Pre

end Pre

end RamanujanPetersson.JacComplete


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

noncomputable instance algebra_kF : Algebra (kbar Fq Ω) (Fbar Fq F Ω) := (KtoF Fq F Ω).toAlgebra

theorem coe_algebraMap_kF (x : kbar Fq Ω) :
    ((algebraMap (kbar Fq Ω) (Fbar Fq F Ω) x : Fbar Fq F Ω) : Ω) = x := rfl

instance isScalarTower_kF : IsScalarTower Fq (kbar Fq Ω) (Fbar Fq F Ω) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl

section FF

variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The separating element `x` of `F`, inside `F-bar`. -/
noncomputable def xbar : Fbar Fq F Ω := algebraMap F (Fbar Fq F Ω) (RR.xF Fq F)

end FF

end Setup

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

variable (ψ : L →+* L') (ρ : K →+* K') (hc : ∀ c, ψ (algebraMap K L c) = algebraMap K' L' (ρ c))
  (hx : ψ (algebraMap K[X] L X) = algebraMap K'[X] L' X)

include hc hx

theorem gen_int_inf {z : L} (hz : IsIntegral (Oinf K) z) : IsIntegral (Oinf K') (ψ z) :=
  IsIntegral.map_of_comp_eq (oinfHom ρ) ψ (gen_comp_oinf ψ ρ hc hx) hz

end Gen

section Lev

end Lev

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacDivisors_H =====
section

/-!
# S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
* `finite_coheight_one_not_mem_basicOpen`: on an affine open `U`, a nonzero section `a` vanishes at only
  finitely many codimension-one points.
* `div f : AlgebraicCycle X ℤ`: the principal divisor `z ↦ ord_z f` (locally finite support).
* `div_mul`, `div_one`, `div_inv`, `div_isWeil`, `div_germ_nonneg`.
* `weilDivisors X`, `principalDivisors X`, `LinEquiv` (linear equivalence, an equivalence relation).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

variable (X) in
/-- The principal divisor of a rational function, `z ↦ ord_z f` (junk value `0` for `f = 0`). -/
noncomputable def div (f : X.functionField) : AlgebraicCycle X ℤ where
  toFun z := Scheme.ord f z
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z _ := locallyFinite_ord f z

lemma div_apply (f : X.functionField) (z : X) : div X f z = Scheme.ord f z := rfl

lemma div_mul {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    div X (f * g) = div X f + div X g := by
  ext z; simp [div_apply, Scheme.ord_mul hf hg]

lemma div_one : div X (1 : X.functionField) = 0 := by
  ext z; simp [div_apply, ord_one]

lemma div_zero : div X (0 : X.functionField) = 0 := by
  ext z; simp [div_apply]

lemma div_inv {f : X.functionField} (hf : f ≠ 0) : div X f⁻¹ = -div X f := by
  have h := div_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, div_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma div_mem_weilDivisors (f : X.functionField) : div X f ∈ weilDivisors X := by
  intro z h
  by_contra hz
  exact h (Scheme.ord_eq_zero_of_coheight_neq_one hz f)

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_J =====
section

/-!
# S4-JacDivisors J (O12b: algebraic Hartogs at points with factorial stalks)
* `maximalIdeal_stalk_fromSpec`: `m_{fromSpec y} = y.map germ`.
* `height_comap_germ`, `comap_germ_le`: contraction of primes of the stalk at `fromSpec y` to `Γ(X, U)`.
* `ord_stalk_chart`: for a prime `Q` of `O_x` (`x = fromSpec y`) contracting to `q` with `w = fromSpec q` of
  codimension one, `ord_w a > 0` for `0 ≠ a ∈ Q` and `ord_w a = 0` for `a ∉ Q`.
* `mem_range_algebraMap_stalk_of_ord_nonneg` (Hartogs): if `O_x` is a UFD and `ord_z f ≥ 0` at every
  codimension-one generalization `z` of `x`, then `f` lies in `O_x`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

variable {X : Scheme.{u}}

section
variable [IsIntegral X] [IsLocallyNoetherian X]

/-- Algebraic Hartogs: at a point with factorial stalk, a rational function with nonnegative order at
every codimension-one generalization is regular. -/
theorem mem_range_algebraMap_stalk_of_ord_nonneg (x : X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] (f : X.functionField)
    (hf : ∀ z : X, z ⤳ x → coheight z = 1 → 0 ≤ Scheme.ord f z) :
    f ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  obtain ⟨y, rfl⟩ := exists_fromSpec_eq hU hxU
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk (hU.fromSpec y)) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have key : f * algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField b =
      algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField a := by
    rw [← hab, div_mul_cancel₀ _ hbK]
  suffices H : ∀ b : X.presheaf.stalk (hU.fromSpec y), b ≠ 0 → ∀ a,
      f * algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField b =
        algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField a →
      f ∈ Set.range (algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField) from
    H b hb0 a key
  clear hab hb hbK key hb0 a b
  intro b
  induction b using WfDvdMonoid.induction_on_irreducible with
  | zero => intro h; exact absurd rfl h
  | unit u hu =>
    intro _ a key
    refine ⟨a * ↑hu.unit⁻¹, ?_⟩
    rw [map_mul, ← key, mul_assoc, ← map_mul, hu.mul_val_inv, map_one, mul_one]
  | mul b i hb hi ih =>
    intro _ a key
    by_cases hia : i ∣ a
    · obtain ⟨a', rfl⟩ := hia
      have hi0 : algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField i ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hi.ne_zero
      refine ih hb a' (mul_left_cancel₀ hi0 ?_)
      rw [map_mul, map_mul] at key
      rw [← key]; ring
    · exfalso
      have hip : Prime i := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
      have ha0 : a ≠ 0 := by rintro rfl; exact hia (dvd_zero i)
      have hQ : (Ideal.span {i}).IsPrime := Ideal.isPrime_span_singleton_of_prime hip
      let q : PrimeSpectrum Γ(X, U) :=
        ⟨(Ideal.span {i}).comap (X.presheaf.germ U _ (fromSpec_mem hU y)).hom, Ideal.IsPrime.comap _⟩
      have hq1 : coheight (hU.fromSpec q) = 1 := by
        refine (coheight_fromSpec hU q).trans ((height_comap_germ hU y _).trans ?_)
        exact
          (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero hip.ne_zero) hip.not_isUnit)
      have hqy : hU.fromSpec q ⤳ hU.fromSpec y :=
        (fromSpec_specializes_iff hU q y).mpr (comap_germ_le hU y _ hQ.ne_top)
      have hfa : f ≠ 0 := by
        rintro rfl
        rw [zero_mul] at key
        exact ha0 (IsFractionRing.injective _ X.functionField (key.symm.trans (map_zero _).symm))
      have hib : i * b ≠ 0 := mul_ne_zero hi.ne_zero hb
      have h1 := ord_stalk_chart hU y q (Ideal.span {i}) (fun _ => Iff.rfl) hq1 ha0
      have h2 := ord_stalk_chart hU y q (Ideal.span {i}) (fun _ => Iff.rfl) hq1 hib
      have hmul := Scheme.ord_mul (x := hU.fromSpec q) hfa
        ((map_ne_zero_iff _ (IsFractionRing.injective _ X.functionField)).mpr hib)
      rw [key, h1.2 (fun h' => hia (Ideal.mem_span_singleton.mp h'))] at hmul
      have hpos := h2.1 (Ideal.mem_span_singleton.mpr (dvd_mul_right i b))
      have := hf _ hqy hq1
      omega

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_L =====
section

/-!
# S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
For a dominant morphism `φ : X ⟶ Y` of integral locally Noetherian schemes with `Y` locally factorial,
a Weil divisor `D` on `Y` is locally `div f` (file K); `φ^* D` is locally `div (φ^* f)`.
* `ffMap_algebraMap`: `φ^*` on `K(Y)` restricts to the stalk maps.
* `exists_isUnit_of_ord_eq_zero`: `div g = 0` near a factorial point makes `g` a unit of the stalk.
* `pullback φ D`, `pullback_eq_div_of`, `pullback_div`, `pullback_add`, `pullback_neg`, `pullback_sub`,
  `pullback_mem_weilDivisors`, `pullback_linEquiv`, `pullback_id`, `pullback_comp` (translates are the case of
  automorphisms).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.IsogDegA

universe u

section

end

section
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

lemma ord_eq_of_div_eq {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0) {z : X}
    (h : div X f z = div X g z) : Scheme.ord (f / g) z = 0 := by
  have e := Scheme.ord_mul (x := z) hg (div_ne_zero hf hg)
  rw [show g * (f / g) = f by field_simp] at e
  rw [div_apply, div_apply] at h
  omega

end

section

end

section
variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]

/-- `f` is a local equation of `D` at `y`. -/
def IsLocEq (D : AlgebraicCycle Y ℤ) (y : Y) (f : Y.functionField) : Prop :=
  f ≠ 0 ∧ ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∀ w ∈ V, D w = div Y f w

open Classical in
/-- A chosen local equation (junk `1` when there is none). -/
noncomputable def locEq (D : AlgebraicCycle Y ℤ) (y : Y) : Y.functionField :=
  if h : ∃ f, IsLocEq D y f then h.choose else 1

end

section

end

section

end

end RamanujanPetersson.JacDivisors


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

end Gen

section Av

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

/-- **The divisor of a unit at `f (η_C)` avoids `f (η_C)`.** -/
theorem avoid_div_of_isUnit {v : Y.presheaf.stalk (f (genericPoint C))} (hv : IsUnit v) :
    Avoid f (div Y (algebraMap _ Y.functionField v)) := by
  obtain ⟨U, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf v
  refine ⟨Y.basicOpen s, (Y.basicOpen s).isOpen, ?_, fun w hw => ?_⟩
  · exact (Y.mem_basicOpen s _ m).mpr (by rw [hs]; exact hv)
  · have hwU : w ∈ U := Y.basicOpen_le s hw
    have hunit : IsUnit (Y.presheaf.germ U w hwU s) := (Y.mem_basicOpen s w hwU).mp hw
    have : Nonempty U := ⟨⟨w, hwU⟩⟩
    have e : algebraMap _ Y.functionField (Y.presheaf.germ U w hwU s) =
        algebraMap _ Y.functionField v := by
      rw [← hs, Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]
    rw [div_apply, ← e]
    exact ord_algebraMap_isUnit w hunit

end Av

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_IntersectB_Add_Ring =====
section

/-!
# S4-IntersectB, file Add_Ring: the chart step of additivity (L33, B3 core)

* `IsLocPrin I`: `I` is principal near every maximal ideal of every affine chart; stable under
  pullback along isomorphisms (`isLocPrin_comap`).
* `finrank_chart`: for ideals `I, I', J` of a Noetherian domain over an infinite field, with `I'`
  locally principal and contained in no associated prime of `R ⧸ J`,
  `dim R/(II'+J) = dim R/(I+J) + dim R/(I'+J)`.
* `len_mul`: the same for lengths of closed subschemes of `A` with finite support, when the
  support of `L'` avoids the associated points of `C`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Ring

/-- Ring step of B3. -/
theorem finrank_chart (k : Type*) [Field k] [Infinite k] {R : Type*} [CommRing R] [Algebra k R]
    [IsDomain R] [IsNoetherianRing R] (I I' J : Ideal R) [Module.Finite k (R ⧸ (I * I' ⊔ J))]
    (hloc : ∀ m : Ideal R, m.IsMaximal → LocPrinAt I' m)
    (hass : ∀ p ∈ associatedPrimes R (R ⧸ J), ¬ I' ≤ p) :
    Module.finrank k (R ⧸ (I * I' ⊔ J)) =
      Module.finrank k (R ⧸ (I ⊔ J)) + Module.finrank k (R ⧸ (I' ⊔ J)) := by
  obtain ⟨u, hu, s, hs, hsu⟩ := exists_gen_quot k I' (I * I' ⊔ J) (fun m hm _ => hloc m hm)
  refine finrank_quot_mul I I' J u s hu hsu hs (weak_nzd J u s fun p hp hup => ?_)
  by_contra hsp
  refine hass p hp fun y hy => ?_
  have hp' : p.IsPrime := IsAssociatedPrime.isPrime hp
  have h1 : s * y ∈ p := (Ideal.span_singleton_le_iff_mem p).2 hup (hsu y hy)
  exact (hp'.mem_or_mem h1).resolve_left hsp

end Ring

section Sch

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [LocallyOfFiniteType A.hom] [IsIntegral A.left]

/-- B3 at the level of lengths: `len (L L' + C) = len (L + C) + len (L' + C)`. -/
theorem len_mul (L L' C : A.left.IdealSheafData)
    (hfin : ((L * L' ⊔ C).support : Set A.left).Finite)
    (hloc : IsLocPrin L') (hass : ∀ x ∈ assSet C, x ∉ L'.support) :
    len A (L * L' ⊔ C) = len A (L ⊔ C) + len A (L' ⊔ C) := by
  classical
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨x0⟩ : Nonempty A.left := inferInstance
  obtain ⟨V, hV⟩ := exists_affine_mem A (insert x0 hfin.toFinset)
  have hS : ((L * L' ⊔ C).support : Set A.left) ⊆ (V : A.left.Opens) := fun x hx =>
    hV x (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hx))
  have h2 : ((L ⊔ C).support : Set A.left) ⊆ (L * L' ⊔ C).support :=
    Scheme.IdealSheafData.support_antitone (sup_le_sup_right
      (Scheme.IdealSheafData.le_def.2 fun U => Ideal.mul_le_left) C)
  have h3 : ((L' ⊔ C).support : Set A.left) ⊆ (L * L' ⊔ C).support :=
    Scheme.IdealSheafData.support_antitone (sup_le_sup_right
      (Scheme.IdealSheafData.le_def.2 fun U => Ideal.mul_le_right) C)
  have : Nonempty (V : A.left.Opens) := ⟨⟨x0, hV x0 (Finset.mem_insert_self _ _)⟩⟩
  have : IsDomain Γ(A.left, V) := inferInstance
  have : IsNoetherianRing Γ(A.left, V) := IsLocallyNoetherian.component_noetherian V
  letI := (algV A V).hom.toAlgebra
  obtain ⟨hf1, e1⟩ := len_eq_finrank A (L * L' ⊔ C) V hS hfin
  obtain ⟨-, e2⟩ := len_eq_finrank A (L ⊔ C) V (h2.trans hS) (hfin.subset h2)
  obtain ⟨-, e3⟩ := len_eq_finrank A (L' ⊔ C) V (h3.trans hS) (hfin.subset h3)
  rw [e1, e2, e3]
  have : Module.Finite k (Γ(A.left, V) ⧸ (L.ideal V * L'.ideal V ⊔ C.ideal V)) := hf1
  exact finrank_chart k (L.ideal V) (L'.ideal V) (C.ideal V) (fun m hm => hloc V m hm)
    (fun p hp => not_le_of_ass C L' hass V p hp)

end Sch

end RamanujanPetersson.IntersectB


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

/-- E9: if the difference map is defined at `Δ x` for a closed point `x`, then `f` extends to `x`. -/
theorem mem_domain_of_isClosed [IsAlgClosed k] [LocallyOfFiniteType V.hom] [IrreducibleSpace V.left]
    [IsReduced (V ⊗ V).left] [IrreducibleSpace (V ⊗ V).left] [G.left.IsSeparated]
    (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom) {x : V.left}
    (hx : IsClosed ({x} : Set V.left)) (hΔ : (diag V).left x ∈ (quotPM f hf).toRationalMap.domain) :
    x ∈ f.toRationalMap.domain := by
  haveI : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace V.hom
  obtain ⟨b, rfl⟩ := IsogDegA.exists_pt_eq V x hx
  let t : V ⟶ V ⊗ V := lift (toUnit V ≫ b) (𝟙 V)
  have e1 : b ≫ toUnit V = 𝟙 _ := toUnit_unique _ _
  have hbt : b ≫ t = b ≫ diag V := by
    simp only [t, comp_lift, Category.comp_id, reassoc_of% e1]
  have htx : t.left (IsogDegA.pt V b) = (diag V).left (IsogDegA.pt V b) := by
    rw [← IsogDegA.pt_comp, ← IsogDegA.pt_comp, hbt]
  let O : V.left.Opens := t.left ⁻¹ᵁ (quotPM f hf).toRationalMap.domain
  have hO : ((O : Set V.left) ∩ (f.domain : Set V.left)).Nonempty :=
    nonempty_preirreducible_inter O.isOpen f.domain.isOpen
      ⟨IsogDegA.pt V b, show t.left _ ∈ _ by rw [htx]; exact hΔ⟩ f.dense_domain.nonempty
  obtain ⟨a, haO, hacl⟩ := nonempty_inter_closedPoints hO (O.isOpen.inter f.domain.isOpen).isLocallyClosed
  obtain ⟨c, rfl⟩ := IsogDegA.exists_pt_eq V a hacl
  have e2 : c ≫ toUnit V = 𝟙 _ := toUnit_unique _ _
  refine mem_domain_of_slice f hf c haO.2 ?_
  have hbc : b ≫ slice c = c ≫ t := by
    simp only [slice, t, comp_lift, Category.comp_id, reassoc_of% e1, reassoc_of% e2]
  rw [← IsogDegA.pt_comp, hbc, IsogDegA.pt_comp]
  exact haO.1

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_C =====
section

/-!
# S4-JacDivisors C (O2 and helpers for Serre's hard direction)
* `coeff_mem_maximalIdeal_of_minimal`: relations among a minimal generating set have all
  coefficients in `m`.
* `free_of_depth_zero` (O2): if `s ≠ 0` kills `m`, every finite module of finite projective dimension
  is free; `maximalIdeal_eq_bot_of_depth_zero`: then `pd k < ∞` forces `m = 0`.
* `exists_nonZeroDivisor_not_mem_sq`: prime avoidance over the associated primes and `m²`.
* `spanFinrank_maximalIdeal_le_quotient_add_one`: lifting generators from `R ⧸ (x)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal

universe u

variable {R : Type u} [CommRing R]

/-- Depth zero and `pd k < ∞` force `m = 0`. -/
theorem maximalIdeal_eq_bot_of_depth_zero [IsLocalRing R] [IsNoetherianRing R] {s : R}
    (hs : s ≠ 0) (hsm : ∀ y ∈ maximalIdeal R, s * y = 0) (n : ℕ)
    (hk : HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ maximalIdeal R)) n) :
    maximalIdeal R = ⊥ := by
  have hk' : HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ maximalIdeal R)) (n + 1) :=
    hasProjectiveDimensionLT_of_ge _ n (n + 1) (by omega)
  have : Module.Free R (R ⧸ maximalIdeal R) := free_of_depth_zero hs hsm n _ inferInstance hk'
  let b := Module.Free.chooseBasis R (R ⧸ maximalIdeal R)
  obtain ⟨i⟩ := b.index_nonempty
  rw [eq_bot_iff]
  intro y hy
  have h0 : y • b i = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hy,
      zero_mul]
  have := congr_arg (fun v => b.repr v i) h0
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  exact (Submodule.mem_bot R).mpr this

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectB_Prime =====
section

/-!
# S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)

* `primeI z`: the vanishing ideal sheaf of `closure {z}`; `coe_support_primeI`.
* `ideal_primeI_fromSpec`, `ideal_primeI_of_notMem`: on an affine chart `V` the ideal is the prime
  `y` with `z = fromSpec y`, and `⊤` when `z ∉ V`.
* `support_primeI_ne_top`: the support is a proper closed set when `z` has codimension one.
* `isLocPrin_primeI`: on an integral locally Noetherian scheme with factorial stalks, a
  codimension-one point gives a locally principal ideal sheaf; `isLocPrin_primeI_of_smooth`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology Order

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

variable {X : Scheme.{u}}

/-- **O6**: a codimension-one point with factorial local rings is locally principal. -/
theorem isLocPrin_primeI [IsIntegral X] [IsLocallyNoetherian X]
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) {z : X}
    (hz : coheight z = 1) : IsLocPrin (primeI z) := by
  intro V m hm
  by_cases hzV : z ∈ (V : X.Opens)
  · obtain ⟨y, rfl⟩ := exists_fromSpec_eq V.2 hzV
    rw [ideal_primeI_fromSpec V.2 y]
    have : Nonempty (V : X.Opens) := ⟨⟨_, hzV⟩⟩
    have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
    have : y.asIdeal.IsPrime := y.isPrime
    have : m.IsPrime := hm.isPrime
    have hy : y.asIdeal.height = 1 := by rw [← coheight_fromSpec V.2 y]; exact hz
    have : UniqueFactorizationMonoid (Localization.AtPrime m) :=
      ufd_localization V.2 m (hufd _)
    obtain ⟨a, ha, -, s, hs, hdvd⟩ := exists_dvd_of_ufd_localization y.asIdeal hy m
    exact ⟨a, ha, s, hs, fun w hw => Ideal.mem_span_singleton.mpr (hdvd w hw)⟩
  · rw [ideal_primeI_of_notMem V hzV]
    refine ⟨1, Submodule.mem_top, 1, fun h => hm.ne_top ((Ideal.eq_top_iff_one m).mpr h),
      fun w _ => ?_⟩
    rw [Ideal.span_singleton_one]; exact Submodule.mem_top

end RamanujanPetersson.IntersectB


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

end Top

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

lemma len_top : len A (⊤ : A.left.IdealSheafData) = 0 := by
  obtain ⟨V, -⟩ := exists_affine_mem A ∅
  letI := (algV A V).hom.toAlgebra
  obtain ⟨-, e⟩ := len_eq_finrank A ⊤ V (by simp) (by simp)
  rw [e]
  have : Subsingleton (Γ(A.left, V) ⧸ (⊤ : A.left.IdealSheafData).ideal V) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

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

variable {X : Scheme.{u}} [IsIntegral X]

variable [IsLocallyNoetherian X]

/-- A section whose orders on `U` are those of an effective Weil divisor `D` is a local equation of
`D` at every point of `U`. -/
lemma isLocEq_of_chart {D : AlgebraicCycle X ℤ} (hD : D ∈ weilDivisors X) (hD0 : ∀ z, 0 ≤ D z)
    {U : X.Opens} [Nonempty U] {u : Γ(X, U)} (hu : X.germToFunctionField U u ≠ 0)
    (ho : ∀ w ∈ U, coheight w = 1 → Scheme.ord (X.germToFunctionField U u) w = (D w).toNat)
    {y : X} (hy : y ∈ U) : IsLocEq D y (X.germToFunctionField U u) := by
  refine ⟨hu, U, U.isOpen, hy, fun w hw => ?_⟩
  rw [div_apply]
  by_cases h1 : coheight w = 1
  · rw [ho w hw h1, Int.toNat_of_nonneg (hD0 w)]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one h1]
    by_contra h
    exact h1 (hD w h)

end Span

section Pull

end Pull

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_IntersectB_Pen8 =====
section

/-!
# S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)

* `mem_support_prod`, `mem_support_effI`: points of the support of a product and of `effI D`.
* `height_add_one_le_of_lt`, `height_effI_inf`: the common points of the zeros and the poles of
  `f` have height `< n` when every point has height `≤ n + 1`.
* `len_pencil_comap`: `len_pencil` transported along an automorphism over `k`.
* `inum_pencil`: `inum (effI (div f), E) = inum (effI (-div f), E)`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Height

variable {X : Scheme.{u}}

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- The common points of the zeros and the poles of `f` have height `< n`. -/
lemma height_effI_inf (n : ℕ) (hdim : ∀ x : X, Order.height x ≤ (n + 1 : ℕ))
    (f : X.functionField) (hfin : (Function.support (div X f)).Finite) (x : X)
    (hx : x ∈ ((effI (div X f) ⊔ effI (-div X f)).support : Set X)) :
    Order.height x + 1 ≤ n := by
  rw [Scheme.IdealSheafData.support_sup, Closeds.coe_inf] at hx
  obtain ⟨z, hz, hxz⟩ := mem_support_effI _ hfin hx.1
  obtain ⟨w, hw, hxw⟩ := mem_support_effI _ (hfin.subset fun a ha => by simpa using ha) hx.2
  rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply] at hw
  have hle : ∀ y, x ∈ closure {y} → x ≤ y := fun y h =>
    Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  have hlt : ∀ y, x ∈ closure {y} → x ≠ y → x < y := fun y h hne =>
    lt_of_le_not_ge (hle y h) fun h' =>
      hne ((Scheme.le_iff_specializes.mp h').antisymm (Scheme.le_iff_specializes.mp (hle y h))).eq
  have h1 : ∀ y, div X f y ≠ 0 → Order.coheight y = 1 := fun y hy => div_mem_weilDivisors f y hy
  by_cases hxz' : x = z
  · subst hxz'
    exact height_add_one_le_of_lt n hdim (hlt w hxw fun h => by subst h; omega) (h1 w (by omega))
  · exact height_add_one_le_of_lt n hdim (hlt z hxz hxz') (h1 z (by omega))

end Height

section Pencil

end Pencil

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectC_Len =====
section

/-!
# S4-IntersectC, file Len: length under a finite flat endomorphism (L35, O2)

* `len_comap_flat`: if `φ : A ⟶ A` over `Spec k` is finite flat of constant rank `d`, then
  pulling back a closed subscheme with finite support multiplies its length by `d`.
* `finrank_eq_of_preconnected`: the rank of a finite flat finitely presented morphism to a
  preconnected scheme is constant.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.IntersectB

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- (O2) Pulling back along a finite flat endomorphism of constant rank `d` over `Spec k`
multiplies the length of a closed subscheme with finite support by `d`. -/
theorem len_comap_flat [LocallyOfFiniteType A.hom] (J : A.left.IdealSheafData)
    (V : A.left.affineOpens) (hV : (J.support : Set A.left) ⊆ V)
    (hfin : (J.support : Set A.left).Finite) (φ : A.left ⟶ A.left) [Flat φ] [IsFinite φ]
    (he : φ ≫ A.hom = A.hom) (d : ℕ) (hd : ∀ x, φ.finrank x = d) :
    len A (J.comap φ) = d * len A J := by
  letI := (algV A V).hom.toAlgebra
  obtain ⟨hmf, hlen⟩ := len_eq_finrank A J V hV hfin
  let f : Spec (.of (Γ(A.left, V) ⧸ J.ideal V)) ⟶ J.subscheme := J.subschemeCover.f V
  have hfo : IsOpenImmersion f := J.subschemeCover.map_prop V
  have hf : IsIso f := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨hfo, ⟨fun z => ?_⟩⟩
    have h2 := J.opensRange_subschemeCover_map V
    have hz : z ∈ J.subschemeι ⁻¹ᵁ (V : A.left.Opens) :=
      hV (by rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩)
    rw [← h2] at hz
    exact hz
  have hcomp : f ≫ J.subschemeι ≫ A.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V))) := by
    have h1 : f ≫ J.subschemeι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.ideal V))) ≫
        V.2.fromSpec :=
      (J.subschemeCover_map_subschemeι V).trans (J.glueDataObjι_ι V)
    rw [← Category.assoc, h1, Category.assoc, ← algV_spec, ← Spec.map_comp]
    rfl
  have hg : J.subschemeι ≫ A.hom = inv f ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V))) := by
    rw [← hcomp, IsIso.inv_hom_id_assoc]
  have hpb : IsPullback (pullback.fst φ J.subschemeι) (pullback.snd φ J.subschemeι ≫ inv f) φ
      (f ≫ J.subschemeι) :=
    (IsPullback.of_hasPullback φ J.subschemeι).of_iso (Iso.refl _) (Iso.refl _) (asIso f).symm
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have hr : ∀ x, ((J.comapIso φ).hom ≫ pullback.snd φ J.subschemeι ≫ inv f).finrank x = d := by
    intro x
    rw [Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb, hd]
  have hc1 : (J.comap φ).subschemeι ≫ A.hom =
      ((J.comapIso φ).hom ≫ pullback.snd φ J.subschemeι) ≫ J.subschemeι ≫ A.hom := by
    rw [← Scheme.IdealSheafData.comapIso_hom_fst J φ]
    simp only [Category.assoc]
    rw [← pullback.condition_assoc, he]
  have hc : (J.comap φ).subschemeι ≫ A.hom =
      ((J.comapIso φ).hom ≫ pullback.snd φ J.subschemeι ≫ inv f) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V))) := by
    rw [hc1, hg]
    simp only [Category.assoc]
  show Scheme.Hom.finrank _ (pt0 k) = d * len A J
  rw [hlen, hc]
  exact finrank_comp_SpecMap _ d hr (pt0 k)

end RamanujanPetersson.IntersectC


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

variable (φ : A ⟶ A) [IsMonHom φ]

variable [IsAlgClosed k] [IsProper A.hom]

/-- O3: a dominant endomorphism with `K(A)` finite over `φ^* K(A)` is finite. -/
theorem isFinite_of_isDominant [IsIntegral A.left] [IsDominant φ.left]
    (hfin : (ffMap φ.left).hom.Finite) : IsFinite φ.left := by
  have := isProper_left A φ
  have := locallyQuasiFinite_of_quasiFiniteAt A φ _ (quasiFiniteAt_genericPoint φ.left hfin)
  exact IsFinite.of_isProper_of_locallyQuasiFinite φ.left

end Abelian

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Trdeg =====
section

/-!
# S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)

Abstractly: if `K ≃ₐ[k] L` and `L` is essentially of finite type over `k`, then in a tower
`k → K → L` the extension `L/K` has transcendence degree `0` (degrees add, `trdeg k L < ℵ₀`),
so it is algebraic and essentially of finite type, hence finite.
For a dominant endomorphism `φ` of `A` over `Spec k`, `φ^*` is a `k`-algebra map
(`Over.w φ`), and `K(A)` is essentially of finite type over `k` (`A` locally of finite type).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology

namespace RamanujanPetersson.IsogDegA

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

variable [GrpObj A] (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]

/-- O3: a dominant endomorphism of a proper group variety is finite. -/
theorem isFinite_left [IsIntegral A.left] [IsDominant φ.left] : IsFinite φ.left :=
  isFinite_of_isDominant A φ (ffMap_finite A φ)

end Variety

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_AlgMax =====
section

/-!
# S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)

For `k` algebraically closed and `B` integral over `R`, the `k`-points of `Spec B` over
`χ : R →ₐ[k] k` correspond to the primes of `B` over `ker χ` (`ψ ↦ ker ψ`). With the
Nullstellensatz (every maximal ideal of a finite type `k`-algebra is some `ker χ`), the generic
fibre count of Fib4 becomes a count of primes over maximal ideals.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.IsogDegA

section AlgMax

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {R : Type*} (B : Type*) [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

variable {B}

/-- **G1.** `k`-points of the fibre over `χ` = primes over `ker χ`. -/
noncomputable def fiberEquiv [Algebra.IsIntegral R B] (χ : R →ₐ[k] k) :
    fiber k B χ ≃ primesOver' B (RingHom.ker χ) :=
  Equiv.ofBijective (kerMap χ) ⟨kerMap_injective χ, kerMap_surjective χ⟩

end AlgMax

section Headline

end Headline

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegB_TanA =====
section

/-!
# S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)

`T A := {t : Spec k[ε] ⟶ A // ι0 ≫ t = 1}` (a subgroup of the Hom-group), `dφ t := t ≫ φ`.
A tangent vector is determined by its stalk map `tvec t : 𝒪_{A,e} → k[ε]` (whose `ε`-free part is the
fixed `k`-point `ev0`), hence by the `ε`-parts `(tvec t r).snd`.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Stalk

end Stalk

section Tangent

variable (k : Type u) [Field k]

variable {k} (A : Over (Spec (.of k))) [GrpObj A]

variable {A}

instance : IsLocalHom (ev0 A).hom := (exists_ev0 A).choose_spec.1

theorem ev0_spec : Spec.map (ev0 A) ≫ A.left.fromSpecStalk (pt A 1) =
    (1 : 𝟙_ (Over (Spec (.of k))) ⟶ A).left := (exists_ev0 A).choose_spec.2

theorem tvec_fst (t : Tan A) : tvec t ≫ fstC k = ev0 A := by
  have : IsLocalHom (tvec t ≫ fstC k).hom := by rw [CommRingCat.hom_comp]; infer_instance
  apply stalkLift_injective
  rw [Spec.map_comp, Category.assoc, tvec_spec, ev0_spec]
  exact congrArg CommaMorphism.left (tan_spec t)

/-- The `ε`-part of a tangent vector. -/
noncomputable def coeff (t : Tan A) (r : A.left.presheaf.stalk (pt A 1)) : k := ((tvec t).hom r).snd

theorem fst_tvec (t : Tan A) (r : A.left.presheaf.stalk (pt A 1)) :
    ((tvec t).hom r).fst = (ev0 A).hom r :=
  congrArg (fun g ↦ g.hom r) (tvec_fst t)

theorem tan_ext {t s : Tan A} (h : ∀ r, coeff t r = coeff s r) : t = s := by
  have hv : tvec t = tvec s := by
    ext r
    · exact (fst_tvec t r).trans (fst_tvec s r).symm
    · exact h r
  apply Subtype.ext
  apply Over.OverMorphism.ext
  rw [← tvec_spec t, ← tvec_spec s, hv]

end Tangent

end RamanujanPetersson.IsogDegB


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

theorem coeff_dφ (φ : A ⟶ A) [IsMonHom φ] (t : Tan A) (r : A.left.presheaf.stalk (pt A 1)) :
    coeff (dφ φ t) r = coeff t ((sharp φ).hom r) := by
  rw [coeff, coeff, tvec_dφ]; rfl

theorem kS_ev0 : kS A ≫ ev0 A = 𝟙 _ := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← fromSpecStalk_comp_hom, ← Category.assoc, ev0_spec, Over.w, Spec.map_id]
  rfl

/-- The tangent vector with stalk map `h`. -/
noncomputable def tOf (h : A.left.presheaf.stalk (pt A 1) ⟶ CommRingCat.of (DualNumber k))
    (hh : h ≫ fstC k = ev0 A) (hk : kS A ≫ h = CommRingCat.ofHom (algebraMap k (DualNumber k))) :
    Tan A :=
  ⟨Over.homMk (Spec.map h ≫ A.left.fromSpecStalk (pt A 1)) (by
      rw [Category.assoc, fromSpecStalk_comp_hom, ← Spec.map_comp, hk]; rfl),
    MonoidHom.mem_ker.2 (by
      apply Over.OverMorphism.ext
      show Spec.map (fstC k) ≫ Spec.map h ≫ _ = _
      rw [← Category.assoc, ← Spec.map_comp, hh, ev0_spec])⟩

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

end Maps

section GroupLaw

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- **Group law = addition** on tangent vectors. -/
theorem coeff_mul (t s : Tan A) (r : A.left.presheaf.stalk (pt A 1)) :
    coeff (t * s) r = coeff t r + coeff s r := by
  set u : DM k (k × k) ⟶ A :=
    (homOfMap k (LinearMap.inl k k k) ≫ t.1) * (homOfMap k (LinearMap.inr k k k) ≫ s.1)
  have hδ : homOfMap k (LinearMap.coprod LinearMap.id LinearMap.id) ≫ u = (t * s).1 := by
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, homOfMap_comp, homOfMap_comp,
      LinearMap.coprod_inl, LinearMap.coprod_inr, homOfMap_id, Category.id_comp, Category.id_comp]
    rfl
  have h1 : homOfMap k (LinearMap.fst k k k) ≫ u = t.1 := by
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, homOfMap_comp, homOfMap_comp,
      LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, homOfMap_id, homOfMap_zero, Category.id_comp,
      Category.assoc, tan_spec, MonObj.comp_one, _root_.mul_one]
  have h2 : homOfMap k (LinearMap.snd k k k) ≫ u = s.1 := by
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, homOfMap_comp, homOfMap_comp,
      LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, homOfMap_id, homOfMap_zero, Category.id_comp,
      Category.assoc, tan_spec, MonObj.comp_one, _root_.one_mul]
  have hpt : u.left (closedPoint (K2 k)) = pt A 1 := by
    have e1 : (homOfMap k (LinearMap.coprod LinearMap.id LinearMap.id)).left
        (closedPoint (DualNumber k)) = closedPoint (K2 k) := tsze_eq_closedPoint k _
    have e2 : (t * s).1.left (closedPoint (DualNumber k)) = pt A 1 :=
      left_closedPoint A _ (tan_spec (t * s))
    rw [← hδ] at e2
    calc u.left (closedPoint (K2 k))
        = u.left ((homOfMap k (LinearMap.coprod LinearMap.id LinearMap.id)).left
          (closedPoint (DualNumber k))) := by rw [e1]
      _ = pt A 1 := e2
  obtain ⟨U, hUl, hU⟩ := exists_stalkLift (R := CommRingCat.of (K2 k)) u.left hpt
  rw [coeff, coeff, coeff, tvec_of_comp (t * s) U hU _ hδ, tvec_of_comp t U hU _ h1,
    tvec_of_comp s U hU _ h2]
  simp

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

/-- Residues of `φ♯` exhaust the residue field (constants lift). -/
theorem exists_res_stalk (φ : A ⟶ A) [IsMonHom φ] (r : A.left.presheaf.stalk (pt A 1)) :
    ∃ s, r - (φ.left.stalkMap (pt A 1)).hom s ∈ maximalIdeal (A.left.presheaf.stalk (pt A 1)) := by
  refine ⟨(kS A ≫ rho φ).hom ((ev0 A).hom r), ?_⟩
  have e : (φ.left.stalkMap (pt A 1)).hom ((kS A ≫ rho φ).hom ((ev0 A).hom r)) =
      (kS A).hom ((ev0 A).hom r) := by
    show (kS A ≫ rho φ ≫ φ.left.stalkMap (pt A 1)).hom ((ev0 A).hom r) = _
    rw [kS_rho_stalkMap]
  rw [e, mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : (ev0 A).hom ((kS A).hom ((ev0 A).hom r)) = (ev0 A).hom r := by
    show (kS A ≫ ev0 A).hom _ = _
    rw [kS_ev0]; rfl
  have h0 : (ev0 A).hom (r - (kS A).hom ((ev0 A).hom r)) = 0 := by
    rw [map_sub, h1, sub_self]
  exact not_isUnit_zero (h0 ▸ hu.map (ev0 A).hom)

end Sep

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_DomA =====
section

/-!
# S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)

For an endomorphism `f` of an irreducible scheme with Noetherian underlying space, the closures of
`f^n η` form a descending chain, so `f^n η = f^(n+1) η` for some `n`. Then `η ⤳ f η` lie in one
fibre of `f^n`; if `f` is locally quasi-finite that fibre is discrete, so `f η = η`.
Consequences: an injective differential gives a dominant, separable isogeny with `deg = #Ker`.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Iterate

end Iterate

section Variety

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- An isogeny quasi-finite at one point is dominant. -/
theorem isDominant_of_quasiFiniteAt (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    [IsIntegral A.left] (x₀ : A.left) (h₀ : φ.left.QuasiFiniteAt x₀) : IsDominant φ.left := by
  have := locallyQuasiFinite_of_quasiFiniteAt A φ x₀ h₀
  have := noetherianSpace_left (A := A)
  exact isDominant_of_lqf φ.left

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

/-- A closed subscheme with finite nonempty support has positive length. -/
theorem len_pos (J : A.left.IdealSheafData) (hfin : (J.support : Set A.left).Finite)
    (hne : (J.support : Set A.left).Nonempty) : 0 < len A J := by
  obtain ⟨V, hV⟩ := exists_affine_mem A hfin.toFinset
  have hV' : (J.support : Set A.left) ⊆ V := fun x hx => hV x (hfin.mem_toFinset.mpr hx)
  obtain ⟨hfinite, hlen⟩ := len_eq_finrank A J V hV' hfin
  let _ := (algV A V).hom.toAlgebra
  rw [hlen]
  obtain ⟨x, hx⟩ := hne
  have hxV : x ∈ (V : A.left.Opens) := hV' hx
  have hne_top : J.ideal V ≠ ⊤ := fun htop => by
    have h := (Scheme.IdealSheafData.mem_support_iff_of_mem hxV).mp hx
    rw [Scheme.mem_zeroLocus_iff] at h
    exact h 1 (by rw [htop]; exact Submodule.mem_top)
      (by rw [Scheme.basicOpen_of_isUnit _ isUnit_one]; exact hxV)
  have : Nontrivial (Γ(A.left, V) ⧸ J.ideal V) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  exact Module.finrank_pos

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_ThetaSquare_PlusX =====
section

/-!
# Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map

`plusX c0 a i0 : Spec R2 ⟶ X1` (through the chart `{c0}`) and the constant `cE a i0 P0` (class `[E] + [P0] - [Θ]`)
satisfy **`plus_eq`**: `(const cE) * (plusX ≫ AJ_{P0}) = jMap lawMapPlus` (`Spec R2 → X0 → J`).
Also `exists_eq_kptO` (every `K`-point of `Spec R` is `kptO x`) and `finiteType_R1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

universe u

section KptO

variable {K : Type u} [Field K]

/-- **Every `K`-point of `Spec R` is `kptO x`.** -/
theorem exists_eq_kptO {R : Type u} [CommRing R] [Algebra K R] (p : 𝟙_ (Over (Spec (.of K))) ⟶ specO K R) :
    ∃ x : R →ₐ[K] K, p = kptO x := by
  have hw : p.left ≫ sR K R = 𝟙 (Spec (.of K)) := Over.w p
  obtain ⟨f, hf⟩ : ∃ f : CommRingCat.of R ⟶ CommRingCat.of K, Spec.map f = p.left :=
    ⟨Spec.preimage (R := CommRingCat.of R) (S := CommRingCat.of K) p.left, Spec.map_preimage _⟩
  have hc : CommRingCat.ofHom (algebraMap K R) ≫ f = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hf, Spec.map_id]
    exact hw
  refine ⟨{ f.hom with commutes' := fun k => congrArg (fun φ : CommRingCat.of K ⟶ CommRingCat.of K => φ.hom k) hc },
    ?_⟩
  apply Over.OverMorphism.ext
  refine hf.symm.trans ?_
  rfl

end KptO

section PlusX

end PlusX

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

end Kill

section Poly

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

/-- **L28.** If `dπ = 1` then `d F(π) = F(0)`. -/
theorem dφ_polyEnd (π : A ⟶ A) [IsMonHom π] (hπ : dφ π = 1) (F : ℤ[X]) (t : Tan A) :
    dφ (polyEnd π F) t = t ^ F.coeff 0 := by
  apply Subtype.ext
  rw [dφ_val, SubgroupClass.coe_zpow]
  apply comp_polyEnd π t.1
  have h := congrArg Subtype.val (DFunLike.congr_fun hπ t)
  rwa [dφ_val, MonoidHom.one_apply, OneMemClass.coe_one] at h

end Poly

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_ThetaCube_FF =====
section

/-!
# S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`

* `ffMap_Spec_algebraMap`: `Spec f` acts on fractions through `f`; `isIso_ffMap_openImm`.
* `rhoA A : Sym¹ B_A → F`, `psiA A : K(cht A) → F` (fractions), `PsiA A := psiA A ∘ ι_A^*`;
* `PsiA_eq`: chart independence; `PsiX := PsiA {0}`, `PsiA_eq_PsiX`; `PsiX_surjective`;
* `phiX : F ≃+* K(X1)` (inverse of `PsiX`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section FFSpec

theorem surjective_ffMap_openImm {U C : Scheme.{u}} (ι : U ⟶ C) [IsOpenImmersion ι] [IrreducibleSpace U]
    [IrreducibleSpace C] [IsDominant ι] : Function.Surjective (ffMap ι).hom := by
  haveI := isIso_ffMap_openImm ι
  intro y
  refine ⟨(inv (ffMap ι)).hom y, ?_⟩
  rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]

end FFSpec

section FFX1

end FFX1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Tr =====
section

/-!
# S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
* `invFF_algebraMap`, `fpull_invFF`: along an open immersion `ι`, `(ffMap ι)⁻¹ H` is regular at `ι (ℓ η)` when `H` is
  regular at `ℓ η`, and `fpull (ℓ ≫ ι) ((ffMap ι)⁻¹ H) = fpull ℓ H`;
* `gff a`: a global function of `Spec R` as a rational function; `kff c := gff c` (constants on `Spec K`);
  `fpull_SpecMap_gff`: `Spec φ^* (gff a) = gff (φ a)` (and regularity);
* `trX0 f := gff (tr f)` on the chart `X0`, `trJ d f := (ffMap τ_d)⁻¹ (trX0 f) ∈ K(J)` (`f ∈ Rfin`);
* `kJ_transl_left`, **`trJ_val`**: at `kJ yR ≫ t_d`, `trJ d f` is regular with value `kff (yR (tr f))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open Polynomial

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory Topology RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.IsogDegA
open RamanujanPetersson.JacDivisors

universe u

section OpenImm

variable {P U C : Scheme.{u}} [IsIntegral P] [IsIntegral U] [IsIntegral C] (ι : U ⟶ C) [IsOpenImmersion ι]
  [IsDominant ι]

instance isIso_ffMap_oi : IsIso (ffMap ι) := isIso_ffMap_openImm ι

lemma invFF_algebraMap (x : U) (v : C.presheaf.stalk (ι x)) :
    (inv (ffMap ι)).hom (algebraMap _ U.functionField ((ι.stalkMap x).hom v)) =
      algebraMap _ C.functionField v := by
  rw [← ffMap_algebraMap ι x v, ← CommRingCat.comp_apply, IsIso.hom_inv_id, CommRingCat.id_apply]

end OpenImm

section SpecVal

variable {R : Type u} [CommRing R] [IsDomain R]

instance nonempty_top_SpecD : Nonempty (⊤ : (Spec (.of R)).Opens) :=
  ⟨⟨((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) : Spec (.of R)), trivial⟩⟩

end SpecVal

section Trace

end Trace

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_DegPoly_Cube =====
section

/-!
# Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)

The input `hquad` of `deg_poly_of_quad` in the form the theorem of the cube gives it (Milne, Abelian Varieties,
Cor. 5.4 and the proof of Lemma 10.12): if `Q : R → N` on an abelian group satisfies `Q 0 = 0`, the cube relation
`Q (a+b+e) - Q (a+b) - Q (a+e) - Q (b+e) + Q a + Q b + Q e = 0` and `Q (-a) = Q a` (`D` symmetric), then
`Q (n • a + b) = n² • Q a + n • B a b + Q b` with `B a b = Q (a + b) - Q a - Q b`. `quad_of_cube` states it for
`c : R → M` up to numerical equivalence (`numKer I`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.DegPoly

section Quad

variable {R N : Type*} [AddCommGroup R] [AddCommGroup N]

variable {Q : R → N}

theorem quad_step (hQ0 : Q 0 = 0)
    (hcube : ∀ a b e : R, Q (a + b + e) - Q (a + b) - Q (a + e) - Q (b + e) + Q a + Q b + Q e = 0)
    (hsym : ∀ a, Q (-a) = Q a) (m : ℤ) (a b : R) :
    Q ((m + 1) • a + b) = Q (m • a + b) + (2 * m + 1) • Q a + polar Q a b := by
  have hx : (m + 1) • a + b = (m • a + b) + a := by rw [add_smul, one_smul]; abel
  have hp : Q ((m • a + b) + a) = Q (m • a + b) + Q a + polar Q (m • a + b) a := by
    simp only [polar]
    abel
  have hz : polar Q (m • a) a = m • polar Q a a := map_zsmul (polarHom hQ0 hcube a) m a
  rw [hx, hp, polar_add_left hcube, hz, polar_self hQ0 hcube hsym, polar_comm b a, smul_smul,
    add_smul, one_smul, mul_comm m 2]
  abel

end Quad

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_ThetaCube_GrC =====
section

/-!
# S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
* `eq_zero_of_pullback_surj`: pull-back along a dominant surjection from `X1^n` is injective on Weil divisors;
* `div_sq_eq`: `div (f ^ 2) = div f + div f`;
* **`cubePrincipal_gram`**: `h := Π_S det (grJ S) ^ (±1)` has `div h = 2 • cubeZ` (`Φ3^# h = Π_S det_k ^ (±2)`,
  `cube_PP`), so `CubePrincipal P0 x0`.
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

theorem div_sq_eq {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {f : X.functionField} (hf : f ≠ 0) :
    JacDivisors.div X (f ^ 2) = JacDivisors.div X f + JacDivisors.div X f := by
  rw [sq, JacDivisors.div_mul hf hf]

section GrC

end GrC

end RamanujanPetersson.ThetaCube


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
variable (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G) (hb1 : ∀ i, l • b1 i = 0)

theorem isTateMat_add {φ χ : AddMonoid.End G} {M M' : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ M) (h' : IsTateMat hdiv b1 hb1 χ M') :
    IsTateMat hdiv b1 hb1 (φ + χ) (M + M') := by
  have h2 := h.sub hdiv b1 hb1 (isTateMat_neg hdiv b1 hb1 h')
  rwa [sub_neg_eq_add, sub_neg_eq_add] at h2

end Gen

section Spec

end Spec

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_Lefschetz_UnrIn =====
section

/-!
# S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field

`UnrIn A K Ω L`: `L` is a finite Galois subextension of `Ω/K` whose inertia groups on the integral closure of `A`
vanish. For `Ω = K̄` (`AlgebraicClosure K`) this is `unramSet A K` (`unramSet_eq_unrIn`, by `rfl`). The predicate is
transported along any `K`-isomorphism `ι : Ω₁ ≃ₐ[K] Ω₂` (`unrIn_map_iff`), and membership in `K_U` is membership
in one unramified `L` (`mem_maxUnram_iff`), so `y ∈ K_U ↔ ∃ L, UnrIn A K Ω₂ L ∧ ι y ∈ L` (`mem_maxUnram_iff_of_equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism and a group isomorphism -/

section InertiaTransport2

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

theorem intClMap_smul {L₁ : IntermediateField K Ω₁} {L₂ : IntermediateField K Ω₂} (e : L₁ ≃ₐ[K] L₂)
    (σ : L₁ ≃ₐ[K] L₁) (y : integralClosure A L₁) :
    intClMap (A := A) e (σ • y) = AlgEquiv.autCongr e σ • intClMap (A := A) e y := by
  apply Subtype.ext
  show e (σ (y : L₁)) = (AlgEquiv.autCongr e σ) (e (y : L₁))
  simp [AlgEquiv.autCongr_apply]

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_ArtinSchreier_Field =====
section

/-!
# S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Basic

end Basic

section Field

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

/-- Every inertia group of `Gal(L/K)` on the integral closure of `A` in `L = K(y)` is trivial:
`σ y - y` is a `q`-th power fixed point lying in the prime, hence `0`. -/
theorem asField_mem_unramSet (f : A) : asField Fq A K f ∈ unramSet A K := by
  refine ⟨inferInstance, inferInstance, fun Q hQ => ?_⟩
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  obtain ⟨σ, hσ⟩ : ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ y : asField Fq A K f,
      σ (y : AlgebraicClosure K) = ((τ y : asField Fq A K f) : AlgebraicClosure K) :=
    ⟨τ.liftNormal (AlgebraicClosure K), fun y => τ.liftNormal_commutes (AlgebraicClosure K) y⟩
  have hF : ∀ x : AlgebraicClosure K,
      FiniteField.frobeniusAlgHom Fq (AlgebraicClosure K) x = x ^ Fintype.card Fq := fun _ => rfl
  have hσA : σ (algebraMap A (AlgebraicClosure K) f) = algebraMap A (AlgebraicClosure K) f := by
    rw [IsScalarTower.algebraMap_apply A K (AlgebraicClosure K), AlgEquiv.commutes]
  have hfix : ∀ y ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K), σ y = y := by
    intro y hy
    have hyL : y ∈ asField Fq A K f := IntermediateField.subset_adjoin K _ hy
    have hroot := root_pow_card Fq A K hy
    have hint : IsIntegral A (⟨y, hyL⟩ : asField Fq A K f) := by
      refine ⟨X ^ Fintype.card Fq - X + C f, asPolyA_monic Fq A f, ?_⟩
      apply Subtype.ext
      simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      push_cast
      rw [hroot]
      simp only [IsScalarTower.algebraMap_apply A K (AlgebraicClosure K)]
      first
        | exact neg_add_eq_zero.mpr rfl
        | (simp; rfl)
        | (rw [IsScalarTower.algebraMap_apply A K (asField Fq A K f)]; simp)
    let yI : integralClosure A (asField Fq A K f) := ⟨⟨y, hyL⟩, hint⟩
    have hmem : τ • yI - yI ∈ Q := hτ yI
    have hzval : (((τ • yI - yI : integralClosure A (asField Fq A K f)) : asField Fq A K f) :
        AlgebraicClosure K) = σ y - y := by
      show ((τ ⟨y, hyL⟩ : asField Fq A K f) : AlgebraicClosure K) - y = σ y - y
      rw [hσ ⟨y, hyL⟩]
    have hσq : (σ y) ^ Fintype.card Fq = σ y - algebraMap A (AlgebraicClosure K) f := by
      rw [← map_pow, hroot, map_sub, hσA]
    have hzq : (σ y - y) ^ Fintype.card Fq = σ y - y := by
      rw [← hF, map_sub, hF, hF, hσq, hroot]
      ring
    by_contra hne
    have hz0 : σ y - y ≠ 0 := sub_ne_zero.mpr hne
    have hz1 : (σ y - y) ^ (Fintype.card Fq - 1) = 1 := by
      have : (σ y - y) ^ (Fintype.card Fq - 1) * (σ y - y) = 1 * (σ y - y) := by
        rw [← pow_succ, Nat.sub_add_cancel (one_lt_card Fq).le, one_mul, hzq]
      exact mul_right_cancel₀ hz0 this
    have hw1 : (τ • yI - yI) ^ (Fintype.card Fq - 1) = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      have h := hz1
      rw [← hzval] at h
      simpa using h
    have h1 : (1 : integralClosure A (asField Fq A K f)) ∈ Q := by
      rw [← hw1]
      exact Q.pow_mem_of_mem hmem _ (Nat.sub_pos_of_lt (one_lt_card Fq))
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  have hle : Algebra.adjoin K ((asPoly Fq A K f).rootSet (AlgebraicClosure K)) ≤
      AlgHom.equalizer σ.toAlgHom (AlgHom.id K (AlgebraicClosure K)) :=
    Algebra.adjoin_le fun y hy => hfix y hy
  ext y
  rw [AlgEquiv.one_apply, ← hσ]
  have hy : (y : AlgebraicClosure K) ∈ Algebra.adjoin K ((asPoly Fq A K f).rootSet (AlgebraicClosure K)) := by
    have h : (y : AlgebraicClosure K) ∈ (IntermediateField.adjoin K
        ((asPoly Fq A K f).rootSet (AlgebraicClosure K))).toSubalgebra := y.2
    rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      fun x hx => isAlgebraic_of_mem_rootSet hx] at h
  exact hle hy

end Field

end ArtinSchreier
end RamanujanPetersson


end

-- ===== S4.Def_RP_ArtinSchreier =====
section

/-!
# S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)

For `f ∈ A` the roots `y` of `X^q - X + f` (`y - y^q = f`) lie in `K_U` (part 1), and `σ ↦ σ y - y ∈ F_q`
is a continuous character `asChar : π₁(U) → F_q`. At an arithmetic Frobenius of a closed point `P` its value is
`-Tr_{k(P)/F_q}(f mod P)`; at the geometric Frobenius it is `+Tr` (Katz's `ψ(Tr f(x))`).
`L_ψ(f)` is the rank-one lisse sheaf `σ ↦ ψ(asVal σ)`; its eigenvalues are `q`-th roots of unity,
so it is pure of weight `0`. Coefficients: any commutative ring, e.g. `Z_l[ζ_p]` with `ψ_q = ψ ∘ Tr_{F_q/F_p}`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Char

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

theorem asField_le_maxUnram (f : A) : asField Fq A K f ≤ maxUnram A K := by
  rw [maxUnram_eq_sSup]
  exact le_sSup (asField_mem_unramSet Fq A K f)

theorem mem_maxUnram_of_root {f : A} {y : AlgebraicClosure K}
    (hy : y ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K)) : y ∈ maxUnram A K :=
  asField_le_maxUnram Fq A K f (IntermediateField.subset_adjoin K _ hy)

/-- The chosen root as an element of `K_U`. -/
noncomputable def asRootU (f : A) : maxUnram A K :=
  ⟨asRoot Fq A K f, mem_maxUnram_of_root Fq A K (asRoot_mem Fq A K f)⟩

theorem coe_asRootU (f : A) : (asRootU Fq A K f : AlgebraicClosure K) = asRoot Fq A K f := rfl

/-- Two roots differ by a constant. -/
theorem root_sub_root {f : A} {y y' : AlgebraicClosure K}
    (hy : y ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K))
    (hy' : y' ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K)) :
    ∃ c : Fq, algebraMap Fq (AlgebraicClosure K) c = y' - y := by
  apply exists_algebraMap_eq_of_pow_card Fq
  rw [sub_pow_card Fq, root_pow_card Fq A K hy, root_pow_card Fq A K hy']
  ring

/-- `π₁(U)` permutes the roots. -/
theorem smul_root (σ : Pi1 A K) {f : A} {y : maxUnram A K}
    (hy : (y : AlgebraicClosure K) ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K)) :
    ((σ y : maxUnram A K) : AlgebraicClosure K) ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K) := by
  have h : y ^ Fintype.card Fq = y - algebraMap K (maxUnram A K) (algebraMap A K f) := by
    apply Subtype.ext
    show (y : AlgebraicClosure K) ^ Fintype.card Fq =
      (y : AlgebraicClosure K) - algebraMap K (AlgebraicClosure K) (algebraMap A K f)
    rw [root_pow_card Fq A K hy, IsScalarTower.algebraMap_apply A K (AlgebraicClosure K)]
  have h2 : (σ y) ^ Fintype.card Fq = σ y - algebraMap K (maxUnram A K) (algebraMap A K f) := by
    rw [← map_pow, h, map_sub, AlgEquiv.commutes]
  have h3 := congrArg (fun x : maxUnram A K => (x : AlgebraicClosure K)) h2
  apply mem_rootSet_of_pow_card Fq A K
  rw [IsScalarTower.algebraMap_apply A K (AlgebraicClosure K)]
  exact h3

theorem exists_val (f : A) (σ : Pi1 A K) :
    ∃ c : Fq, algebraMap Fq (AlgebraicClosure K) c =
      ((σ (asRootU Fq A K f) : maxUnram A K) : AlgebraicClosure K) - asRoot Fq A K f :=
  root_sub_root Fq A K (asRoot_mem Fq A K f) (smul_root Fq A K σ (y := asRootU Fq A K f) (asRoot_mem Fq A K f))

/-- The Artin-Schreier value `σ y - y ∈ F_q`. -/
noncomputable def asVal (f : A) (σ : Pi1 A K) : Fq := (exists_val Fq A K f σ).choose

theorem asVal_spec (f : A) (σ : Pi1 A K) :
    algebraMap Fq (AlgebraicClosure K) (asVal Fq A K f σ) =
      ((σ (asRootU Fq A K f) : maxUnram A K) : AlgebraicClosure K) - asRoot Fq A K f :=
  (exists_val Fq A K f σ).choose_spec

end Char

section Trace

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

theorem isIntegral_of_root (L : IntermediateField K (AlgebraicClosure K)) {f : A} (y : L)
    (hy : (y : AlgebraicClosure K) ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K)) : IsIntegral A y := by
  have hroot := root_pow_card Fq A K hy
  refine ⟨X ^ Fintype.card Fq - X + C f, asPolyA_monic Fq A f, ?_⟩
  apply Subtype.ext
  simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  push_cast
  rw [hroot]
  simp only [IsScalarTower.algebraMap_apply A K (AlgebraicClosure K)]
  first
    | exact neg_add_eq_zero.mpr rfl
    | (simp; rfl)
    | (rw [IsScalarTower.algebraMap_apply A K L]; simp)

end Trace

section Sheaf

end Sheaf

section Zeta

end Zeta

end ArtinSchreier
end RamanujanPetersson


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

variable {ρ : Representation R G P} {σ : Representation R G Q} {τ : Representation R G T}

lemma IsEquivariant.comp {f : P →ₗ[R] Q} {g : Q →ₗ[R] T} (hg : IsEquivariant σ τ g)
    (hf : IsEquivariant ρ σ f) : IsEquivariant ρ τ (g ∘ₗ f) :=
  isEquivariant_iff.2 fun x v => by simp [hf.apply, hg.apply]

end Higman

end RamanujanPetersson.HattoriStallings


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

/-- **E2(c) map**: `Phi : (E ⊗ M)_{Gf} → Z¹(Γ; M)`, `⟦c ⊗ m⟧ ↦ (g ↦ c(g) · m)`. -/
def Phi : Representation.Coinvariants ((eRep (Λ := Λ) π Γ).tprod τ) →ₗ[Λ] Z1 (τ.comp π) Γ :=
  Representation.Coinvariants.lift _ (phi0 π Γ τ) (phi0_inv π Γ τ)

theorem Phi_mk_tmul (c : Z1 (regRep Λ π) Γ) (m : M) (g : Γ) :
    (Phi π Γ τ (Representation.Coinvariants.mk _ (c ⊗ₜ m)) : Γ → M) g =
      τ.asAlgebraHom ((c : Γ → MonoidAlgebra Λ Gf) g) m := rfl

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

section Pi

variable (ι : Type)

theorem assemble_apply [Fintype ι] [DecidableEq ι] (c : ι → Z1 (regRep Λ π) Γ) (g : Γ) (i : ι) :
    (assemble π Γ ι c : Γ → ι → MonoidAlgebra Λ Gf) g i = (c i : Γ → MonoidAlgebra Λ Gf) g := by
  rw [assemble, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  exact (Finset.sum_pi_single i (fun j => (c j : Γ → MonoidAlgebra Λ Gf) g) Finset.univ).trans
    (if_pos (Finset.mem_univ i))

end Pi

section QMap

end QMap

section Comb

end Comb

section Iso

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

theorem Phi_mk_Theta [Fintype M] (c : M → Z1 (regRep Λ π) Γ) (g : Γ) :
    (Phi π Γ τ (Representation.Coinvariants.mk _ (Theta Λ π Γ M c)) : Γ → M) g =
      qMap τ (fun m => (c m : Γ → MonoidAlgebra Λ Gf) g) := by
  rw [Theta_apply, map_sum, map_sum, Submodule.coe_sum, Finset.sum_apply, qMap_apply]
  rfl

/-- **E2(c), surjectivity**: every cocycle `Γ → M` is `Phi` of a coinvariant class. -/
theorem Phi_surjective [Finite Λ] [Finite Gf] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
    (hall : H2All Λ G Γ l N) (hπ : IsOpen (π.ker : Set G)) : Function.Surjective (Phi π Γ τ) := by
  classical
  haveI := Fintype.ofFinite M
  have := finite_A Λ Gf
  intro z
  obtain ⟨C, hC⟩ := z1Map_surjective_of_all (piRep Λ π M) (τ.comp π) Γ hall (nsmul_eq_zero_of_cast hΛ)
    (isOpen_piRep_ker π M hπ) (qMap τ) (qMap_equiv π τ) (fun m => ⟨Pi.single m 1, qMap_single τ m⟩) z
  refine ⟨Representation.Coinvariants.mk _ (Theta Λ π Γ M fun m => projZ1 π Γ M m C),
    Subtype.ext (funext fun g => ?_)⟩
  rw [Phi_mk_Theta, ← hC]
  rfl

end Iso

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Cx =====
section

/-!
# S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model

For a representation `ρ` of `G` with open kernel, `Γ ≤ G` and boundary subgroups `I : S → Subgroup G`, the cone
complex `K(M) : M → Z¹(Γ; M) × (S → M) → Π_s Z¹(Γ ⊓ I s; M)` (`cx0`, `cx1`; `cx1_comp_cx0`), natural in the
coefficients (`cx0_natural`, `cx1_natural`). At `ρ = regRep Λ π` (`A = Λ[Gf]`) the right `Gf`-actions are the
naturality maps of right multiplication, so `d0 = cx0`, `d1 = cx1` are `Gf`-equivariant (`d0_equiv`, `d1_equiv`) and
the terms `A`, `E_Γ × A^S`, `Π_s E_s` are projective once the `E`'s are (`isProj_rho1`, `isProj_rho2`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings

noncomputable section

section Generic

end Generic

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  (hπ : IsOpen (π.ker : Set G))

theorem d1_equiv : RamanujanPetersson.HattoriStallings.IsEquivariant (rho1 Λ π Γ S) (rho2 Λ π Γ I) (d1 Λ π Γ I hπ) := fun h =>
  (cx1_natural (regRep Λ π) (regRep Λ π) Γ I (isOpen_regRep_ker π hπ) (isOpen_regRep_ker π hπ)
    (LinearMap.mulRight Λ (single h⁻¹ 1)) (mulRight_regRep π _))

end Model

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

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]
variable {ρ : Representation R G P} {σ : Representation R G Q}

lemma isEquivariant_avg (f : P →ₗ[R] Q) : IsEquivariant ρ σ (avg ρ σ f) := by
  refine isEquivariant_iff.2 fun x v => ?_
  rw [avg_apply, avg_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ (fun g => ?_)
  simp only [Equiv.coe_mulLeft]
  rw [rep_apply_apply ρ, rep_apply_apply σ, show x * (x⁻¹ * g) = g by group,
    show (x⁻¹ * g)⁻¹ = g⁻¹ * x by group]

end Avg

section SES

end SES

section Perm

end Perm

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_HattoriStallings_Twisted =====
section

/-!
# Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change

* `trace_inv_comp_eq_sum`, `trace_inv_comp_eq_card_mul_hs`:
  `Tr_R (ρ γ⁻¹ ∘ φ) = ∑_h hsFun (h⁻¹ γ h) = |Z(γ)| · hs φ [γ]` (`trace_eq_card_mul_hs_one` for `γ = 1`).
* `trace_coinvMap_tprod` (SGA 4½ *Rapport*, twisted trace formula): on the coinvariants
  `(P ⊗ M)_G = P ⊗_{R[G]} M`, `Tr (φ ⊗ ψ) = ∑_g hsFun E φ g · Tr (τ g⁻¹ ∘ ψ) = ∑_c hs φ c · χ_ψ c`.
* `hs_baseChange`: `hs` commutes with base change `R → A` (e.g. reduction `ZMod (ℓ^n) → ZMod (ℓ^m)`).
* `hs_conj`: invariance under equivariant isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section TraceRel

end TraceRel

section Coinv

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {V : Type*} [AddCommGroup V] [Module R V]

lemma coinvMap_mk (θ : Representation R G V) (F : V →ₗ[R] V) (hF : IsEquivariant θ θ F) (x : V) :
    coinvMap θ F hF (Representation.Coinvariants.mk θ x) = Representation.Coinvariants.mk θ (F x) :=
  rfl

end Coinv

section Twisted

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {M : Type*} [AddCommGroup M] [Module R M] {τ : Representation R G M}

variable [Module.Free R P] [Module.Finite R P] [Module.Free R M] [Module.Finite R M]

open Classical in
/-- The class function `[g] ↦ Tr_R (τ g⁻¹ ∘ ψ)`. -/
noncomputable def twChar (τ : Representation R G M) (ψ : M →ₗ[R] M) : ConjClasses G → R :=
  fun c => trace R M (τ (ConjClasses.mk_surjective c).choose⁻¹ ∘ₗ ψ)

end Twisted

section BaseChange

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}
variable (A : Type*) [CommRing A] [Algebra R A]

/-- Base change of a representation along `R → A`. -/
noncomputable def repBaseChange (ρ : Representation R G P) : Representation A G (A ⊗[R] P) :=
  (Module.End.baseChangeHom R A P).toMonoidHom.comp ρ

@[simp] lemma repBaseChange_apply (g : G) : repBaseChange A ρ g = (ρ g).baseChange A := rfl

variable {A}

lemma IsEquivariant.baseChange {φ : P →ₗ[R] P} (hφ : IsEquivariant ρ ρ φ) :
    IsEquivariant (repBaseChange A ρ) (repBaseChange A ρ) (φ.baseChange A) := fun g => by
  rw [repBaseChange_apply, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hφ g]

lemma IsHigman.baseChange {E : P →ₗ[R] P} (hE : IsHigman ρ E) :
    IsHigman (repBaseChange A ρ) (E.baseChange A) := by
  have h1 : ∑ h : G, (ρ h ∘ₗ E ∘ₗ ρ h⁻¹).baseChange A =
      (∑ h : G, ρ h ∘ₗ E ∘ₗ ρ h⁻¹).baseChange A :=
    (map_sum (LinearMap.baseChangeHom R A P P) _ _).symm
  have hE' : ∑ h : G, ρ h ∘ₗ E ∘ₗ ρ h⁻¹ = LinearMap.id := hE
  rw [hE', LinearMap.baseChange_id] at h1
  show ∑ h : G, repBaseChange A ρ h ∘ₗ E.baseChange A ∘ₗ repBaseChange A ρ h⁻¹ = LinearMap.id
  rw [← h1]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [repBaseChange_apply, repBaseChange_apply, LinearMap.baseChange_comp,
    LinearMap.baseChange_comp]

variable [Module.Free R P] [Module.Finite R P]

lemma hsFun_baseChange (E φ : P →ₗ[R] P) (g : G) :
    hsFun (repBaseChange A ρ) (E.baseChange A) (φ.baseChange A) g =
      algebraMap R A (hsFun ρ E φ g) := by
  rw [hsFun, hsFun, repBaseChange_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp, LinearMap.trace_baseChange]

end BaseChange

section Conj

end Conj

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

end Conj

section Frob

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N] (ρ : Representation k G M) (Γ : Subgroup G) [hΓ : Γ.Normal] {S : Type} (I : S → Subgroup G) (ψ : G) (t : S → S) (h : S → Γ)

variable (hρ : IsOpen (ρ.ker : Set G))

/-- Frobenius commutes with `d¹`. -/
theorem cx1_frob (hI : BdryCompat Γ I ψ t h) :
    cx1 ρ Γ I hρ ∘ₗ frob1 ρ Γ ψ t h = frob2 ρ Γ I ψ t h hI ∘ₗ cx1 ρ Γ I hρ := by
  refine LinearMap.ext fun p => funext fun s => Subtype.ext (funext fun g => ?_)
  simp only [LinearMap.comp_apply, cx1_apply, frob1_fst, frob1_snd, frob2_apply, conjMap_apply]
  have hgΓ : (g : G) ∈ Γ := (Subgroup.mem_inf.1 g.2).1
  have F1 : ∀ y, ρ (g : G) (ρ ψ y) =
      ρ ψ (ρ (conjSub ψ (conj_mem_normal Γ ψ) (⟨g.1, hgΓ⟩ : Γ) : G) y) := fun y =>
    (rho_conjSub ρ ψ (conj_mem_normal Γ ψ) ⟨g.1, hgΓ⟩ y).symm
  have F2 : ∀ z, ρ (ψ * (h s : G)) z = ρ ψ (ρ (h s : G) z) := fun z => by rw [map_mul]; rfl
  have F3 : ∀ y, ρ (h s : G) (ρ (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) g : G) y) =
      ρ (conjSub ψ (conj_mem_normal Γ ψ) (⟨g.1, hgΓ⟩ : Γ) : G) (ρ (h s : G) y) := fun y => by
    have e : (h s : G) * ((ψ * (h s : G))⁻¹ * (g : G) * (ψ * (h s : G))) = (ψ⁻¹ * (g : G) * ψ) * (h s : G) := by
      group
    calc ρ (h s : G) (ρ (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) g : G) y) =
        ρ ((h s : G) * ((ψ * (h s : G))⁻¹ * (g : G) * (ψ * (h s : G)))) y := by rw [map_mul]; rfl
      _ = ρ (conjSub ψ (conj_mem_normal Γ ψ) (⟨g.1, hgΓ⟩ : Γ) : G) (ρ (h s : G) y) := by rw [e, map_mul]; rfl
  have F4 : ∀ hmem, (p.1 : Γ → M) ⟨(conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) g : G), hmem⟩ =
      (p.1 : Γ → M) ((h s)⁻¹ * conjSub ψ (conj_mem_normal Γ ψ) (⟨g.1, hgΓ⟩ : Γ) * h s) := fun _ =>
    congrArg _ (Subtype.ext (by
      show (ψ * (h s : G))⁻¹ * (g : G) * (ψ * (h s : G)) = (h s : G)⁻¹ * (ψ⁻¹ * (g : G) * ψ) * (h s : G)
      group))
  have F5 := z1_conj ρ p.1 (h s) (conjSub ψ (conj_mem_normal Γ ψ) (⟨g.1, hgΓ⟩ : Γ))
  simp only [map_sub, F2, F3, F4, F5, F1, map_add]
  abel

end Frob

section Model

end Model

section TriMap

end TriMap

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_HattoriStallings_CT =====
section

/-!
# Hattori–Stallings traces, part C: cohomologically trivial modules are projective

The classical statement "a finitely generated cohomologically trivial `ℤ/ℓⁿ[G]`-module is
projective" is false as literally stated (for `G = 1`, `ℤ/ℓ` over `ℤ/ℓ²` is cohomologically trivial
but not projective); the correct form needs the module to be free over `ℤ/ℓⁿ`, and the cohomological
input is only `Ĥ⁰(S, P/𝔪P) = 0` for a Sylow subgroup `S`. We prove it over any local ring `R`
with finite residue field `k` of characteristic `p` (e.g. `R = ZMod (p^n)`):

* `eq_bot_of_no_invariants`: the fixed-point lemma for `p`-groups.
* `isProj_of_isPGroup` (field case): a finite-dimensional representation `M` of a `p`-group `S`
  over a finite field of characteristic `p` with `M^S = N_S M` (i.e. `Ĥ⁰(S, M) = 0`) is projective.
* `IsHigman.of_subgroup`: relative Higman criterion (`[G : S]` invertible).
* `isProj_of_residue`: a free finite `R[G]`-module whose reduction to `k` is projective is projective.
* `isProj_of_sylow`: **main theorem**: `P` free finite over `R`, `S ≤ G` a `p`-subgroup of index
  prime to `p`, and `Ĥ⁰(S, k ⊗ P) = 0`, then `P` is projective over `R[G]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section FixedPoint

end FixedPoint

section FieldCase

end FieldCase

section Relative

end Relative

section Lift

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}

lemma avg_baseChange (A : Type*) [CommRing A] [Algebra R A] (f : P →ₗ[R] P) :
    (avg ρ ρ f).baseChange A = avg (repBaseChange A ρ) (repBaseChange A ρ) (f.baseChange A) := by
  have h1 : (∑ h : G, ρ h ∘ₗ f ∘ₗ ρ h⁻¹).baseChange A =
      ∑ h : G, (ρ h ∘ₗ f ∘ₗ ρ h⁻¹).baseChange A :=
    map_sum (LinearMap.baseChangeHom R A P P) _ _
  rw [avg, avg, h1]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [repBaseChange_apply, repBaseChange_apply, LinearMap.baseChange_comp,
    LinearMap.baseChange_comp]

end Lift

section Main

end Main

end RamanujanPetersson.HattoriStallings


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
/-- The `Gf`-representations on the terms of `PC` (right multiplication on `A`). -/
def ρPC : ∀ i, Representation Λ Gf (PC Λ π Γ I i) :=
  triRep (rRep Λ Gf) (rho1 Λ π Γ S) (rho2 Λ π Γ I)

section Hyps

end Hyps

section Iso

end Iso

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_CxH =====
section

/-!
# S4-PD (5), E3: the cohomology of the cone complex

For the cone complex `K(M) : M → Z¹(Γ; M) × M^S → Π_s Z¹(Γ ⊓ I s; M)` (`cx0`, `cx1`):
* `H⁰(K) = 0` when `S` is nonempty (`cx0_injective`, `ker_cx0`);
* `ker d¹ ≃ Z1c` (`kerEquivZ1c`), carrying `im d⁰` onto `B1c` (`map_range_cx0`), hence
  `im d⁰ = B1c` inside `Z1c` (`cx0c`, `range_cx0c`), so `H¹(K) ≃ H1c ρ Γ I` (`h1Equiv`), the compactly supported `H¹` of S4-CurveCoh;
* `H²(K) := coker d¹` (`H2K`), identified with the cone `H²` in E4.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- `ker d¹ ≃ Z1c`. -/
def kerEquivZ1c : LinearMap.ker (cx1 ρ Γ I hρ) ≃ₗ[k] Z1c ρ Γ I :=
  LinearEquiv.ofLinearMap (kerToZ1c ρ Γ I hρ) (z1cToKer ρ Γ I hρ) (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ => rfl)

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_CdSub =====
section

/-!
# S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)

`Δ ≤ π₁^geo` closed. `E₀' := K_U^Δ ⊇ constFieldU`, `Gal(K_U/E₀') ≅ Δ` (closed: infinite Galois correspondence;
homeomorphism: compact to Hausdorff), and `hypL_of_field` applies to `K_U / E₀'`:
* C1: `isC1_subfield` (a subfield of an algebraic extension containing a C1 field is C1) with Tsen
  (`isC1_constFieldU`), giving `allC1_of_le`;
* Kummer closure: `kumClosure_of_picDiv_of_le` (from `PicDivU`).
Results: `hypL_of_closed`, **`h2_closed_eq_zero`** (`H²(Δ, M) = 0` for finite `lⁿ`-torsion `M` with open kernel),
`inertia_isClosed` (the inertia group `Q.inertia (Pi1 A K)` of a prime of the pro-chart is closed) and
`inertia_inf_isClosed` (so `I_s ∩ π₁^geo` is a closed subgroup of `π₁^geo`).
No local ramification theory is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Tsen RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh Topology

section Closed

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K] {p : ℕ} [Fact p.Prime] [CharP K p] (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [Algebra.IsAlgebraic (RatFunc Fq) K]

set_option synthInstance.maxHeartbeats 400000 in
theorem fixEquiv_continuous (E₀ : IntermediateField K (maxUnram A K)) (Δ : Subgroup (Pi1 A K))
    (h : E₀.fixingSubgroup = Δ) : Continuous (fixEquiv A E₀ Δ h) := by
  refine continuous_of_continuousAt_one (fixEquiv A E₀ Δ h) ?_
  intro s hs
  rw [map_one] at hs
  rw [Filter.mem_map]
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff E₀ (maxUnram A K) s).1 hs
  have := hF
  let b := Module.finBasis E₀ F
  let W : Set Δ := Subtype.val ⁻¹' ⋂ i, (fixElt A K (b i : maxUnram A K) : Set (Pi1 A K))
  have hW : IsOpen W :=
    continuous_subtype_val.isOpen_preimage _ (isOpen_iInter_of_finite fun i => fixElt_isOpen A K _)
  have h1 : (1 : Δ) ∈ W :=
    show ((1 : Δ) : Pi1 A K) ∈ ⋂ i, (fixElt A K (b i : maxUnram A K) : Set (Pi1 A K)) from
      Set.mem_iInter.2 fun i => (fixElt A K _).one_mem
  refine Filter.mem_of_superset (hW.mem_nhds h1) ?_
  intro σ hσ
  have hσ' : ∀ i, (σ : Pi1 A K) (b i : maxUnram A K) = (b i : maxUnram A K) := fun i =>
    (Set.mem_iInter.1 (show (σ : Pi1 A K) ∈ ⋂ i, (fixElt A K (b i : maxUnram A K) : Set (Pi1 A K)) from hσ)) i
  apply hFs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hlin : (fixEquiv A E₀ Δ h σ).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap :=
    b.ext fun i => hσ' i
  exact LinearMap.congr_fun hlin ⟨x, hx⟩

end Closed

section Inertia

end Inertia

end RamanujanPetersson.CdOne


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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] (D : Subgroup Gf)

variable [Fintype D]

/-- (F1) in existence form. -/
theorem exists_eq_nrmS_mul_of_inv (a : MonoidAlgebra Λ Gf) (ha : ∀ d ∈ D, single d (1 : Λ) * a = a) :
    ∃ u : MonoidAlgebra Λ Gf, a = nrmS Λ D * u := by
  classical
  exact ⟨_, eq_nrmS_mul_of_inv D a ha⟩

end Free

section Coinv

end Coinv

section Cob

end Cob

end

end PerfectCx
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

variable {N : ℕ} [NeZero N]

/-- (Ldet) from `LocGen`. -/
theorem ldet_of_locGen {Δ K I' : Subgroup G} (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1) {τ : K}
    (h : LocGen K I' N τ) (hN : (N : Λ) = 0) (e : Z1 (regRep Λ π) Δ)
    (h0 : (e : Δ → MonoidAlgebra Λ Gf) ⟨τ, ((hK τ).1 τ.2).1⟩ = 0) (j : Δ) (hj : π j = 1) :
    (e : Δ → MonoidAlgebra Λ Gf) j = 0 :=
  h.eq_zero (nsmul_alg hN) _ (resK_lc π Δ K hK e) (resK_add π Δ K hK e) h0 ⟨j, (hK j).2 ⟨j.2, hj⟩⟩

end Loc

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Top =====
section

/-!
# S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact

* `cokRep f`, `cokMk f`: the representation on `coker f` for an intertwining map `f`, and `W → coker f`.
* `coinvCokEquiv`: `((W ⊗ M)_G) / im (V ⊗ M)_G ≃ (coker f ⊗ M)_G` (right exactness of `(· ⊗ M)_G`).
* `topEquiv`: for the perfect complex, `H²(K(M)) = coker d¹_K ≃ (C ⊗ M)_{Gf}` with `C := coker d¹` on `P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra Representation TensorProduct

noncomputable section

section RExact

variable {k G : Type} [CommRing k] [Group G] {V W M : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup M] [Module k M] {σ : Representation k G V} {ρ : Representation k G W}
  (f : IntertwiningMap σ ρ) (τ : Representation k G M)

theorem range_le_ker_cokB : LinearMap.range f.toLinearMap ≤ LinearMap.ker (cokB f τ) := by
  intro x hx
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hx
  refine LinearMap.mem_ker.2 (LinearMap.ext fun m => ?_)
  rw [cokB_apply, LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (LinearMap.mem_range.2 ⟨Coinvariants.mk _ (v ⊗ₜ m), rfl⟩)

end RExact

section Top

end Top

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

variable {A K}

/-- **T5.** The unit-derivative criterion: `K(roots of G)` is a finite Galois extension unramified over `A`. -/
theorem udField_mem_unramSet {G : A[X]} (hG : G.Monic) (u : Aˣ)
    (hu : ∀ y : AlgebraicClosure K, aeval y G = 0 →
      y * aeval y (derivative G) = algebraMap A (AlgebraicClosure K) (u : A)) :
    udField A K G ∈ unramSet A K := by
  have : IsGalois K (udField A K G) := IsGalois.of_separable_splitting_field (ud_separable u hu)
  refine ⟨inferInstance, inferInstance, fun Q hQ => ?_⟩
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  let L := udField A K G
  let S := integralClosure A L
  let ι : L →ₐ[A] AlgebraicClosure K := (IntermediateField.val L).restrictScalars A
  let φ : S →ₐ[A] AlgebraicClosure K := ι.comp (integralClosure A L).val
  have hι : Function.Injective ι := fun x y h => Subtype.ext h
  have hφ : Function.Injective φ := fun x y h => Subtype.ext (Subtype.ext h)
  have hrootS : ∀ s : S, aeval (φ s) G = 0 → aeval s G = 0 := fun s hs =>
    hφ (by rw [← aeval_algHom_apply, map_zero]; exact hs)
  have hunitS : ∀ s : S, aeval (φ s) G = 0 → s * aeval s (derivative G) = algebraMap A S (u : A) :=
    fun s hs => hφ (by rw [map_mul, ← aeval_algHom_apply, AlgHom.commutes]; exact hu _ hs)
  -- every root `z ∈ L` is fixed by `τ`
  have hfixL : ∀ z : L, aeval (ι z) G = 0 → τ z = z := by
    intro z hz'
    have hz : aeval z G = 0 := hι (by rw [← aeval_algHom_apply, map_zero]; exact hz')
    have hτz : aeval (τ z) G = 0 := by
      have h := aeval_algHom_apply (((τ : L →ₐ[K] L)).restrictScalars A) z G
      rw [hz, map_zero] at h
      exact h
    have hint : IsIntegral A z := ⟨G, hG, by rw [← aeval_def]; exact hz⟩
    let a : S := ⟨z, hint⟩
    obtain ⟨b, hbdef⟩ : ∃ b : S, b = τ • a := ⟨_, rfl⟩
    have ha : aeval (φ a) G = 0 := hz'
    have hb : aeval (φ b) G = 0 := by
      rw [hbdef]
      show aeval (ι (τ z)) G = 0
      rw [aeval_algHom_apply, hτz, map_zero]
    by_contra hne
    have hba : b ≠ a := by
      intro h
      rw [hbdef] at h
      exact hne (congrArg Subtype.val h)
    have hra : (G.map (algebraMap A S)).IsRoot a := by
      rw [IsRoot.def, eval_map_algebraMap]; exact hrootS a ha
    have hrb : (G.map (algebraMap A S)).IsRoot b := by
      rw [IsRoot.def, eval_map_algebraMap]; exact hrootS b hb
    obtain ⟨G1, hG1⟩ := dvd_iff_isRoot.2 hra
    have hrb1 : G1.IsRoot b := by
      have h := hrb
      rw [IsRoot.def, hG1, eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hba)
    obtain ⟨G2, hG2⟩ := dvd_iff_isRoot.2 hrb1
    have hder : eval a (derivative (G.map (algebraMap A S))) = (a - b) * eval a G2 := by
      rw [hG1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, hG2,
        eval_mul, eval_sub, eval_X, eval_C]
    have hd : eval a (derivative (G.map (algebraMap A S))) = aeval a (derivative G) := by
      rw [derivative_map, eval_map_algebraMap]
    have hkey : (a - b) * (a * eval a G2) = algebraMap A S (u : A) := by
      rw [← hunitS a ha, ← hd, hder]; ring
    have hunit : IsUnit (a - b) := by
      have h : IsUnit (algebraMap A S (u : A)) := u.isUnit.map _
      rw [← hkey] at h
      exact isUnit_of_mul_isUnit_left h
    have hmem : a - b ∈ Q := by
      have h : τ • a - a ∈ Q := AddSubgroup.mem_inertia.1 hτ a
      rw [← hbdef] at h
      rw [← neg_sub]
      exact Q.neg_mem h
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hmem hunit)
  refine AlgEquiv.ext fun z => AlgHom.congr_fun (IntermediateField.adjoin_algHom_ext (F := K)
    (φ₁ := (τ : L →ₐ[K] L)) (φ₂ := AlgHom.id K L) fun y hy => ?_) z
  have h := (mem_rootSet.1 hy).2
  rw [aeval_map_algebraMap] at h
  exact hfixL ⟨y, IntermediateField.subset_adjoin K _ hy⟩ h

end Unr

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResFrob =====
section

/-!
# S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees

* `isUnit_of_pow_eq_self`, `card_le_of_pow_eq`: elementary facts on `d ^ n = d`.
* `exists_frob_mem` (abstract, profinite `H` with invariants `A'`): some `h ∈ H` acts as `x ↦ x^(p^k)` modulo `P`.
* `exists_frob_level`: at the pro-chart, for a level `L` on whose ring `y^(p^k) ≡ y` modulo `P`.
* `mem_fix_sup`, `mem_fix_constLevel`: such an `h` fixes `L ⊔ K(𝔽_{p^k})`.
* `card_quot_sup_le`: the residue field of `L ⊔ K(𝔽_{p^k})` under `P` has at most `p^k` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section AbsFrob

end AbsFrob

section AbsFrobFix

variable {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [TopologicalSpace G]
  (H : Subgroup G) [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul H B]

/-- `exists_frob_mem` with `A' = B^H`. -/
theorem exists_frob_mem_fix {R0 : Type*} [CommRing R0] [Algebra R0 B] [SMulCommClass G R0 B]
    (P : Ideal B) [P.IsPrime] (p k : ℕ) [ExpChar (B ⧸ P) p] [PerfectRing (B ⧸ P) p]
    (hk : ∀ b : B, (∀ h ∈ H, h • b = b) → b ^ (p ^ k) - b ∈ P) :
    ∃ h ∈ H, ∀ b : B, h • b - b ^ (p ^ k) ∈ P := by
  haveI : Algebra.IsInvariant (FixedPoints.subalgebra R0 B H) B H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨h, hh⟩ := exists_frob_mem (A' := FixedPoints.subalgebra R0 B H) H P p k
    (fun a => hk (a : B) fun σ hσ => (a.2 : ∀ g : H, g • (a : B) = a) ⟨σ, hσ⟩)
  exact ⟨h, h.2, hh⟩

end AbsFrobFix

section Chart

/-! ## Fixed levels of one element -/

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtLpsi_BrH1c =====
section

/-!
# S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`

* **`mapH1cEquiv`**: an equivariant linear equivalence `M ≃ₗ N` gives `H1c ρ Γ I ≃ₗ H1c ρ' Γ I`
  (`mapH1c` both ways).
* **`bridgeEquiv`** `: L_ψ(f)_η̄ ≃ₗ[Λ] Λ` (from `bridgeStalk`) intertwines the fibre representation with
  S4-ArtinSchreier's `lpsi f` (**`fibRep_eq_of_aut`**, **`isEquivariant_of_aut`**, generic in the sheaf and the
  stalk isomorphism; **`isEquivariant_bridge`**).
* **`h1cLpsiEquiv`**: for an open `j : U = Spec A ⟶ P¹_k` (`A` noetherian, integrally closed, an `F_q`-algebra,
  `K = Frac A`), `H¹_c(U, L_ψ(f)) ≃ₗ[Λ] H1c(lpsi f, ⊤, inertia at the boundary)` through S4-EtLin's `h1cEquivL`
  on `CurveHn.P1.cptOf j`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section MapEquiv

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {ρ : Representation k G M} {ρ' : Representation k G N} (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- **`H¹_c` of isomorphic representations.** -/
def mapH1cEquiv {e : M ≃ₗ[k] N} (he : CurveCoh.IsEquivariant ρ ρ' e.toLinearMap) :
    CurveCoh.H1c ρ Γ I ≃ₗ[k] CurveCoh.H1c ρ' Γ I :=
  LinearEquiv.ofLinearMap (CurveCoh.mapH1c Γ I he) (CurveCoh.mapH1c Γ I (isEquivariant_symm he))
    (Submodule.linearMap_qext _ (LinearMap.ext fun p => by
      change CurveCoh.mapH1c Γ I he (CurveCoh.mapH1c Γ I (isEquivariant_symm he) (CurveCoh.H1c.mk ρ' Γ I p)) =
        CurveCoh.H1c.mk ρ' Γ I p
      rw [CurveCoh.mapH1c_mk, CurveCoh.mapH1c_mk]
      congr 1
      apply Subtype.ext
      simp [CurveCoh.pushc_apply]))
    (Submodule.linearMap_qext _ (LinearMap.ext fun p => by
      change CurveCoh.mapH1c Γ I (isEquivariant_symm he) (CurveCoh.mapH1c Γ I he (CurveCoh.H1c.mk ρ Γ I p)) =
        CurveCoh.H1c.mk ρ Γ I p
      rw [CurveCoh.mapH1c_mk, CurveCoh.mapH1c_mk]
      congr 1
      apply Subtype.ext
      simp [CurveCoh.pushc_apply]))

theorem mapH1cEquiv_apply {e : M ≃ₗ[k] N} (he : CurveCoh.IsEquivariant ρ ρ' e.toLinearMap)
    (x : CurveCoh.H1c ρ Γ I) : mapH1cEquiv Γ I he x = CurveCoh.mapH1c Γ I he x := rfl

end MapEquiv

section Bridge

end Bridge

section H1c

end H1c

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_Lefschetz_BlockGrp =====
section

/-!
# S4-Lefschetz, L3d3a: the block subgroup `H_ω`

For `g` whose inverse acts on constants as `x ↦ x ^ (q ^ m)` (e.g. `g = c0⁻¹ (φ⁻¹)^m`, `ginv_apply`), a finite
quotient `π : π₁ → Gf` and a primitive `((q^m)^|Gf| - 1)`-th root of unity `ζ` in `K_U`:
`blkH π g ζ hζ = {x | ∃ k : ℤ, π x = π g ^ k ∧ x ζ = g ^ k ζ}` is an open subgroup (`isOpen_blkH`) containing `g`
(`g_mem_blkH`) with `blkH ⊓ π₁^geo = π₁^geo ⊓ ker π` (`mem_blkH_geo_iff`), and it fixes `𝔽_{q^m}` (`blkH_fix`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh GalCover

section BlockGrp

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

variable {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (g : Pi1 A K) (ζ : maxUnram A K)

/-- `H_ω` is open (it contains `ker π ∩ Stab ζ`). -/
theorem isOpen_blkH {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N) (hπ : IsOpen (π.ker : Set (Pi1 A K))) :
    IsOpen (blkH π g ζ hζ : Set (Pi1 A K)) :=
  Subgroup.isOpen_mono (ker_inf_le_blkH π g ζ hζ)
    (by rw [Subgroup.coe_inf]; exact hπ.inter (fixElt_isOpen A K ζ))

end BlockGrp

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

/-! ## The map -/

theorem resEvc_mem_B1c (hJ : InertiaLift Γ H I J π xT)
    {p : (Γ → coindV H.subtype σ) × (S → coindV H.subtype σ)} (hp : p ∈ B1c (pushRep H σ) Γ I) :
    resEvc Γ H σ π xT p ∈ B1c σ (geoU Γ H) J := by
  obtain ⟨hz, F, hF, hF'⟩ := (mem_B1c _ _ _ p).mp hp
  refine (mem_B1c _ _ _ _).mpr ⟨resEvc_mem_Z1c Γ H σ I J π xT hJ hz, (F : G → M) 1, fun h => ?_, fun t => ?_⟩
  · change ((p.1 (geoToΓ Γ H h) : coindV H.subtype σ) : G → M) 1 = _
    rw [hF]
    change (F : G → M) (1 * ((h : H) : G)) - (F : G → M) 1 = σ h ((F : G → M) 1) - (F : G → M) 1
    rw [one_mul, coind_apply_of_mem]
  · change ((p.2 (π t) : coindV H.subtype σ) : G → M) (xT t) -
      ((p.1 (xT t) : coindV H.subtype σ) : G → M) 1 = (F : G → M) 1
    rw [hF', hF]
    change (F : G → M) (xT t) - ((F : G → M) (1 * (xT t : G)) - (F : G → M) 1) = (F : G → M) 1
    rw [one_mul]
    abel

/-- Shapiro on relative cocycles. -/
def shapiroZ1c (hJ : InertiaLift Γ H I J π xT) : Z1c (pushRep H σ) Γ I →ₗ[k] Z1c σ (geoU Γ H) J :=
  (resEvc Γ H σ π xT).restrict fun _ hp => resEvc_mem_Z1c Γ H σ I J π xT hJ hp

/-! ## Injectivity -/

/-! ## Surjectivity -/

theorem betaVal_eq (hJ : InertiaLift Γ H I J π xT) (hT : DCover Γ H I π xT) (hD : DDisj Γ H I π xT)
    {q : (geoU Γ H → M) × (T → M)} (hq : q ∈ Z1c σ (geoU Γ H) J) {s : S} {y : Γ} {t : T}
    {h : geoU Γ H} {g : Γ} (ht : π t = s) (hg : (g : G) ∈ I s) (hy : (y : G) = ((h : H) : G) * xT t * g) :
    betaVal Γ H σ I π xT hT q s y = σ (h : H) (q.2 t) - q.1 h := by
  have h1 := Classical.choose_spec (hT s y)
  have h2 := Classical.choose_spec h1.2
  have h3 := Classical.choose_spec h2
  exact beta_indep Γ H σ I J π xT hJ hD hq h1.1 h3.1 h3.2 ht hg hy

theorem bdryFun_equiv (hJ : InertiaLift Γ H I J π xT) (hT : DCover Γ H I π xT) (hD : DDisj Γ H I π xT)
    {c : Γ → coindV H.subtype σ} (hz : c ∈ Z1 (pushRep H σ) Γ) {q : (geoU Γ H → M) × (T → M)}
    (hq : q ∈ Z1c σ (geoU Γ H) J) (hres : ∀ h, resEv Γ H σ c h = q.1 h) (s : S) :
    EquivOnΓ Γ H σ (fun y => ((c y : coindV H.subtype σ) : G → M) 1 + betaVal Γ H σ I π xT hT q s y) := by
  intro h1 y y' hy'
  have hhΓ : (h1 : G) ∈ Γ := by
    have : (h1 : G) = y' * (y : G)⁻¹ := by rw [hy']; group
    rw [this]; exact Γ.mul_mem y'.2 (Γ.inv_mem y.2)
  let u : geoU Γ H := ⟨h1, Subgroup.mem_subgroupOf.mpr hhΓ⟩
  obtain ⟨t, ht, h, g, hg, hy⟩ := hT s y
  have hy2 : (y' : G) = (((u * h : geoU Γ H) : H) : G) * xT t * g := by
    rw [hy', hy]
    show (h1 : G) * (((h : H) : G) * xT t * g) = (h1 : G) * ((h : H) : G) * xT t * g
    group
  have hyy : y' = geoToΓ Γ H u * y := Subtype.ext hy'
  have key := Z1_coind_apply Γ H σ hz (geoToΓ Γ H u) y 1
  rw [← hyy, one_mul, geoToΓ_coe, coind_apply_of_mem] at key
  have hcoc := ((mem_Z1 _ _ _).mp ((mem_Z1c _ _ _ q).mp hq).1).2 u h
  show ((c y' : coindV H.subtype σ) : G → M) 1 + betaVal Γ H σ I π xT hT q s y' =
    σ (u : H) (((c y : coindV H.subtype σ) : G → M) 1 + betaVal Γ H σ I π xT hT q s y)
  rw [key, show ((c (geoToΓ Γ H u) : coindV H.subtype σ) : G → M) 1 = q.1 u from hres u,
    betaVal_eq Γ H σ I J π xT hJ hT hD hq ht hg hy2, betaVal_eq Γ H σ I J π xT hJ hT hD hq ht hg hy, hcoc,
    Subgroup.coe_mul, ← rep_mul_apply σ, map_add, map_sub]
  abel

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockIso =====
section

/-!
# S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module

Generic groups. `π : G →* Gf`, subgroups `Γ ≤ G'` and `H` of `G` with `H ∩ Γ = Γ ∩ ker π` (`hHΓ`) and
`G' = H Γ` (`hcov`: every `y ∈ G'` has some `c ∈ Γ` with `y c⁻¹ ∈ H`). `P := π(Γ)`, block `ω = P a`.
`N = coindV (H.subgroupOf G').subtype σH` for a trivial `σH`: functions `f : G' → Λ` with `f (h y) = f y`.
* `kap π hcov y = π c` for any `c ∈ Γ` with `y c⁻¹ ∈ H` (`kap_eq`), `kap_mul_left`, `kap_mul_right`;
* `qB : Λ[Gf] → N`, `qB F y = F.coeff ((kap y)⁻¹ a)`; `jB : N → Λ[Gf]`;
* `qB_jB : qB (jB f) = f`, `jB_qB : jB (qB F) = eB P (blk P a) F`;
* `qB_left`: `qB (single (π x) 1 * F) = coind x (qB F)` for `x ∈ Γ`;
* `qB_frob`: if `ψ = c0 g` (`c0 ∈ Γ`, `g ∈ H`, `π g = a γ⁻¹ a⁻¹`) then
  `qB (single (π ψ) 1 * F * single γ 1) = coind ψ (qB F)`;
* `map_mem_normalizer`: `π x` normalizes `π(Γ)` for `Γ` normal.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Lefschetz

open MonoidAlgebra Representation

section BlockIso

variable {k : Type*} [CommRing k] {Gf : Type} [Group Gf] {G : Type} [Group G]
  (π : G →* Gf) {Γ H G' : Subgroup G}

variable (σH : Representation k (H.subgroupOf G') k)

theorem qB_apply (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
    (hσ : ∀ h, σH h = 1) (a : Gf) (F : MonoidAlgebra k Gf) (y : G') :
    (qB π σH hHΓ hcov hσ a F : G' → k) y = F.coeff ((kap π hcov y)⁻¹ * a) := rfl

theorem qB_jB [Finite Gf] (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
    (hσ : ∀ h, σH h = 1) (hΓ : Γ ≤ G') (a : Gf) (f : coindV (H.subgroupOf G').subtype σH) :
    qB π σH hHΓ hcov hσ a (jB π σH hΓ a f) = f := by
  refine Subtype.ext (funext fun y => ?_)
  show (jB π σH hΓ a f).coeff ((kap π hcov y)⁻¹ * a) = (f : G' → k) y
  have hz : a * ((kap π hcov y)⁻¹ * a)⁻¹ ∈ Γ.map π := by
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    exact kap_mem π hcov y
  rw [coeff_jB, dif_pos hz]
  apply coindV_eq σH hσ f
  obtain ⟨c, hc, hyc, he⟩ := kap_spec π hcov y
  have e1 : π ((yOf π hΓ hz : G') : G) = π c := by
    rw [yOf_map, ← he]
    group
  have h1 : ((yOf π hΓ hz : G') : G) * c⁻¹ ∈ H :=
    (hHΓ _ (Γ.mul_mem (yOf_mem π hΓ hz) (Γ.inv_mem hc))).2 (by rw [map_mul, map_inv, e1, mul_inv_cancel])
  have e2 : ((yOf π hΓ hz : G') : G) * (y : G)⁻¹ =
      (((yOf π hΓ hz : G') : G) * c⁻¹) * ((y : G) * c⁻¹)⁻¹ := by group
  rw [e2]
  exact H.mul_mem h1 (H.inv_mem hyc)

theorem jB_qB [Finite Gf] (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
    (hσ : ∀ h, σH h = 1) (hΓ : Γ ≤ G') (a : Gf) (F : MonoidAlgebra k Gf) :
    jB π σH hΓ a (qB π σH hHΓ hcov hσ a F) = eB (Γ.map π) (blk (Γ.map π) a) F := by
  refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [coeff_jB]
  by_cases hx : a * x⁻¹ ∈ Γ.map π
  · rw [dif_pos hx, coeff_eB_of_eq _ ((blk_eq_iff _).2 hx)]
    show F.coeff ((kap π hcov (yOf π hΓ hx))⁻¹ * a) = F.coeff x
    rw [kap_eq π hHΓ hcov _ (yOf_mem π hΓ hx) (by rw [mul_inv_cancel]; exact H.one_mem), yOf_map]
    congr 1
    group
  · rw [dif_neg hx, coeff_eB_of_ne _ (fun h => hx ((blk_eq_iff _).1 h))]

theorem qB_left (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
    (hσ : ∀ h, σH h = 1) (a : Gf) (x : G') (hx : (x : G) ∈ Γ) (F : MonoidAlgebra k Gf) :
    qB π σH hHΓ hcov hσ a (single (π x) 1 * F) =
      coind (H.subgroupOf G').subtype σH x (qB π σH hHΓ hcov hσ a F) := by
  refine Subtype.ext (funext fun y => ?_)
  show (single (π x) 1 * F).coeff ((kap π hcov y)⁻¹ * a) = F.coeff ((kap π hcov (y * x))⁻¹ * a)
  rw [coeff_single_mul_apply, one_mul, kap_mul_right π hHΓ hcov y x hx]
  congr 1
  group

theorem qB_frob [Γ.Normal] (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
    (hσ : ∀ h, σH h = 1) (a : Gf) (ψ : G') {γ : Gf} {c0 g : G} (hc0 : c0 ∈ Γ) (hg : g ∈ H)
    (hψ : (ψ : G) = c0 * g) (hπg : π g = a * γ⁻¹ * a⁻¹) (F : MonoidAlgebra k Gf) :
    qB π σH hHΓ hcov hσ a (single (π ψ) 1 * F * single γ 1) =
      coind (H.subgroupOf G').subtype σH ψ (qB π σH hHΓ hcov hσ a F) := by
  refine Subtype.ext (funext fun y => ?_)
  show (single (π ψ) 1 * F * single γ 1).coeff ((kap π hcov y)⁻¹ * a) =
    F.coeff ((kap π hcov (y * ψ))⁻¹ * a)
  obtain ⟨c, hc, hyc, he⟩ := kap_spec π hcov y
  have hk : kap π hcov (y * ψ) = π (g⁻¹ * (c * c0) * g) := by
    apply kap_eq π hHΓ hcov _ (by simpa using ‹Γ.Normal›.conj_mem _ (Γ.mul_mem hc hc0) g⁻¹)
    have e : ((y * ψ : G') : G) * (g⁻¹ * (c * c0) * g)⁻¹ = ((y : G) * c⁻¹) * g := by
      rw [Subgroup.coe_mul, hψ]
      group
    rw [e]
    exact H.mul_mem hyc hg
  rw [coeff_mul_single_apply, coeff_single_mul_apply, one_mul, mul_one, hk, he, hψ]
  congr 1
  simp only [map_mul, map_inv, hπg]
  group

end BlockIso

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockCone1 =====
section

/-!
# S4-Lefschetz, L3e1a: the block decomposition of the perfect complex

`P := π(Γ)`, blocks `ω ∈ Blk P` (right cosets `P a`). The block projections `eB P ω` of `Λ[Gf]` are only
`Γ`-equivariant, so they act on the cone terms through `K1pull`/`K2pull` with `φ = id` (`K1self`, `K2self`); `PB ω`
is the resulting termwise endomorphism of `PC`.
* `PB_sum`, `PB_mul`: a complete family of orthogonal idempotents;
* `PB_op`: `op = ρPC γ⁻¹ ∘ frobPC ψ` carries block `ω` to `π(ψ) ω γ` (`blkShift`);
* headline `trace_op_eq_sum_fixed`: `Tr(op | PC^i) = Σ_{ω fixed} Tr(PB ω ∘ op | PC^i)`;
* `jB_left`: `jB` is `Γ`-equivariant (complements `qB_left` of `Def_RP_Lefschetz_BlockIso`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section JB

end JB

section SelfPull

end SelfPull

section Blocks

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

theorem PB_sum : ∀ i, ∑ ω, PB Λ π Γ I ω i = 1
  | 0 => sum_eB (Γ.map π)
  | 1 => by
    show ∑ ω, K1self (regRep Λ π) Γ (S := S) (eB (Γ.map π) ω) (fun x m => eB_regRep π Γ ω x.2 m) = 1
    rw [K1self_sum_eq Finset.univ (sum_eB (Γ.map π)) (fun ω x m => eB_regRep π Γ ω x.2 m) (fun _ _ => rfl)]
    exact K1self_eq_one rfl _
  | 2 => by
    show ∑ ω, K2self (regRep Λ π) Γ I (eB (Γ.map π) ω)
      (fun _ x m => eB_regRep π Γ ω (Subgroup.mem_inf.1 x.2).1 m) = 1
    rw [K2self_sum_eq Finset.univ (sum_eB (Γ.map π))
      (fun ω _ x m => eB_regRep π Γ ω (Subgroup.mem_inf.1 x.2).1 m) (fun _ _ _ => rfl)]
    exact K2self_eq_one rfl _
  | _ + 3 => LinearMap.ext fun _ => rfl

end Blocks

end

end Lefschetz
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

end Homs

section Tri2

end Tri2

section Cone

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) {H G' : Subgroup G}
  (σH : Representation Λ (H.subgroupOf G') Λ)

variable (hΓ : Γ ≤ G') (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
  (hσ : ∀ h, σH h = 1) (a : Gf)

/-- The retraction `PC → KN` (termwise `qB`). -/
def QB : ∀ i, PC Λ π Γ I i →ₗ[Λ] KN Γ I σH i :=
  tri2Map (qB π σH hHΓ hcov hσ a)
    (K1pull (S := S) (regRep Λ π) (σB σH) (downΓh Γ G') (downΓh_cont Γ G') (qB π σH hHΓ hcov hσ a)
      fun x m => qB_left π σH hHΓ hcov hσ a (x : G') (Subgroup.mem_subgroupOf.1 x.2) m)
    (K2pull (regRep Λ π) (σB σH) I (fun s => (I s).subgroupOf G') (downIs Γ I G') (downIs_cont Γ I G')
      (qB π σH hHΓ hcov hσ a)
      fun _ x m => qB_left π σH hHΓ hcov hσ a (x : G') (Subgroup.mem_subgroupOf.1 (Subgroup.mem_inf.1 x.2).1) m)

/-- The section `KN → PC` (termwise `jB`). -/
def JB : ∀ i, KN Γ I σH i →ₗ[Λ] PC Λ π Γ I i :=
  tri2Map (jB π σH hΓ a)
    (K1pull (S := S) (σB σH) (regRep Λ π) (liftΓh hΓ) (liftΓh_cont hΓ) (jB π σH hΓ a)
      fun x n => jB_left π σH hHΓ hσ hΓ a (liftΓh hΓ x : G') x.2 n)
    (K2pull (σB σH) (regRep Λ π) (fun s => (I s).subgroupOf G') I (liftIs I hΓ) (liftIs_cont I hΓ) (jB π σH hΓ a)
      fun s x n => jB_left π σH hHΓ hσ hΓ a (liftIs I hΓ s x : G') (Subgroup.mem_inf.1 x.2).1 n)

end Cone

section Free

end Free

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_FrobCong =====
section

/-!
# S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`

Generic (any topological group `G`, normal `Γ`, boundary subgroups `I`):
* `twistc_comp`, `bdryCompat_comp`, `frobH1c_comp`: the composite of two cone Frobenii is the cone Frobenius of the
  product, with correcting elements `s ↦ ψ'⁻¹ h_s ψ' · h'_{τ s}`;
* `frobH1c_inner`: an element `γ0 ∈ Γ` (with `τ = id`, `h = γ0⁻¹`) acts trivially on `H¹_c`;
  `frobH1c_mul_geo`: `F(ψ γ0) = F(ψ)` (correcting elements `γ0⁻¹ h_s`);
* `hpow`, `bdryCompat_pow`, `frobH1c_pow`: `F(ψ, τ, h)^m = F(ψ^m, τ^[m], hpow m)`;
* `frobH1c_congr_h`: `F(ψ, τ, h)` only depends on `h_s` modulo `I (τ s)` on the right;
* `frobH2c_comp`, `frobH2c_geo`, `frobH2c_pow`, `frobH2c_mul_geo`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) [hΓ : Γ.Normal]
  {S : Type} (I : S → Subgroup G)

/-! ## Composition -/

/-! ## Inner twists act trivially -/

/-- `F(ψ γ0) = F(ψ)` on `H¹_c` for `γ0 ∈ Γ`. -/
theorem frobH1c_mul_geo {ψ : G} {τ : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ τ h) (γ0 : Γ)
    (hI' : BdryCompat Γ I (ψ * γ0) τ (fun s => γ0⁻¹ * h s)) :
    frobH1c ρ Γ I (ψ * γ0) τ (fun s => γ0⁻¹ * h s) hI' = frobH1c ρ Γ I ψ τ h hI := by
  rw [← LinearMap.comp_id (frobH1c ρ Γ I ψ τ h hI), ← frobH1c_inner ρ Γ I γ0, frobH1c_comp]
  refine frobH1c_congr ρ Γ I rfl rfl (funext fun s => ?_) _ _
  ext
  simp [mul_assoc]

/-! ## Powers -/

/-! ## Changing the correcting elements inside the inertia -/

/-! ## `H²_c` -/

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

variable (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)

theorem frob2_comp {ψ ψ' : G} {t t' : S → S} {h h' : S → Γ} (hI : BdryCompat Γ I ψ t h)
    (hI' : BdryCompat Γ I ψ' t' h') :
    frob2 ρ Γ I ψ t h hI ∘ₗ frob2 ρ Γ I ψ' t' h' hI' =
      frob2 ρ Γ I (ψ * ψ') (t' ∘ t) (fun s => conjΓ Γ ψ' (h s) * h' (t s)) (bdryCompat_comp Γ I hI hI') := by
  refine LinearMap.ext fun e => funext fun s => ?_
  exact conjMap_comp_eq ρ _ _ _ (by
    show ψ * ψ' * ((ψ'⁻¹ * (h s : G) * ψ') * (h' (t s) : G)) = ψ * (h s : G) * (ψ' * (h' (t s) : G))
    group) _

end Gen

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)

theorem frobPC_congr {ψ ψ' : G} {t t' : S → S} {h h' : S → Γ} (hψ : ψ = ψ') (ht : t = t') (hh : h = h')
    (hI : BdryCompat Γ I ψ t h) (hI' : BdryCompat Γ I ψ' t' h') (i : ℕ) :
    frobPC Λ π Γ I ψ t h hI i = frobPC Λ π Γ I ψ' t' h' hI' i := by
  subst hψ ht hh
  rfl

theorem frobPC_comp {ψ ψ' : G} {t t' : S → S} {h h' : S → Γ} (hI : BdryCompat Γ I ψ t h)
    (hI' : BdryCompat Γ I ψ' t' h') :
    ∀ i, frobPC Λ π Γ I ψ t h hI i ∘ₗ frobPC Λ π Γ I ψ' t' h' hI' i =
      frobPC Λ π Γ I (ψ * ψ') (t' ∘ t) (fun s => conjΓ Γ ψ' (h s) * h' (t s)) (bdryCompat_comp Γ I hI hI') i
  | 0 => by
    show regRep Λ π ψ ∘ₗ regRep Λ π ψ' = regRep Λ π (ψ * ψ')
    rw [map_mul]
    rfl
  | 1 => frob1_comp (regRep Λ π) Γ ψ ψ' t t' h h'
  | 2 => frob2_comp (regRep Λ π) Γ I hI hI'
  | _ + 3 => LinearMap.ext fun _ => rfl

theorem frobPC_pow_zero {ψ : G} {t : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ t h) :
    ∀ i, frobPC Λ π Γ I (ψ ^ 0) t^[0] (hpow Γ ψ t h 0) (bdryCompat_pow Γ I hI 0) i = LinearMap.id
  | 0 => by
    show regRep Λ π (ψ ^ 0) = LinearMap.id
    rw [pow_zero, map_one]
    rfl
  | 1 => frob1_pow_zero (regRep Λ π) Γ ψ t h
  | 2 => frob2_pow_zero (regRep Λ π) Γ I hI
  | _ + 3 => LinearMap.ext fun _ => rfl

end Model

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AGTrace =====
section

/-!
# S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`

* `qΓ ω : A_Γ → Λ`, `[F] ↦ Σ_{x ∈ ω} F_x` and `jΓ a : Λ → A_Γ`, `r ↦ r [a]`: `qΓ ω ∘ jΓ a = id` and
  `eBΓ ω = jΓ a ∘ qΓ ω` for `a ∈ ω` (`[x] = [a]` in `A_Γ` for `x, a` in one block: `mk_single_eq`).
* `aΓEquiv : A_Γ ≃ (Blk (π Γ) → Λ)`, so `A_Γ` is free and finite; `H²K` of the total cone is free and finite
  (`cokE`), and so is the retract `H²K` of the `G'`-cone (`h2Q ∘ h2J = id`, free over a local ring).
* `trace_aΓ_blk`: for `π(ψ^m) a γ a⁻¹ ∈ π(Γ)`, `Tr(eBΓ [a] ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ) = c^m`;
  with `trace_h2_tot`: `trace_h2_tot_blk`, `Tr(h2PB [a] ∘ h2Op γ ψ^m | H²K) = c^m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section TotC

end TotC

section Blocks

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] [Fintype (Γ.map π)]

theorem qΓ_mk (ω : Blk (Γ.map π)) (F : MonoidAlgebra Λ Gf) :
    qΓ Λ π Γ ω (Coinvariants.mk _ F) = totC Λ Gf (eB (Γ.map π) ω F) := rfl

theorem qΓ_jΓ_apply (a : Gf) (ω : Blk (Γ.map π)) (r : Λ) :
    qΓ Λ π Γ ω (jΓ Λ π Γ a r) = if blk (Γ.map π) a = ω then r else 0 := by
  rw [jΓ_apply, map_smul, qΓ_mk, totC_eB_single]
  split_ifs
  · rw [smul_eq_mul, mul_one]
  · rw [smul_zero]

end Blocks

section Trace

end Trace

section TotH2

end TotH2

section KN

end KN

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

theorem h1cTr_mk (h : Intw ρ₁ ρ₂ e) (hI : IntwI I₁ I₂ e) (p : Z1c ρ₁ Δ₁ I₁) :
    h1cTr h hI (Submodule.Quotient.mk p) = Submodule.Quotient.mk (z1cTr h hI p) := rfl

/-! ## The boundary groups and the cone `H²` -/

end Tr

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ShapFrob =====
section

/-!
# S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius

Setting of `Def_RP_CurveCoh_ShapiroCone`: `H = π₁(U) ≤ G = π₁(V)`, `Γ = π₁^geo(V)` normal, boundary data
`I`, `J`, `π`, `xT`. A Frobenius lift `ψ ∈ H` acts on the cone complex of `V` (with boundary data `τ`, `h`) and on the
cone complex of `U` (with `τ'`, `h'`).

* `FrobMatch`: the two sets of boundary data match: `π (τ' t) = τ (π t)` and
  `(h'_t x_{τ' t})⁻¹ (ψ⁻¹ x_t ψ h_{π t}) ∈ I (τ (π t))`;
* `resEvc_twistc` (cocycle level, exact equality) and `shapiroH1c_frob`:
  `shapiroH1c ∘ frobH1c(f_* M; ψ, τ, h) = frobH1c(M; ψ, τ', h') ∘ shapiroH1c`;
* `trace_pow_eq_of_comm`, `trace_frob_shapiro`: equal traces of all powers through `shapiroH1cEquiv`;
* `conjΓ_tr`, `h1cTr_frob`: the ambient transport `h1cTr` (along `e : Δ₁ ≃ₜ* Δ₂` restricting `E : G₁ ≃* G₂`)
  commutes with the Frobenius on `H¹_c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation

/-! ## Traces through a linear equivalence -/

/-! ## Shapiro and Frobenius -/

section Shap

end Shap

/-! ## Ambient transport commutes with Frobenius -/

section Amb

open CupDuality

variable {k : Type} [CommRing k] {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁]
  [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] {M : Type} [AddCommGroup M] [Module k M]
  {ρ₁ : Representation k G₁ M} {ρ₂ : Representation k G₂ M} {Δ₁ : Subgroup G₁} {Δ₂ : Subgroup G₂}
  [Δ₁.Normal] [Δ₂.Normal] {e : Δ₁ ≃ₜ* Δ₂} {S : Type} {I₁ : S → Subgroup G₁} {I₂ : S → Subgroup G₂}

/-- **Ambient transport commutes with Frobenius**: if `e : Δ₁ ≃ₜ* Δ₂` is the restriction of `E : G₁ ≃* G₂` and
`ρ₁ ψ = ρ₂ (E ψ)`, then `h1cTr ∘ frobH1c(ρ₁; ψ, τ, h) = frobH1c(ρ₂; E ψ, τ, e ∘ h) ∘ h1cTr`. -/
theorem h1cTr_frob (hρ : Intw ρ₁ ρ₂ e) (hI : IntwI I₁ I₂ e) (E : G₁ ≃* G₂)
    (hE : ∀ g : Δ₁, ((e g : Δ₂) : G₂) = E g) (ψ : G₁) (hψ : ρ₁ ψ = ρ₂ (E ψ)) (τ : S → S) (h₁ : S → Δ₁)
    (hI₁ : BdryCompat Δ₁ I₁ ψ τ h₁) (hI₂ : BdryCompat Δ₂ I₂ (E ψ) τ (fun s => e (h₁ s)))
    (x : H1c ρ₁ Δ₁ I₁) :
    h1cTr hρ hI (frobH1c ρ₁ Δ₁ I₁ ψ τ h₁ hI₁ x) =
      frobH1c ρ₂ Δ₂ I₂ (E ψ) τ (fun s => e (h₁ s)) hI₂ (h1cTr hρ hI x) := by
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
  refine congrArg (H1c.mk ρ₂ Δ₂ I₂) (Subtype.ext (Prod.ext (funext fun g => ?_) (funext fun s => ?_)))
  · change ρ₁ ψ ((p : (Δ₁ → M) × (S → M)).1 (conjΓ Δ₁ ψ (e.symm g))) =
      ρ₂ (E ψ) ((p : (Δ₁ → M) × (S → M)).1 (e.symm (conjΓ Δ₂ (E ψ) g)))
    rw [hψ, conjΓ_tr E hE]
  · change ρ₁ ψ (ρ₁ (h₁ s) ((p : (Δ₁ → M) × (S → M)).2 (τ s)) - (p : (Δ₁ → M) × (S → M)).1 (h₁ s)) =
      ρ₂ (E ψ) (ρ₂ (e (h₁ s)) ((p : (Δ₁ → M) × (S → M)).2 (τ s)) -
        (p : (Δ₁ → M) × (S → M)).1 (e.symm (e (h₁ s))))
    rw [hψ, hρ (h₁ s), ContinuousMulEquiv.symm_apply_apply]

end Amb

end

end Lefschetz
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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {Γ H : Subgroup G} (σ : Representation k H k) (hσ : ∀ h : H, σ h = 1)

variable (R : CosetReps Γ H)

variable (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ)

variable [IsTopologicalGroup G] [Γ.Normal]

/-- `H²_c(Γ; Ind_H^G k) → k`, summing over the coset representatives. -/
def h2Sum : H2c (pushRep H σ) Γ →ₗ[k] k :=
  Coinvariants.lift _ (sumMap σ R) (fun g => LinearMap.ext fun F => sumMap_rho σ hσ R hcov (g : G) F)

theorem h2Sum_mk (F : coindV H.subtype σ) :
    h2Sum σ hσ R hcov (Coinvariants.mk _ F) = sumMap σ R F := rfl

/-- **`H²_c(Γ; Ind_H^G k) ≃ k`** for `G = H·Γ` with finitely many cosets. -/
def h2ShEquiv : H2c (pushRep H σ) Γ ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap (h2Sum σ hσ R hcov)
    (LinearMap.toSpanSingleton k _ (Coinvariants.mk ((pushRep H σ).comp Γ.subtype) (indH σ hσ)))
    (LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.id_apply]
      rw [h2Sum_mk]
      have h1 := sumMap_indH σ hσ R hcov 1
      rwa [map_one, Module.End.one_apply] at h1))
    (Coinvariants.hom_ext (LinearMap.ext fun F => by
      show sumMap σ R F • Coinvariants.mk ((pushRep H σ).comp Γ.subtype) (indH σ hσ) =
        Coinvariants.mk ((pushRep H σ).comp Γ.subtype) F
      rw [mk_eq_smul σ hσ R hcov F]))

include hσ hcov R in
theorem frobH2c_ind (ψ : G) (χ : k) : frobH2c (pushRep H σ) Γ ψ χ = χ • 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨F, rfl⟩ := Coinvariants.mk_surjective _ x
  rw [LinearMap.smul_apply, Module.End.one_apply, frobH2c_mk, mk_eq_smul σ hσ R hcov (pushRep H σ ψ F),
    sumMap_rho σ hσ R hcov, ← mk_eq_smul σ hσ R hcov]

include hσ hcov R in
/-- **`Tr(frobH2c ψ χ ^ m | H²_c(Γ; Ind_H^G k)) = χ ^ m`.** -/
theorem trace_frobH2c_ind (ψ : G) (χ : k) (m : ℕ) :
    LinearMap.trace k (H2c (pushRep H σ) Γ) (frobH2c (pushRep H σ) Γ ψ χ ^ m) = χ ^ m := by
  rw [frobH2c_ind σ hσ R hcov, smul_pow, one_pow, map_smul,
    CP4a.trace_one_of_equiv (h2ShEquiv σ hσ R hcov), smul_eq_mul, mul_one]

end H2Sh

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_RedPC =====
section

/-!
# S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)

Termwise reductions `redA`, `red1`, `red2` of `PC Λ → PC Λ'` are onto with kernel `t • PC` (`H2All`), commute with
the `Gf`-actions, the Frobenius and the differentials, so `Λ' ⊗ PC Λ i ≃ PC Λ' i` (`pcRed0`, `pcRed1`, `pcRed2`,
compatibilities via `redEquiv_comm`) and the Lefschetz numbers of the Frobenius reduce (`lefschetz_frob_red`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct

noncomputable section

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {Gf : Type} [Group Gf] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

section Frob

end Frob

section Red

variable [Finite Λ] [Fintype Gf] {ϖ : Λ} (hsurj : Function.Surjective (algebraMap Λ Λ'))
  (ht : algebraMap Λ Λ' ϖ = 0) (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = ϖ * s) {l N : ℕ}
  (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)
  (hπ : IsOpen (π.ker : Set G))

include hk hΛ hall hπ in
theorem red1_ker (p : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) (hp : red1 Λ Λ' π Γ p = 0) :
    ∃ q, p = ϖ • q := by
  obtain ⟨d, hd⟩ := redZ1_ker π hk hΛ Γ hall hπ p.1 (congrArg Prod.fst hp)
  choose b hb using fun s => redA_ker hk (p.2 s) (congrFun (congrArg Prod.snd hp) s)
  exact ⟨(d, b), Prod.ext hd (funext hb)⟩

/-- `Λ' ⊗ P²_Λ ≃ P²_Λ'`. -/
def pcRed2 : Λ' ⊗[Λ] ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) ≃ₗ[Λ'] ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) :=
  redEquiv ϖ hsurj ht (red2 Λ Λ' π Γ I) (red2_surjective π Γ I hsurj hΛ hallI hπ) (red2_ker π Γ I hk hΛ hallI hπ)

end Red

end

end PerfectCx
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

omit hσ

/-- Elements of `G_1 ∖ {1}` have order divisible by `p`. -/
theorem dvd_orderOf_of_mem_lower {p : ℕ} [Fact p.Prime] [CharP L p] {σ : G} (hσ : σ ∈ D.ramFn.lower 1)
    (hσ1 : σ ≠ 1) : p ∣ orderOf σ := by
  by_contra hm
  have hne : D.v (σ • D.ϖ - D.ϖ) ≠ ⊤ := by
    rw [AddValuation.ne_top_iff, sub_ne_zero]
    exact fun h => hσ1 (D.eq_one_of_fix_ϖ h)
  have h2 : ((2 : ℕ) : WithTop ℤ) ≤ D.v (σ • D.ϖ - D.ϖ) := by
    have := (RamFn.mem_lower D.ramFn).mp hσ
    rw [D.ramFn_i] at this
    exact LocData.le_of_natCast_le_toENat (by norm_num) this
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hne
  have hz2 : 2 ≤ z := by
    rw [← hz, ← WithTop.coe_natCast] at h2
    have h2' : ((2 : ℕ) : ℤ) ≤ z := WithTop.coe_le_coe.mp h2
    simpa using h2'
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = ((k + 1 : ℕ) : ℤ) := ⟨(z - 1).toNat, by omega⟩
  have hk : 1 ≤ k := by omega
  have hσk : ((k + 1 : ℕ) : WithTop ℤ) ≤ D.v (σ • D.ϖ - D.ϖ) := by rw [← hz]; rfl
  obtain ⟨-, hB⟩ := v_pow_smul_sub D hσk hk (orderOf σ)
  rw [pow_orderOf_eq_one, one_smul, sub_self, zero_sub, AddValuation.map_neg, AddValuation.map_mul,
    v_natCast_eq_zero D hm, zero_add, ← hz] at hB
  rw [← WithTop.coe_natCast] at hB
  have : ((k + 2 : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := WithTop.coe_le_coe.mp hB
  omega

/-- **Wild ramification groups are `p`-groups**: `l ∤ |G_u|` for `u ≥ 1` and primes `l ≠ p`. -/
theorem not_dvd_card_lower [Finite G] {p : ℕ} [Fact p.Prime] [CharP L p] {u : ℕ} (hu : 1 ≤ u) {l : ℕ}
    (hl : l.Prime) (hlp : l ≠ p) : ¬ l ∣ Nat.card (D.ramFn.lower u) := by
  intro hd
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l hd
  have hox : orderOf (x : G) = l := by rw [Subgroup.orderOf_coe, hx]
  have hx1 : (x : G) ≠ 1 := fun h => by rw [h, orderOf_one] at hox; exact hl.one_lt.ne' hox.symm
  have hmem : (x : G) ∈ D.ramFn.lower 1 := by
    have h := (RamFn.mem_lower D.ramFn).mp x.2
    exact (RamFn.mem_lower D.ramFn).mpr (le_trans (by exact_mod_cast (by omega : 1 + 1 ≤ u + 1)) h)
  have hp := dvd_orderOf_of_mem_lower D (p := p) hmem hx1
  rw [hox, Nat.prime_dvd_prime_iff_eq (Fact.out) hl] at hp
  exact hlp hp.symm

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_Ev =====
section

/-!
# S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`

`phiR : 𝔽_q[u] → R_∞`, `u ↦ 1/T`, is injective and every element of `R_∞` has a denominator `s(1/T)` with
`s(0) ≠ 0` (`M0`); so (**`exists_den_mul`**) every `b` of the pro-chart `proChart R_fin 𝔽_q(T) R_∞` has
`s ∈ M0` with `s(1/T) · b` integral over `𝔽_q[u]`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial Places CurveCoh

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)]

/-- Evaluation at `π_∞ = 1/T` into `O_∞`. -/
def evO : Fq[X] →+* Oinf Fq := eval₂RingHom (algebraMap Fq (Oinf Fq)) (piInf Fq)

theorem coe_evO (s : Fq[X]) : ((evO Fq s : Oinf Fq) : RatFunc Fq) = evI Fq s := by
  have h : (Oinf Fq).subtype.comp (evO Fq) = evI Fq := by
    apply Polynomial.ringHom_ext
    · intro a
      show ((eval₂ (algebraMap Fq (Oinf Fq)) (piInf Fq) (C a) : Oinf Fq) : RatFunc Fq) =
        eval₂ (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹ (C a)
      rw [eval₂_C, eval₂_C]
      rfl
    · show ((eval₂ (algebraMap Fq (Oinf Fq)) (piInf Fq) X : Oinf Fq) : RatFunc Fq) =
        eval₂ (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹ X
      rw [eval₂_X, eval₂_X, coe_piInf, one_div]
  exact RingHom.congr_fun h s

end RamanujanPetersson.EtPi1Geo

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M)
variable (Γ : Subgroup G) [Γ.Normal] {S : Type}

theorem frob1_surjective (ψ : G) (t : S → S) (h : S → Γ) (ht : Function.Bijective t) :
    Function.Surjective (frob1 ρ Γ ψ t h) := by
  set e := Equiv.ofBijective t ht with he
  set h' : S → Γ := fun u => (conjΓ Γ ψ⁻¹ (h (e.symm u)))⁻¹ with hh'
  have hc := frob1_comp ρ Γ ψ ψ⁻¹ t e.symm h h'
  have h0 := frob1_pow_zero ρ Γ ψ t h
  have key : frob1 ρ Γ (ψ * ψ⁻¹) (e.symm ∘ t) (fun s => conjΓ Γ ψ⁻¹ (h s) * h' (t s)) =
      frob1 ρ Γ (ψ ^ 0) t^[0] (hpow Γ ψ t h 0) := by
    have e1 : ψ * ψ⁻¹ = ψ ^ 0 := by rw [mul_inv_cancel, pow_zero]
    have e2 : e.symm ∘ t = t^[0] := by
      funext s
      simp only [Function.comp_apply, Function.iterate_zero, id_eq]
      exact e.symm_apply_apply s
    have e3 : (fun s => conjΓ Γ ψ⁻¹ (h s) * h' (t s)) = hpow Γ ψ t h 0 := by
      funext s
      have : e.symm (t s) = s := e.symm_apply_apply s
      simp only [hh', this, mul_inv_cancel]
      rfl
    rw [e1, e2, e3]
  intro y
  refine ⟨frob1 ρ Γ ψ⁻¹ e.symm h' y, ?_⟩
  rw [← LinearMap.comp_apply, hc, key, h0, LinearMap.id_apply]

end Gen

section PC

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)
  (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

theorem frobPC_surjective (ht : Function.Bijective t)
    (hex : ∀ s (g : G), g ∈ Γ → g ∈ I (t s) → (ψ * h s) * g * (ψ * h s)⁻¹ ∈ I s) :
    ∀ i, Function.Surjective (frobPC Λ π Γ I ψ t h hI i)
  | 0 => regRep_surjective (Λ := Λ) π ψ
  | 1 => frob1_surjective (regRep Λ π) Γ ψ t h ht
  | 2 => frob2_surjective (regRep Λ π) Γ I ψ t h hI ht hex
  | _ + 3 => fun y => ⟨y, Subsingleton.elim (α := PUnit) _ _⟩

theorem frobPC_bijective [Finite Λ] [∀ i, Module.Finite Λ (PC Λ π Γ I i)] (ht : Function.Bijective t)
    (hex : ∀ s (g : G), g ∈ Γ → g ∈ I (t s) → (ψ * h s) * g * (ψ * h s)⁻¹ ∈ I s) (i : ℕ) :
    Function.Bijective (frobPC Λ π Γ I ψ t h hI i) := by
  have : Finite (PC Λ π Γ I i) := Module.finite_of_finite Λ
  have hs := frobPC_surjective (Λ := Λ) π Γ I ψ t h hI ht hex i
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

end PC

section True

open Places Residue CP4a
open scoped Polynomial

end True

end RamanujanPetersson.GOS

end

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

theorem mapH1c_injective [Nonempty S] {f : M →ₗ[k] X} (hf : IsEquivariant ρ ρX f)
    (hinj : Function.Injective f) : Function.Injective (mapH1c Γ I hf) := by
  refine (injective_iff_map_eq_zero (mapH1c Γ I hf)).2 fun x hx => ?_
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
  have hx0 : (Submodule.Quotient.mk (⟨pushc Γ f p, pushc_mem_Z1c Γ I hf p.2⟩ : Z1c ρX Γ I) :
      H1c ρX Γ I) = 0 := hx
  have hx' := (Submodule.Quotient.mk_eq_zero _).1 hx0
  have hB : pushc Γ f (p : (Γ → M) × (S → M)) ∈ B1c ρX Γ I := hx'
  obtain ⟨-, x₂, hx₁, hx₂⟩ := (mem_B1c ρX Γ I _).1 hB
  have e0 : f ((p : (Γ → M) × (S → M)).2 (Classical.arbitrary S)) = x₂ := hx₂ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  show (p : (Γ → M) × (S → M)) ∈ B1c ρ Γ I
  refine (mem_B1c ρ Γ I _).2 ⟨p.2, (p : (Γ → M) × (S → M)).2 (Classical.arbitrary S), fun g => hinj ?_,
    fun s => hinj ?_⟩
  · have h := hx₁ g
    rw [map_sub, hf, e0]
    exact h
  · have h := hx₂ s
    rw [e0]
    exact h

/-! ## `H¹` is right exact (cohomological dimension `≤ 1`) -/

/-! ## Duals over a self-injective coefficient ring -/

/-! ## The dévissage chase (O7c) -/

section Chase

end Chase

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_FreeA =====
section

/-!
# S4-EtOrth, part 23 (COUNT, freeness): a counting criterion for freeness over a finite local ring

* `mapH1c_comp_eq_smul`: `H¹_c(v) ∘ H¹_c(u) = r` when `v ∘ u = r`;
* `card_quot_le_of_ker_le`: `|H ⧸ K| ≤ |Y|` for `π : H → Y` with `ker π ≤ K`;
* `card_quot_smul_top_of_basis`: `|W ⧸ 𝔪W| = |κ|^r` for `W` free of rank `r` over a local ring;
* **`nonempty_basis_of_card`**: a module `H` over a finite local ring with `|H| = |Λ|^d` and `|H ⧸ 𝔪H| ≤ |κ|^d`
  is free of rank `d` (Nakayama: lifts of a basis of `κ ⊗ H` generate `H`; then count).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RamanujanPetersson.EtOrth

open CurveCoh

noncomputable section

section Gen

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] {X : Type} [AddCommGroup X] [Module k X]
  {ρ : Representation k G M} {ρX : Representation k G X} (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- `H¹_c(v) ∘ H¹_c(u) = r` when `v ∘ u = r`. -/
theorem mapH1c_comp_eq_smul {u : M →ₗ[k] X} (hu : IsEquivariant ρ ρX u) {v : X →ₗ[k] M}
    (hv : IsEquivariant ρX ρ v) (r : k) (hr : ∀ m, v (u m) = r • m) (x : H1c ρ Γ I) :
    mapH1c Γ I hv (mapH1c Γ I hu x) = r • x := by
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
  show mapH1c Γ I hv (mapH1c Γ I hu (H1c.mk ρ Γ I p)) = r • H1c.mk ρ Γ I p
  rw [mapH1c_mk, mapH1c_mk, ← map_smul]
  congr 1
  refine Subtype.ext (Prod.ext (funext fun g => ?_) (funext fun s => ?_))
  · show v (u _) = r • _
    exact hr _
  · show v (u _) = r • _
    exact hr _

end Gen

section Alg

open IsLocalRing TensorProduct

end Alg

end

end RamanujanPetersson.EtOrth


end


