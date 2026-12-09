-- Prove2me | Definitions.hex_1a.hex_60.Def_RPLib_FX_Lisse2D_011
-- name    : RPLib_FX_Lisse2D_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:41:03.425097+00:00
-- url     : https://prove2.me/theorems/1a60fc65-7bd2-576a-8ca0-5cc834e1a0f9
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 011
-- statement:
--   File 011 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_Kummer_Gal`: S4-Kummer, part 1: Kummer characters for a subgroup of a Galois group (generic field theory)
--   * `S4.Def_RP_CdOne_Wrap`: S4-PD (3), group layer part 4: wrappers for `cd_l ≤ 1`
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
--   * `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
--   * `S4.Def_RP_PicDescent_D2`: S4-PicDescent, part D2: unramified Dedekind extensions, generic
--   * `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
--   * `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
--   * `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
--   * `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
--   * `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
--   * `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
--   * `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
--   * `S4.Def_RP_CoreA_Basis`: S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group
--   * `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
--   * `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
--   * `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacLaw_LinAlg`: S4-JacLaw, file O3: linear algebra for the negation step
--   * `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
--   * `S4.Def_RP_JacLaw_Pres`: S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`
--   * `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
--   * `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
--   * `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
--   * `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacChunkB_GPt`: Group chunk B6, part 2a (unit S4-JacChunkB): `k`-points and translations of a group scheme `G'` over `k`
--   * `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
--   * `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
--   * `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
--   * `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_CoreB_Dim`: Core B, O1: the heights on the Jacobian are bounded
--   * `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
--   * `S4.Def_RP_JacDivisors_J`: S4-JacDivisors J (O12b: algebraic Hartogs at points with factorial stalks)
--   * `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
--   * `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
--   * `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
--   * `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
--   * `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
--   * `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
--   * `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
--   * `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
--   * `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
--   * `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
--   * `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
--   * `S4.Def_RP_IntersectB_Ass`: S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)
--   * `S4.Def_RP_IntersectB_Add_Ring`: S4-IntersectB, file Add_Ring: the chart step of additivity (L33, B3 core)
--   * `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
--   * `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
--   * `S4.Def_RP_JacDivisors_C`: S4-JacDivisors C (O2 and helpers for Serre's hard direction)
--   * `S4.Def_RP_JacDivisors_D`: S4-JacDivisors D (O3a and O4: Serre's hard direction)
--   * `S4.Def_RP_IntersectB_Prime`: S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)
--   * `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
--   * `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
--   * `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
--   * `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
--   * `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
--   * `S4.Def_RP_IsogDegB_Unram`: S4-IsogDegB, algebra part (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IntersectC_Pit`: S4-IntersectC, file Pit: Krull's height theorem on a scheme (L36, O8)
--   * `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
--   * `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
--   * `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
--   * `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
--   * `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
--   * `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
--   * `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
--   * `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
--   * `S4.Def_RP_CoreB_Pert`: Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only
--   * `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
--   * `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
--   * `S4.Def_RP_CdOne_C1`: S4-PD (3)(iii), part C: the field `E₀` generated by the constants is C1 (Tsen)
--   * `S4.Def_RP_PerfectCx_Z1Ex`: S4-PD (5), E2.1: locally constant 1-cocycles are exact under `H² = 0`
--   * `S4.Def_RP_PerfectCx_Free`: S4-PD (5), E2(a) algebra: a freeness criterion over `O/λⁿ`
--   * `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
--   * `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
--   * `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
--   * `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
--   * `S4.Def_RP_TameInertia_Newton`: Tame inertia, part Newton: the Abhyankar trinomial has exactly one small root (S4-PD item (2), T6)
--   * `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
--   * `S4.Def_RP_Swan_GlobE`: S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations
--   * `S4.Def_RP_Cone_TwLoc`: S4-PD (4), arithmetic twist part A: the local twist of tame characters
--   * `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
--   * `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
--   * `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
--   * `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
--   * `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
--   * `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
--   * `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
--   * `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
--   * `S4.Def_RP_Cone_TwNorm`: S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation
--   * `S4.Def_RP_Lefschetz_Cancel`: S4-Lefschetz (L2): cancelling a non-unit factor by lifting the coefficient level
--   * `S4.Def_RP_EtOrth_AsGeo`: S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`
--   * `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
--   * `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
--   * `S4.Def_RP_GOS_B_Inv`: S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order
--   * `S4.Def_RP_GOS_C_LIFTb`: S4-GOS-C, part LIFTb: lifting the idempotent of a projective module
--   * `S4.Def_RP_EtOrth_Surj`: S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula
--   * `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_LConst`: S4-EtOrth, part 7: `L_psi` of a constant on `A^1_K`
--   * `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
--   * `S4.Def_RP_EtPi1Geo_LpsiTr`: S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace
--   * `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
--   * `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
--   * `S4.Def_RP_EtOrth_LineInst`: S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)
--   * `S4.Def_RP_Lisse2D_Wrap`: S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms
--   * `S4.Def_RP_Lisse2D_G2`: S4-Lisse2D, part 3: the G2 SUB-GATE (decision R27)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_84.hex_f9.Def_RPLib_FX_Lisse2D_001
import Definitions.hex_19.hex_85.Def_RPLib_FX_Lisse2D_002
import Definitions.hex_ef.hex_39.Def_RPLib_FX_Lisse2D_003
import Definitions.hex_55.hex_01.Def_RPLib_FX_Lisse2D_004
import Definitions.hex_29.hex_51.Def_RPLib_FX_Lisse2D_005
import Definitions.hex_4a.hex_22.Def_RPLib_FX_Lisse2D_007

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 011

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
* `S4.Def_RP_Kummer_Gal`: S4-Kummer, part 1: Kummer characters for a subgroup of a Galois group (generic field theory)
* `S4.Def_RP_CdOne_Wrap`: S4-PD (3), group layer part 4: wrappers for `cd_l ≤ 1`
* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S3.SB_Count`: Twisted orbit counting (obligation E2, abstract part)
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
* `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
* `S4.Def_RP_PicDescent_D2`: S4-PicDescent, part D2: unramified Dedekind extensions, generic
* `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
* `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
* `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
* `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
* `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
* `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
* `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
* `S4.Def_RP_CoreA_Basis`: S4-CoreA part S2a: compatible bases of `G[l^N]` for a divisible `l`-primary group
* `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
* `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
* `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacLaw_LinAlg`: S4-JacLaw, file O3: linear algebra for the negation step
* `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
* `S4.Def_RP_JacLaw_Pres`: S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`
* `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
* `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacChunkA_Val`: Group chunk A2 (unit S4-JacChunkA): pointwise calculus for partial maps, the germ monoid
* `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
* `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacChunkB_GPt`: Group chunk B6, part 2a (unit S4-JacChunkB): `k`-points and translations of a group scheme `G'` over `k`
* `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
* `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
* `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
* `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_CoreB_Dim`: Core B, O1: the heights on the Jacobian are bounded
* `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
* `S4.Def_RP_JacDivisors_J`: S4-JacDivisors J (O12b: algebraic Hartogs at points with factorial stalks)
* `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
* `S4.Def_RP_IsogDegA_Trans`: S4-IsogDegA, file Trans: translations by `k`-points of a group scheme over `k`
* `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
* `S4.Def_RP_IntersectA_Fam`: S4-IntersectA, file Fam: the family of translated intersections over `A^g`
* `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
* `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
* `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
* `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
* `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
* `S4.Def_RP_IntersectB_Ass`: S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)
* `S4.Def_RP_IntersectB_Add_Ring`: S4-IntersectB, file Add_Ring: the chart step of additivity (L33, B3 core)
* `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
* `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
* `S4.Def_RP_JacDivisors_C`: S4-JacDivisors C (O2 and helpers for Serre's hard direction)
* `S4.Def_RP_JacDivisors_D`: S4-JacDivisors D (O3a and O4: Serre's hard direction)
* `S4.Def_RP_IntersectB_Prime`: S4-IntersectB, file Prime: prime divisors as locally principal ideal sheaves (O6)
* `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
* `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
* `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
* `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
* `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
* `S4.Def_RP_IsogDegB_Unram`: S4-IsogDegB, algebra part (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IntersectC_Pit`: S4-IntersectC, file Pit: Krull's height theorem on a scheme (L36, O8)
* `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
* `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
* `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
* `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
* `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
* `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
* `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
* `S4.Def_RP_CoreB_Pert`: Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only
* `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
* `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
* `S4.Def_RP_CdOne_C1`: S4-PD (3)(iii), part C: the field `E₀` generated by the constants is C1 (Tsen)
* `S4.Def_RP_PerfectCx_Z1Ex`: S4-PD (5), E2.1: locally constant 1-cocycles are exact under `H² = 0`
* `S4.Def_RP_PerfectCx_Free`: S4-PD (5), E2(a) algebra: a freeness criterion over `O/λⁿ`
* `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
* `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
* `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
* `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
* `S4.Def_RP_TameInertia_Newton`: Tame inertia, part Newton: the Abhyankar trinomial has exactly one small root (S4-PD item (2), T6)
* `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
* `S4.Def_RP_Swan_GlobE`: S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations
* `S4.Def_RP_Cone_TwLoc`: S4-PD (4), arithmetic twist part A: the local twist of tame characters
* `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
* `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
* `S4.Def_RP_Lefschetz_OinfInt`: S4-Lefschetz L4b, part 1: `O_∞(k)` is integral over `O_∞(𝔽_q)` for a finite extension `k / 𝔽_q`
* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
* `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
* `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
* `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
* `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
* `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
* `S4.Def_RP_Cone_TwNorm`: S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation
* `S4.Def_RP_Lefschetz_Cancel`: S4-Lefschetz (L2): cancelling a non-unit factor by lifting the coefficient level
* `S4.Def_RP_EtOrth_AsGeo`: S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`
* `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
* `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
* `S4.Def_RP_GOS_B_Inv`: S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order
* `S4.Def_RP_GOS_C_LIFTb`: S4-GOS-C, part LIFTb: lifting the idempotent of a projective module
* `S4.Def_RP_EtOrth_Surj`: S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula
* `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_LConst`: S4-EtOrth, part 7: `L_psi` of a constant on `A^1_K`
* `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
* `S4.Def_RP_EtPi1Geo_LpsiTr`: S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace
* `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
* `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
* `S4.Def_RP_EtOrth_LineInst`: S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)
* `S4.Def_RP_Lisse2D_Wrap`: S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms
* `S4.Def_RP_Lisse2D_G2`: S4-Lisse2D, part 3: the G2 SUB-GATE (decision R27)
-/

set_option autoImplicit false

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

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (K L : Type) [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra C.B L]
  [IsFractionRing C.B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A C.B L]
  [MulSemiringAction C.G L] [SMulDistribClass C.G C.B L]

include C in
theorem finiteDimensional_frac : FiniteDimensional K L :=
  haveI := C.isGaloisGroup_frac K L
  IsGaloisGroup.finiteDimensional C.G K L

variable (R0 : Type) [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0] [Algebra R0 K]
  [IsFractionRing R0 K] [Algebra R0 L] [IsScalarTower R0 K L]

include K in
theorem smulCommClass_chart : SMulCommClass C.G R0 L := by
  haveI := C.isGaloisGroup_frac K L
  exact ⟨fun g r x => by rw [← algebraMap_smul K r x, ← algebraMap_smul K r (g • x), smul_comm]⟩

end Charts

/-! ### The two charts of a base curve inside `𝔸¹`: finite (`Fq[X]`) and infinity (`O_∞`) -/

section CurveCharts

open Polynomial

end CurveCharts

end GalCover

end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_Gal =====
section

/-!
# S4-Kummer, part 1: Kummer characters for a subgroup of a Galois group (generic field theory)

Setting: fields `K ⊆ E`, ANY subgroup `Γ ≤ Gal(E/K)` (later `π₁(U ⊗ F̄) ≤ π₁(U)`, with `E = K_U`), `N ≠ 0` and a
primitive `N`-th root of unity `ζ ∈ E` fixed by `Γ`.

* `epow ζ k = ζ ^ k` for `k : ZMod N`, `dlog` its inverse on `μ_N`;
* `rad Γ N`: the Kummer radicals, units `α` with `α ^ N` fixed by `Γ`;
* `kchar hζ α : Γ → ZMod N`, `σ α = ζ ^ (kchar α σ) α` (`kchar_spec`);
* `kchar_mul` / `kchar_mul_left`: additive in `σ` and in `α`; `kchar_eq_zero_iff`: `kchar α = 0 ↔ Γ fixes α`;
* `isLocallyConstant_kchar` (`E/K` integral, Krull topology);
* `exists_kchar_eq`: EVERY locally constant additive character `Γ → ZMod N` is a Kummer character (Hilbert 90 at a
  finite level, by Dedekind's independence of the finitely many `K`-embeddings `L₁ → E`; no normality needed);
* `kchar_conj`: equivariance, `kchar (φ α) σ = w * kchar α (φ⁻¹ σ φ)` when `φ ζ = ζ ^ w` and `φ` normalises `Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

noncomputable section

/-! ## Powers of `ζ` indexed by `ZMod N` and the discrete logarithm -/

section DLog

end DLog

/-! ## Kummer radicals and Kummer characters -/

section Radicals

end Radicals

section Radicals2

variable {K E : Type} [Field K] [Field E] [Algebra K E] {Γ : Subgroup (E ≃ₐ[K] E)} {N : ℕ} [NeZero N]
  {ζ : E} (hζ : IsPrimitiveRoot ζ N)

/-- Kummer characters are equivariant: if `φ` normalises `Γ` and `φ ζ = ζ ^ w`, then
`kchar (φ α) σ = w * kchar α (φ⁻¹ σ φ)`. -/
theorem kchar_conj (φ : E ≃ₐ[K] E) (hφ : ∀ σ ∈ Γ, φ⁻¹ * σ * φ ∈ Γ) {w : ZMod N}
    (hw : φ ζ = epow ζ w) {α : Eˣ} (hα : α ∈ rad Γ N) (hφα : Units.map (φ : E →* E) α ∈ rad Γ N) (σ : Γ) :
    kchar hζ (Units.map (φ : E →* E) α) σ = w * kchar hζ α ⟨φ⁻¹ * (σ : E ≃ₐ[K] E) * φ, hφ σ σ.2⟩ := by
  rw [kchar_eq_iff hζ hφα]
  have e : (σ : E ≃ₐ[K] E) (φ (α : E)) = φ ((φ⁻¹ * σ * φ) (α : E)) := by
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
    congr 1
    group
  have e2 := kchar_spec hζ hα ⟨φ⁻¹ * (σ : E ≃ₐ[K] E) * φ, hφ σ σ.2⟩
  simp only [Units.coe_map, MonoidHom.coe_coe]
  rw [e]
  rw [show (φ⁻¹ * (σ : E ≃ₐ[K] E) * φ) (α : E) = _ from e2, map_mul]
  unfold epow
  rw [map_pow, hw]
  rw [show epow ζ w ^ (kchar hζ α ⟨φ⁻¹ * (σ : E ≃ₐ[K] E) * φ, hφ σ σ.2⟩).val = _ from epow_pow hζ _ _]
  rfl

/-! ## Surjectivity: every locally constant character is a Kummer character (Hilbert 90) -/

end Radicals2

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CdOne_Wrap =====
section

/-!
# S4-PD (3), group layer part 4: wrappers for `cd_l ≤ 1`

* `card_eq_pow_of_nsmul`: a finite abelian group killed by `lⁿ` has order a power of `l` (Cauchy);
* `cd_le_one_of_nsmul`: `cd_le_one` for modules killed by `lⁿ`;
* `repAct`, `h2_eq_zero`: the statement for a closed (compact) subgroup `Γ` of a topological group `G` acting on
  `M` through a representation `ρ` with open kernel (the `S4-CurveCoh` convention: cochains on `Γ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace RamanujanPetersson.CdOne

open groupCohomology Topology

section Rep

variable {k : Type*} [CommRing k] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type u} [AddCommGroup M] [Module k M]

/-- **`H²(Γ, M) = 0`** (locally constant cochains on `Γ`, action through `ρ`), for a compact subgroup `Γ`
satisfying `HypL`, a finite `M` killed by `lⁿ` and `ρ` with open kernel. -/
theorem h2_eq_zero (ρ : Representation k G M) (Γ : Subgroup G) [CompactSpace Γ] (l : ℕ) [Fact l.Prime]
    (hL : HypL l Γ) (n : ℕ) [Finite M] (hM : ∀ m : M, (l ^ n) • m = 0) (hρ : IsOpen (ρ.ker : Set G))
    {f : Γ × Γ → M} (hf : IsLocallyConstant f)
    (hc : ∀ g h j : Γ, f (g * h, j) + f (g, h) = ρ g (f (h, j)) + f (g, h * j)) :
    ∃ b : Γ → M, IsLocallyConstant b ∧ ∀ g h : Γ, f (g, h) = ρ g (b h) - b (g * h) + b g := by
  letI := repAct ρ Γ
  obtain ⟨b, hb, hfb⟩ := cd_le_one_of_nsmul l hL n M hM (fun m => repAct_lc ρ Γ hρ m) hf
    (fun g h j => hc g h j)
  exact ⟨b, hb, fun g h => hfb g h⟩

end Rep

end RamanujanPetersson.CdOne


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

theorem Z1_inv {c : Γ → M} (hc : c ∈ Z1 ρ Γ) (g : Γ) : c g⁻¹ = -ρ (g⁻¹ : Γ) (c g) := by
  have h := hc.2 g g⁻¹
  rw [mul_inv_cancel, Z1_one ρ Γ hc] at h
  have h2 : ρ (g : G) (c g⁻¹) = -c g := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h.symm
  have h3 := congrArg (ρ ((g : G)⁻¹)) h2
  rw [Representation.inv_self_apply, map_neg] at h3
  simpa using h3

/-! ## The cone: compactly supported `H¹` -/

variable {S : Type} (I : S → Subgroup G)

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-! ## Frobenius operators -/

section Frob

variable [IsTopologicalGroup G] [hΓ : Γ.Normal]

@[simp] theorem conjΓ_val (ψ : G) (g : Γ) : (conjΓ Γ ψ g : G) = ψ⁻¹ * g * ψ := rfl

theorem conjΓ_mul (ψ : G) (g h : Γ) : conjΓ Γ ψ (g * h) = conjΓ Γ ψ g * conjΓ Γ ψ h := by
  ext
  simp [mul_assoc]

theorem continuous_conjΓ (ψ : G) : Continuous (conjΓ Γ ψ) := by
  have : Continuous fun g : Γ => ψ⁻¹ * (g : G) * ψ :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact this.subtype_mk _

theorem rho_conj (ψ : G) (g : Γ) (x : M) : ρ ψ (ρ (conjΓ Γ ψ g) x) = ρ g (ρ ψ x) := by
  have e : ψ * (ψ⁻¹ * (g : G) * ψ) = (g : G) * ψ := by group
  calc ρ ψ (ρ (conjΓ Γ ψ g) x) = ρ (ψ * (ψ⁻¹ * (g : G) * ψ)) x := by rw [map_mul]; rfl
    _ = ρ g (ρ ψ x) := by rw [e, map_mul]; rfl

theorem rho_conj' (ψ : G) (g : Γ) (x : M) : ρ (conjΓ Γ ψ⁻¹ g) (ρ ψ x) = ρ ψ (ρ g x) := by
  have e : ψ⁻¹⁻¹ * (g : G) * ψ⁻¹ * ψ = ψ * g := by group
  calc ρ (conjΓ Γ ψ⁻¹ g) (ρ ψ x) = ρ (ψ⁻¹⁻¹ * (g : G) * ψ⁻¹ * ψ) x := by rw [map_mul]; rfl
    _ = ρ ψ (ρ g x) := by rw [e, map_mul]; rfl

/-- The cochain operator `(T_ψ c)(g) = ρ(ψ) (c (ψ⁻¹ g ψ))`. -/
def twist (ψ : G) : (Γ → M) →ₗ[k] (Γ → M) where
  toFun c g := ρ ψ (c (conjΓ Γ ψ g))
  map_add' c d := by
    funext g
    simp
  map_smul' a c := by
    funext g
    simp

variable {S : Type} (I : S → Subgroup G)

theorem bdryCompat_mem {ψ : G} {τ : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ τ h) (s : S) (g : Γ)
    (hg : (g : G) ∈ I s) : (((h s)⁻¹ * conjΓ Γ ψ g * h s : Γ) : G) ∈ I (τ s) := by
  simpa [mul_assoc] using hI s g hg

/-! ### Frobenius commutes with the exact sequence -/

end Frob

/-! ## Sanity: constant coefficients -/

section Constant

/-- `H⁰` of a representation on which `Γ` acts trivially is everything. -/
theorem H0_eq_top_of_trivial (h : ∀ g : Γ, ρ g = 1) : H0 ρ Γ = ⊤ :=
  eq_top_iff.2 fun m _ => fun g => by
    show ρ g m = m
    rw [h g]; rfl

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

variable (K E : Type) [Field K] [Field E] [Algebra K E] (N : ℕ)

variable {K E} (Γ : Subgroup (E ≃ₐ[K] E))

theorem mem_Z1_triv (c : Γ → ZMod N) :
    c ∈ Z1 (triv K E N) Γ ↔ IsLocallyConstant c ∧ ∀ g h : Γ, c (g * h) = c g + c h := by
  rw [mem_Z1]
  simp only [triv, Representation.trivial_apply]

theorem B1_triv_eq_bot : B1 (triv K E N) Γ = ⊥ := by
  rw [eq_bot_iff]
  rintro c ⟨-, m, hm⟩
  rw [Submodule.mem_bot]
  funext g
  rw [hm g]
  simp [triv]

end Triv

section Classes

end Classes

section Frob

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] {N : ℕ} [NeZero N] {Γ : Subgroup (E ≃ₐ[K] E)} [hΓ : Γ.Normal] {ζ : E} (hζ : IsPrimitiveRoot ζ N)

/-- Radicals are stable under any automorphism normalising `Γ`. -/
theorem rad_map (ψ : E ≃ₐ[K] E) {α : Eˣ} (hα : α ∈ rad Γ N) : Units.map (ψ : E →* E) α ∈ rad Γ N := by
  intro σ hσ
  have h := hα _ (conj_mem_of_normal ψ σ hσ)
  simp only [Units.coe_map, MonoidHom.coe_coe]
  rw [← map_pow]
  calc σ (ψ ((α : E) ^ N)) = ψ ((ψ⁻¹ * σ * ψ) ((α : E) ^ N)) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    _ = ψ ((α : E) ^ N) := by rw [h]

include hζ in
/-- If `φ ζ = ζ ^ w` and `w w' = 1` then `φ⁻¹ ζ = ζ ^ w'`. -/
theorem inv_apply_zeta (φ : E ≃ₐ[K] E) {w w' : ZMod N} (hφ : φ ζ = epow ζ w) (hww : w * w' = 1) :
    φ⁻¹ ζ = epow ζ w' := by
  have h1 : φ (epow ζ w') = ζ := by
    calc φ (epow ζ w') = (φ ζ) ^ w'.val := map_pow φ ζ w'.val
      _ = epow ζ (w * w') := by rw [hφ, epow_pow hζ]
      _ = ζ := by rw [hww, epow, ZMod.val_one_eq_one_mod, pow_mod_N hζ, pow_one]
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
  exact h1.symm

end Frob

end

end Kummer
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

theorem IsConst.map {L L' F : Type} [Field L] [Field L'] [FunLike F L L'] [RingHomClass F L L'] (f : F)
    {q : ℕ} {x : L} (hx : IsConst q x) : IsConst q (f x) := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

/-- The geometric fundamental group `π₁(U ⊗ 𝔽̄_q) = Gal(K_U / K_U ∩ K𝔽̄_q) ⊆ π₁(U)`: the automorphisms of `K_U`
fixing every constant. -/
def pi1geo : Subgroup (Pi1 A K) where
  carrier := {σ | ∀ x : maxUnram A K, IsConst q x → σ x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {σ τ} hσ hτ x hx => by
    show σ (τ x) = x
    rw [hτ x hx, hσ x hx]
  inv_mem' := fun {σ} hσ x hx => by
    show σ.symm x = x
    rw [AlgEquiv.symm_apply_eq]
    exact (hσ x hx).symm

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

-- ===== S3.SB_Count =====
section

/-!
# Twisted orbit counting (obligation E2, abstract part)

`G` acts on an `Fq`-algebra `B` by `Fq`-algebra automorphisms, `A → B` with `B^G = A` (`Algebra.IsInvariant`),
`L` a finite field and `φ : L →ₐ[Fq] L`. For `y : B →ₐ[Fq] L` and `g : G` put `twist y g = y ∘ g`.
Main result `sum_card_twisted_eq`:
  `Σ_g #{y | y ∘ g = φ ∘ y} = |G| · #{z : A →ₐ[Fq] L | φ ∘ z = z, z lifts to B}`.
The proof uses only the transitivity of `G` on the lifts of a fixed `z` (`exists_twist_eq`, from Mathlib's
`exists_smul_of_under_eq` and `Ideal.Quotient.stabilizerHom_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise

namespace RamanujanPetersson.ZetaSB

section Abstract

variable {Fq : Type*} [CommRing Fq]
variable {B : Type*} [CommRing B] [Algebra Fq B]
variable {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G Fq B]
variable {L : Type*} [Field L] [Algebra Fq L]

variable (A : Type*) [CommRing A] [Algebra Fq A] [Algebra A B] [IsScalarTower Fq A B]

theorem res_comp (φ : L →ₐ[Fq] L) (y : B →ₐ[Fq] L) : res A (φ.comp y) = φ.comp (res A y) := rfl

end Abstract

end RamanujanPetersson.ZetaSB


end

-- ===== S3.RR_C =====
section

/-!
# Riemann-Roch, part C: the concrete instance for function fields

The abstract axioms of `RR_A` (`Data.Axioms`) hold for the places of a function field
`F / Fq` (unit S3-Places): the local index `[ball (n+1) : ball n] = q ^ deg P` (generic
Dedekind lemma `relIndex_ballG`), the product formula, `L(0)` = constants, and the Riemann
input with `B` the pole divisor of `x` and `C` the pole divisor of an integral basis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

/-! ### The local index at a place of a Dedekind domain -/

section LocalIndex

end LocalIndex

/-! ### The data of a function field -/

section FunctionField

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem aeval_xF (q : Fq[X]) : aeval (xF Fq F) q = algebraMap Fq[X] F q := by
  have := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom Fq Fq[X] F) X q
  rw [aeval_X_left_apply, IsScalarTower.coe_toAlgHom'] at this
  exact this

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.Zeta_C =====
section

/-!
# S3-ZetaSB, O5 part C: the power-series argument

* `powerSum_of_newton` (abstract): a sequence `a` with `a 0 = 1`, the Newton identity
  `(k + 1) a_{k+1} = Σ_{j=0}^{k} b_{j+1} a_{k-j}` and the recurrence `a_{k+2} + Q a_k = (1 + Q) a_{k+1}` for
  `k + 2 ≥ K` has `b_k = 1 + Q^k - Σ_i c_i^k` (`k ≥ 1`) for a multiset `c ⊆ ℂ` with at most `K - 1` elements.
  Proof: `P := (1 - X)(1 - Q X) Σ a_k X^k` is a polynomial of degree `< K` with `P(0) = 1`, so
  `P = Π (1 - c_i X)` over `ℂ`; compare the logarithmic derivatives `P' = P · G` (no logarithms, no inverses).
* `numPoints_powerSum`: for a function field with full constant field, with `δ = delta Fq F`,
  `N_{δk} = δ (1 + q^{δk} - Σ_i c_i^k)` for all `k ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.ZetaSB

section PS

open PowerSeries

theorem one_sub_mul_geom (r : ℂ) : (1 - C r * X) * PowerSeries.mk (fun i => r ^ (i + 1)) = C r := by
  ext n
  cases n with
  | zero => rw [coeff_zero_one_sub_mul, coeff_mk, coeff_zero_C, zero_add, pow_one]
  | succ n =>
    rw [coeff_succ_one_sub_mul, coeff_mk, coeff_mk, coeff_C, if_neg (Nat.succ_ne_zero n)]
    ring

theorem psumSeries_zero : psumSeries 0 = 0 := by
  ext n
  simp [psumSeries]

theorem psumSeries_cons (r : ℂ) (c : Multiset ℂ) :
    psumSeries (r ::ₘ c) = PowerSeries.mk (fun i => r ^ (i + 1)) + psumSeries c := by
  ext n
  simp [psumSeries, coeff_mk]

end PS

section Concrete

open Polynomial Places RR

end Concrete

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

theorem isoPoly_eval_of_ne (s : Finset ℂ) (z₀ z : ℂ) (hz : z ∈ s) (hne : z ≠ z₀) :
    (isoPoly s z₀).eval z = 0 := by
  unfold isoPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hz⟩) (by simp)

theorem isoPoly_eval_self_ne_zero (s : Finset ℂ) (z₀ : ℂ) : (isoPoly s z₀).eval z₀ ≠ 0 := by
  unfold isoPoly
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 fun h => (Finset.mem_erase.1 hw).1 h.symm

/-! ### (a) Vanishing -/

/-! ### (b) Growth -/

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

theorem powerSum_eq_sum_count_of_subset (A : Multiset ℂ) {T : Finset ℂ} (hT : A.toFinset ⊆ T)
    (m : ℕ) : (A.map (· ^ m)).sum = ∑ z ∈ T, (A.count z : ℂ) * z ^ m := by
  rw [powerSum_eq_sum_count]
  refine Finset.sum_subset hT fun z _ hz => ?_
  rw [Multiset.count_eq_zero.2 fun h => hz (Multiset.mem_toFinset.2 h), Nat.cast_zero, zero_mul]

/-! ### Sanity checks -/

end RamanujanPetersson.ExpSum


end

-- ===== S4.Def_RP_PicDescent_B1 =====
section

/-!
# S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`

`L / Fq` a finite field extension with an `Fq`-basis `c`.
* `polyCoord c P j ∈ Fq[X]`: the coordinate polynomials of `P ∈ L[X]`, `Σ_j P_j c_j = P`, `deg P_j ≤ deg P`.
* `exists_map_dvd`: every nonzero `q ∈ L[X]` divides a nonzero `d ∈ Fq[X]` (`L[X]` is integral over `Fq[X]`).
* `ratMap : Fq(x) →+* L(x)`, `ratMap_mem_Oinf` (it maps `O_∞(Fq)` into `O_∞(L)`).
* `exists_Oinf_coord`: every `a ∈ O_∞(L)` is `Σ_j g_j c_j` with `g_j ∈ O_∞(Fq)`, i.e. `O_∞(L) = L ⊗ O_∞(Fq)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial

section Coord

theorem intDegree_div_poly {K : Type*} [Field K] {p d : K[X]} (hp : p ≠ 0) (hd : d ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) d).intDegree =
      (p.natDegree : ℤ) - d.natDegree := by
  rw [RatFunc.intDegree_div (alg_ne_zero hp) (alg_ne_zero hd), RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial]

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {ι : Type*} [Fintype ι]

theorem coeff_polyCoord (c : Module.Basis ι Fq L) (P : L[X]) (j : ι) (i : ℕ) :
    (polyCoord c P j).coeff i = c.repr (P.coeff i) j := by
  simp only [polyCoord, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · have h0 : P.coeff i = 0 := by simpa using h
    rw [h0, map_zero, Finsupp.zero_apply]

end Coord

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_B2 =====
section

/-!
# S4-PicDescent, part B2: a generic constant field extension in coordinates

Setting of `RR.IsConstExt`: `F / Fq` a function field with full constant field (`constField Fq F = ⊥`),
`L / Fq` a finite extension with a power basis `pb`, and `F' / L` a function field with compatible maps
`F → F'`, `L → F'`, the same separating element (`hx`) and `[F' : F] = [L : Fq]` (`hdim`).
* `compat_poly`, `compat_rat`: the maps `Fq[x] → L[x] → F'` and `Fq(x) → L(x) → F'` factor through `F`.
* `natDegree_minpoly`: the image `α'` of `pb.gen` keeps its degree over `F` (coefficients of a factor of
  `μ` are algebraic over `Fq`, hence constants).
* `basisF`: the images of `pb.basis` form an `F`-basis of `F'`; `trace_algebraMap_L`:
  `Tr_{F'/F} (a) = Tr_{L/Fq} (a)` for `a ∈ L`.
* `coord_eq_trace`: coordinates are traces against the trace-dual basis `dualB pb`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial RR

section Compat

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

theorem compat_poly_hom (hx : algebraMap F F' (xF Fq F) = xF L F') :
    (algebraMap L[X] F').comp (mapRingHom (algebraMap Fq L)) =
      (algebraMap F F').comp (algebraMap Fq[X] F) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · have e1 : algebraMap L[X] F' (C (algebraMap Fq L a)) = algebraMap Fq F' a := by
      rw [IsScalarTower.algebraMap_apply Fq L F']
      exact (IsScalarTower.algebraMap_apply L L[X] F' _).symm
    have e2 : algebraMap Fq[X] F (C a) = algebraMap Fq F a :=
      (IsScalarTower.algebraMap_apply Fq Fq[X] F a).symm
    simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C]
    rw [e1, e2, ← IsScalarTower.algebraMap_apply Fq F F']
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X]
    exact hx.symm

end Compat

section Generic

end Generic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D2 =====
section

/-!
# S4-PicDescent, part D2: unramified Dedekind extensions, generic

* `A → B` Dedekind, finite, torsion free, formally unramified (`B ≅ A ⊗ L` for a separable `L`):
  every place `w` of `B` has ramification index `1` over `w.under A`, so
  `valuation_under : (w.under A).valuation K x = w.valuation L x'` (orders agree);
  the fibre over `v` is finite and nonempty, `Σ_{w | v} f(w|v) = [B : A]`, `#(A/v)^f = #(B/w)`.
* `pullH σ w = σ⁻¹(w)` for a ring automorphism `σ` of `B`: `valuation_pullH`
  (`(σ⁻¹ w).valuation x = w.valuation (σ x)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section Unram

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]

/-- **Orders agree** in an unramified extension. -/
theorem valuation_under [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K] [Algebra A L]
    [IsScalarTower A K L] [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
    (w : HeightOneSpectrum B) (x : K) :
    (w.under A).valuation K x = w.valuation L (algebraMap K L x) := by
  have h := HeightOneSpectrum.valuation_liesOver L (w.under A) w x
  rwa [ramificationIdx'_under, pow_one] at h

end Unram

section Equiv

end Equiv

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_DecSep =====
section

/-!
# S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group

`G` profinite acting continuously on a discrete `A`-algebra `B`, `P` a maximal ideal of `B`, `H ≤ G` open and
containing the stabilizer of `P`. Then some `x ∈ P` is fixed by `H` with `g • x ∉ P` for every `g ∉ H`
(prime avoidance in `B^H` against the finitely many primes `(g⁻¹ • P) ∩ B^H`, `g ∉ H`; they differ from
`P ∩ B^H` by transitivity of `H` on the primes over `P ∩ B^H`).
-/

set_option autoImplicit false

open Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.DecSep

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {G : Type*} [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]

omit [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B] in
theorem under_smul_mul (P : Ideal B) (H : Subgroup G) [SMulCommClass H A B] (g : G) (h : H) :
    ((g * h)⁻¹ • P).under (FixedPoints.subalgebra A B H) = (g⁻¹ • P).under (FixedPoints.subalgebra A B H) := by
  ext x
  change (x : B) ∈ (g * h)⁻¹ • P ↔ (x : B) ∈ g⁻¹ • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, inv_inv,
    mul_smul, fix_mem H x h]

end RamanujanPetersson.EtCompact.DecSep

end


end

-- ===== S4.Def_RP_Kummer_Fix =====
section

/-!
# S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels

`pi1geo A K q` (automorphisms of `K_U` fixing every constant) has fixed field `⋃_k K(𝔽_{p^k}) ∩ K_U`
(infinite Galois correspondence on `K_U / K`):

* `fixed_iff_mem_constLevel`: `x ∈ K_U` is fixed by `π₁^geo` iff `x ∈ constLevel K p k` for some `k > 0`;
* `mem_rad_pi1geo_iff`: `α ∈ rad π₁^geo N` iff `α ^ N` lies in some constant level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

section Fix

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The constants of `K_U` (of level `q`) generate an intermediate field of `K_U / K`. -/
def constFieldU (q : ℕ) : IntermediateField K (maxUnram A K) :=
  IntermediateField.adjoin K {x | IsConst q x}

end Fix

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_Res =====
section

/-!
# S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants

For a nonzero prime `Q` of the pro-chart `B = proChart A K R0` with finite residue ring `R0 ⧸ (Q ∩ R0)` of order a
power of `q = p^e`, and assuming `K_U` contains primitive `(q^a - 1)`-th roots of unity for every `a ≥ 1`:

* `constSub`: the constants of `K_U` that lie in `B` form a subring;
* `const_eq_of_sub_mem`: two constants congruent mod a proper ideal are equal;
* `exists_const_sub_mem`: every element of `B` is congruent mod `Q` to a constant;
* `resEquiv`: so `constSub ≃+* B ⧸ Q`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section Field

variable {L : Type} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p] (e : ℕ)

theorem isConst_one : IsConst (p ^ e) (1 : L) := ⟨1, one_pos, one_pow _⟩

theorem isConst_zero : IsConst (p ^ e) (0 : L) :=
  ⟨1, one_pos, zero_pow (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩

end Field

section Res

end Res

end

end RamanujanPetersson.CP4a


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

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

theorem mapC_mul_geomMat (A : Matrix n n R) :
    A.map PowerSeries.C * geomMat A = fun i j => PowerSeries.mk fun k => (A ^ (k + 1)) i j := by
  ext i j k
  simp [Matrix.mul_apply, geomMat, map_sum, PowerSeries.coeff_C_mul, pow_succ', Matrix.mul_apply]

theorem geomMat_mul_mapC (A : Matrix n n R) :
    geomMat A * A.map PowerSeries.C = fun i j => PowerSeries.mk fun k => (A ^ (k + 1)) i j := by
  ext i j k
  simp [Matrix.mul_apply, geomMat, map_sum, PowerSeries.coeff_mul_C, pow_succ, Matrix.mul_apply]

end Mat

section Transfer

end Transfer

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_FE =====
section

/-!
# S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius

* `zeta_RH_FE` (function fields with full constant field): the inverse zeta roots `c` (S3-ZetaSB `zeta_shape`)
  satisfy `#c = 2g`, `‖c_i‖ = √q` (RH equality, from `Π c_i = q^g` of CoreA `card_eq_two_genus`), `0 ∉ c`,
  `conj c = c`, the functional equation `{q / c_i} = {c_i}`, and `Π (X - c_i)` is the image of a monic `P0 ∈ ℤ[X]`.
* `det_mul_charpolyRev_of_mul_eq`: `G M = q` gives `det M · det(1 - X G) = (-1)^d · χ_M(q X)`.
* `exists_trace_pow_frob` (review R4): if `χ_M = P0`, `P0 = Π (X - c_i)` over `ℂ`, `{q / c_i} = {c_i}` and
  `G M = q` with `q` a unit, then `tr(M^(k+1))`, `tr(G^(k+1))` and `Σ c_i^(k+1)` are one integer `s k`.
  (`M` = arithmetic Frobenius `π` on `T_l`, `G = q π⁻¹` = geometric Frobenius on `H^1`.)
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

section Alg

variable {K : Type*} [Field K]

theorem roots_prod_one_sub (A : Multiset K) (hA : (0 : K) ∉ A) :
    (A.map fun a => 1 - Polynomial.C a * X).prod.roots = A.map (·⁻¹) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := fun h => hA (h ▸ Multiset.mem_cons_self a s)
    have hs : (0 : K) ∉ s := fun h => hA (Multiset.mem_cons_of_mem h)
    have hlin : (1 - Polynomial.C a * X : K[X]) = Polynomial.C (-a) * (X - Polynomial.C a⁻¹) := by
      have e : Polynomial.C (-a) * Polynomial.C a⁻¹ = (-1 : K[X]) := by
        rw [← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ ha, Polynomial.C_neg, Polynomial.C_1]
      rw [mul_sub, e, Polynomial.C_neg]
      ring
    have hne := prod_one_sub_ne_zero (a ::ₘ s)
    rw [Multiset.map_cons, Multiset.prod_cons] at hne ⊢
    rw [roots_mul hne, ih hs, hlin, roots_C_mul _ (neg_ne_zero.mpr ha), roots_X_sub_C, Multiset.map_cons,
      Multiset.singleton_add]

end Alg

section Mat

end Mat

section Concrete

open Places RR ZetaSB

end Concrete

end RamanujanPetersson.CP4a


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

theorem norm_pow_sub_one_le {x : K} (hx : ‖x‖ = 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  calc ‖∑ i ∈ range n, x ^ i‖ * ‖x - 1‖ ≤ 1 * ‖x - 1‖ :=
        mul_le_mul_of_nonneg_right (norm_geom_sum_le_one hx n) (norm_nonneg _)
    _ = ‖x - 1‖ := one_mul _

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Div =====
section

/-!
# S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`

`A` with every element killed by a power of `l` and `A[l]` finite. There is `k0` with
`l^k0 A = l^(k0+j) A` for all `j`; `D := l^k0 A` is divisible, `A = A[l^k0] + D`, `A ⧸ D` is finite,
every `A[l^k]` is finite, and `A[l] ⊆ D` forces `D = A`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.CoreA

variable {A : Type*} [AddCommGroup A]

@[simp] theorem smulHom_apply (n : ℕ) (x : A) : smulHom A n x = n • x := rfl

theorem mem_range_smulHom {n : ℕ} {x : A} : x ∈ (smulHom A n).range ↔ ∃ a, n • a = x := by
  rw [AddMonoidHom.mem_range]; rfl

section Stable

end Stable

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

theorem tateBasis_one : tateBasis hdiv b1 1 = b1 := rfl

theorem tateBasis_succ (hb1 : ∀ i, l • b1 i = 0) (N : ℕ) (i : Fin s) :
    l • tateBasis hdiv b1 (N + 1) i = tateBasis hdiv b1 N i := by
  cases N with
  | zero => exact hb1 i
  | succ N =>
    show l • Classical.choose (hdiv (tateBasis hdiv b1 (N + 1) i)) = _
    exact Classical.choose_spec (hdiv _)

end Basis

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Main =====
section

/-!
# S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius

Abstract form of Core A. `A` is `l`-primary torsion, `pi : A →+ A` has finite orbits, the fixed points of
`pi ^ m` number `l ^ nu m`, `nu m ≤ C + e v_l(m)`, and `nu (d l^j) = C' + e j` along `d0 ∣ d`. Then
`D = l^k0 A` is divisible with `A ⧸ D` finite (the part `Phi`), `T_l D` is free of rank `e` over `ℤ_[l]`
(coordinates `tateMap`, Frobenius matrix `M`), `v det (1 - M^n)` equals `nu n` up to the bounded `Phi`
contribution and exactly when `Phi = 0`, and `Phi = 0` iff `A` is `l`-divisible iff `#A[l] = l ^ e`.
-/

set_option autoImplicit false

open scoped Matrix

namespace RamanujanPetersson.CoreA

variable {A : Type*} [AddCommGroup A]

theorem torsD {l : ℕ} (htors : ∀ x : A, ∃ k, l ^ k • x = 0) (n : ℕ) :
    ∀ x : (smulHom A n).range, ∃ k, l ^ k • x = 0 := fun x => by
  obtain ⟨k, hk⟩ := htors x
  exact ⟨k, Subtype.ext (by rw [AddSubgroup.coe_nsmul, hk, AddSubgroup.coe_zero])⟩

section Top

end Top

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_PicDescent_H90 =====
section

/-!
# S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields

* `pnorm τ u i = Π_{j<i} τ^j u` (partial norms); `pnorm τ u k` is the norm when `τ` has order `k`.
* `hilbert90_cyclic`: for an automorphism `τ` of order `k > 0` of a field `E`, `pnorm τ u k = 1` implies
  `u = τ g / g` for some `g ≠ 0` (Dedekind independence of the characters `τ^i`, `i < k`).
* `pnorm_frob_eq_norm`, `exists_pnorm_frob_eq`: for finite fields `L / K` with the arithmetic Frobenius
  `x ↦ x^q`, `pnorm` is the field norm, and it is surjective onto `K` (this is `Br(F_q) = 0` in the form
  the descent needs).
-/

set_option autoImplicit false

namespace RamanujanPetersson.PicDescent

section Hilbert90

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem pnorm_zero (τ : E ≃ₐ[K] E) (u : E) : pnorm τ u 0 = 1 := by
  simp [pnorm]

theorem pnorm_succ (τ : E ≃ₐ[K] E) (u : E) (i : ℕ) : pnorm τ u (i + 1) = u * τ (pnorm τ u i) := by
  unfold pnorm
  rw [Finset.prod_range_succ', pow_zero, AlgEquiv.one_apply, map_prod, mul_comm _ u]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [pow_succ', AlgEquiv.mul_apply]

theorem pnorm_mul (τ : E ≃ₐ[K] E) (u v : E) (i : ℕ) :
    pnorm τ (u * v) i = pnorm τ u i * pnorm τ v i := by
  unfold pnorm
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => map_mul _ _ _

theorem pnorm_ne_zero (τ : E ≃ₐ[K] E) {u : E} (hu : u ≠ 0) (i : ℕ) : pnorm τ u i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => (map_ne_zero _).2 hu

end Hilbert90

section FiniteNorm

end FiniteNorm

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_C2 =====
section

/-!
# S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`

`F_n = Fc Fq F Ω n` over `L_n = Lc Fq Ω n` (`Ω` algebraically closed, `#L_n = q ^ n`).
* `numPoints_Fc`: `N_k(F_n) = N_{nk}(F)`.
* `classNumber_Fc`: for any multiset `c` with `N_m(F) = 1 + q^m - Σ c_i^m` (`m ≥ 1`),
  `#Pic⁰(F_n) = Π (1 - c_i ^ n)`.
* `Lpoly c n = Π (1 - c_i^n t)`, the `L`-polynomial of `F_n`; `classNumber_Fc_zeta`: with the zeta multiset of
  `F` (`|c_i| ≤ √q`, at most `2g` roots), `h_n = #Pic⁰(F_n) = L_n(1) = Π (1 - c_i ^ n)` for every `n ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

theorem eval_one_Lpoly (c : Multiset ℂ) (n : ℕ) :
    (Lpoly c n).eval 1 = (c.map fun z => 1 - z ^ n).prod := by
  rw [Lpoly, eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun z _ => by simp

section ClassNumber

end ClassNumber

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacRRFam_H =====
section

/-!
# Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (no finiteness, no perfectness),
`ffDataK K F` satisfies all axioms `AxiomsK` (`ffDataK_axioms`): the Riemann input uses the pole
divisor `B` of `x` and the pole divisor `C` of an integral basis (Fintype-free port of S3 `RR_C`).
Consequences: Riemann-Roch `riemannRochFK`, and for `constField K F = ⊥` (e.g. a geometrically
integral curve) `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1` (`ellFK_eq_of_deg`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section RiemannInputK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem aeval_xFK (q : K[X]) : aeval (xF K F) q = algebraMap K[X] F q := by
  have := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K K[X] F) X q
  rw [aeval_X_left_apply, IsScalarTower.coe_toAlgHom'] at this
  exact this

end RiemannInputK

end RamanujanPetersson.RR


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

theorem det_cons (M : Matrix (Fin m) (Fin (m + 1)) R) (v : Fin (m + 1) → R) :
    (Matrix.of (Fin.cons v (fun i => M i) : Fin (m + 1) → Fin (m + 1) → R)).det =
      ∑ j, v j * crossVec M j := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (Matrix.of (Fin.cons v (fun i => M i) : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ
      j.succAbove = M.submatrix id j.succAbove := by
    ext a b
    simp
  rw [hs, crossVec, Matrix.of_apply, Fin.cons_zero]
  ring

theorem crossVec_map {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix (Fin m) (Fin (m + 1)) R) :
    crossVec (M.map f) = fun j => f (crossVec M j) := by
  funext j
  simp only [crossVec, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

end Cross

section Field

variable {K : Type*} [Field K] {m p : ℕ}

theorem surjective_of_crossVec_ne_zero (M : Matrix (Fin m) (Fin (m + 1)) K) (hc : crossVec M ≠ 0) :
    Function.Surjective M.mulVecLin := by
  obtain ⟨j, hj⟩ : ∃ j, crossVec M j ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hdet : (M.submatrix id j.succAbove).det ≠ 0 := by
    intro h0
    apply hj
    rw [crossVec, h0, mul_zero]
  have hsurj : Function.Surjective (M.submatrix id j.succAbove).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨Fin.insertNth j 0 x, ?_⟩
  rw [← hx]
  funext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
  rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same, mul_zero, zero_add]
  simp only [Fin.insertNth_apply_succAbove]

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

variable {R : Type*} [CommRing R] {m : ℕ}

theorem crossVec_mul (E : Matrix (Fin m) (Fin m) R) (F : Matrix (Fin m) (Fin (m + 1)) R) :
    crossVec (E * F) = E.det • crossVec F := by
  funext j
  have hs : (E * F).submatrix id j.succAbove = E * F.submatrix id j.succAbove := by
    ext a b
    simp [Matrix.mul_apply]
  simp only [crossVec, Pi.smul_apply, smul_eq_mul, hs, Matrix.det_mul]
  ring

end CrossMul

section Unit

end Unit

section Trace

end Trace

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Pres =====
section

/-!
# S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`

`L' , L ⊆ B` finite-dimensional `k`-subspaces with `s • L' ⊆ L`, bases `α` of `L'` and `β` of `L`
(indexed by `Fin a ⊕ Fin N`), and `e : Fin N → L`. `presDet = Δ_1 = det_β [s α | e]`.
* `linIndep_mk_of_presDet`: if `L ∩ (s) = s L'` and `Δ_1 ≠ 0`, the images of `e` in `B ⧸ (s)` are independent.
* `presDet_ne_zero_of_linIndep`: conversely (`B` a domain, `s ≠ 0`), independence of the images gives `Δ_1 ≠ 0`.
* `det_pres_charpoly`: if `Δ_1 ≠ 0`, the images of `e` form a basis and `w e_i ∈ L`, then
  `det [s α | X e - w e] = Δ_1 · charpoly (mult. by w on B ⧸ (s))` (all columns in `β`-coordinates).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Polynomial Module Matrix

section Pres

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]
variable (s : B) {L L' : Submodule k B} (hsL : ∀ y ∈ L', s * y ∈ L)
variable {a N : ℕ} (α : Basis (Fin a) k L') (β : Basis (Fin a ⊕ Fin N) k L)
variable {e : Fin N → B} (he : ∀ i, e i ∈ L)

/-- `Δ_1 = det_β [s α | e]`. -/
noncomputable def presDet : k := β.det (presFam s hsL α he)

theorem coe_presFam_sum (G : Fin a ⊕ Fin N → k) :
    ((∑ r, G r • presFam s hsL α he r : L) : B) =
      ∑ b, G (Sum.inl b) • (s * (α b : B)) + ∑ i, G (Sum.inr i) • e i := by
  rw [Fintype.sum_sum_type]
  simp [presFam]

end Pres

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Fam =====
section

/-!
# S4-JacLaw, file O6b: the Δ-ratio presentation in families

`c : Fin n → S` (coefficients in a `k`-algebra `S`, e.g. the kernel vector in `S_d`) and `h : Fin n → B`
give at each `k`-point `x` of `S` the section `secAt c h x = Σ_l x(c_l) h_l`. With `h_l L' ⊆ L` the
presentation matrices of `O4b` (`Pres`) become matrices over `S` (`famPres`, `famDet`), polynomial in `c`,
whose values at `x` are `presDet` and the `Δ_{X - w}` determinant at `secAt c h x` (`map_famPres`,
`map_famDet`); with `det_pres_charpoly` this is `C presDet * charpoly` (`map_famDet_eq`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Polynomial Module Matrix

section Fam

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]
variable {S : Type*} [CommRing S] [Algebra k S]
variable {n : ℕ} (c : Fin n → S) (h : Fin n → B)

variable {L L' : Submodule k B} (hhL : ∀ l, ∀ y ∈ L', h l * y ∈ L)

include hhL in
theorem secAt_mul_mem (x : S →ₐ[k] k) : ∀ y ∈ L', secAt c h x * y ∈ L := by
  intro y hy
  simp only [secAt, Finset.sum_mul, smul_mul_assoc]
  exact Submodule.sum_mem _ fun l _ => L.smul_mem _ (hhL l y hy)

variable {a N : ℕ} (α : Basis (Fin a) k L') (β : Basis (Fin a ⊕ Fin N) k L)
variable {e : Fin N → B} (he : ∀ i, e i ∈ L)

/-- `Δ_1` in the family. -/
noncomputable def famPres : S :=
  (fromCols (famBlock c h hhL α β) ((β.toMatrix fun i => (⟨e i, he i⟩ : L)).map (algebraMap k S))).det

variable (w : B) (hw : ∀ i, w * e i ∈ L)

/-- `Δ_{X - w}` in the family, a polynomial over `S`. -/
noncomputable def famDet : S[X] :=
  (fromCols ((famBlock c h hhL α β).map C)
    (((β.toMatrix fun i => (⟨e i, he i⟩ : L)).map C * scalar (Fin N) (X : k[X]) -
      (β.toMatrix fun i => (⟨w * e i, hw i⟩ : L)).map C).map (Polynomial.map (algebraMap k S)))).det

end Fam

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

/-- The eigenvector basis. -/
noncomputable def eigBasis : Basis ι k C :=
  Basis.mk (linearIndependent_eigen hlam hv hwv)
    ((linearIndependent_eigen hlam hv hwv).span_eq_top_of_card_eq_finrank' hcard).ge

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

@[reassoc (attr := simp)]
lemma liftO_ι {T Z : Scheme.{u}} (U : Z.Opens) (f : T ⟶ Z) (h : ∀ x, f x ∈ U) :
    liftO U f h ≫ U.ι = f :=
  IsOpenImmersion.lift_fac _ _ _

section Generic

variable {X P : Scheme.{u}} {Ω : P.Opens} {Φ : Ω.toScheme ⟶ P} [IsOpenImmersion Φ] {i : X ⟶ P}

@[reassoc (attr := simp)]
lemma trR_ι {X P : Scheme.{u}} (i : X ⟶ P) (Ω : P.Opens) : trR i Ω ≫ Ω.ι = (i ⁻¹ᵁ Ω).ι ≫ i :=
  Scheme.Hom.resLE_comp_ι _ _

end Generic

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]

/-- The section `x ↦ (x, b)` of the first projection. -/
noncomputable def secR (b : X) (hb : IsClosed {b}) : X ⟶ pullback sX sX :=
  pullback.lift (𝟙 X) (sX ≫ pointOfClosedPoint sX b hb) (by simp)

@[reassoc (attr := simp)] lemma secL_fst (a : X) (ha : IsClosed {a}) :
    secL a ha ≫ pullback.fst sX sX = sX ≫ pointOfClosedPoint sX a ha := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma secL_snd (a : X) (ha : IsClosed {a}) :
    secL (sX := sX) a ha ≫ pullback.snd sX sX = 𝟙 X := pullback.lift_snd _ _ _

namespace StrictChunk

end StrictChunk

namespace StrictChunk

end StrictChunk

end Chunk

end RamanujanPetersson.JacChunk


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

variable {X Y Z : Scheme.{u}}

lemma restrict_hom_apply (f : X.PartialMap Y) (U : X.Opens) (hU : Dense (U : Set X))
    (hU' : U ≤ f.domain) (x : U) : (f.restrict U hU hU').hom x = f.hom ⟨x.1, hU' x.2⟩ := by
  change f.hom (X.homOfLE hU' x) = _
  exact congrArg f.hom (Subtype.ext (val_eq_of_comp_ι (X.homOfLE_ι hU') x))

variable [PreirreducibleSpace X] [Nonempty Y]

lemma comp_hom_apply (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z)
    (x : (f.comp g).domain) (hx : x.1 ∈ f.domain) (hx' : f.hom ⟨x.1, hx⟩ ∈ g.domain) :
    (f.comp g).hom x = g.hom ⟨f.hom ⟨x.1, hx⟩, hx'⟩ := by
  have h1 : ((f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv x).1 = ⟨x.1, hx⟩ :=
    Subtype.ext (congrArg (fun φ => φ x) (Scheme.Hom.isoImage_inv_ι f.domain.ι (f.hom ⁻¹ᵁ g.domain)))
  have h2 := val_eq_of_comp_ι (morphismRestrict_ι f.hom g.domain)
    ((f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv x)
  change g.hom ((f.hom ∣_ g.domain) ((f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv x)) = _
  refine congrArg g.hom (Subtype.ext ?_)
  exact h2.trans (congrArg f.hom h1)

end Values

section Identity

end Identity

end RamanujanPetersson.JacChunk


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

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable [IrreducibleSpace X]

/-- Composition `a * b = a ∘ b` (first `b`, then `a`). -/
noncomputable instance : Monoid (DomRat k X) where
  mul a b := haveI := a.2.1; haveI := b.2.1; haveI := a.2.2; haveI := b.2.2
    ⟨b.1.comp a.1, inferInstance, inferInstance⟩
  one := ⟨Scheme.RationalMap.id X, inferInstance, inferInstance⟩
  mul_assoc a b c := by
    haveI := a.2.1; haveI := b.2.1; haveI := c.2.1
    exact Subtype.ext (Scheme.RationalMap.comp_assoc c.1 b.1 a.1).symm
  one_mul a := by
    haveI := a.2.1
    exact Subtype.ext (Scheme.RationalMap.comp_id a.1)
  mul_one a := Subtype.ext (Scheme.RationalMap.id_comp a.1)

end Germ

section PartialIso

end PartialIso

section Chunk

namespace StrictChunk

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

omit [IsReduced X] in
lemma homOfLE_comp_apply {Y : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) (f : V.toScheme ⟶ Y) (x : U) :
    (X.homOfLE h ≫ f) x = f ⟨x.1, h x.2⟩ := by
  change f (X.homOfLE h x) = _
  exact congrArg f (Subtype.ext (val_eq_of_comp_ι (X.homOfLE_ι h) x))

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_RC =====
section

/-!
# Group chunk A6, part 1 (unit S4-JacChunkA): re-charting

`Takes σ x y` says that the maximal representative of `σ : Bir k X` is defined at `x` with value `y`.
For a strict chunk `C`, `σ ∈ C.H` and closed points `x y`:
* `RC_fwd`: `Takes σ x y → σ * λ_x = λ_y`;
* `RC_bwd`: `σ * λ_x = λ_y → Takes σ x y`;
* `RC_W`: `Takes σ x y → x ∈ W σ`, and `lamB_inj`: `λ_x = λ_y → x = y`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

lemma pi_mem_target {X : Scheme.{u}} (f : X.PartialIso X) (u : X) (hu : u ∈ f.toPartialMap.domain) :
    f.toPartialMap.hom ⟨u, hu⟩ ∈ f.symm.toPartialMap.domain :=
  (congrArg (· ∈ f.target) (val_eq_of_comp_ι (φ := f.iso.hom) (ψ := f.toPartialMap.hom) rfl ⟨u, hu⟩)).mp
    (f.iso.hom ⟨u, hu⟩).2

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_GPt =====
section

/-!
# Group chunk B6, part 2a (unit S4-JacChunkB): `k`-points and translations of a group scheme `G'` over `k`

For `G' : Over (Spec k)` locally of finite type (`k` algebraically closed), `k`-points `𝟙_ ⟶ G'` form a group when
`G'` is a group object (`open MonObj`). This file gives:
* `ev a`: the closed point named by a `k`-point; `ev_inj`, `kp` (the `k`-point at a closed point), `ev_kp`, `kp_ev`;
* `ev_mul`: the product of `k`-points is `μ` at the closed point of `G' ×_k G'` with the two coordinates;
* `tr θ = (toUnit ≫ θ) * 𝟙 : G' ⟶ G'` (left translation), `kp_tr : a ≫ tr θ = θ * a`, `tr_tr`, `tr_one`, `trIso`,
  `tr_ev : (tr θ).left (ev a) = ev (θ * a)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory MonObj

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

namespace GrpPt

variable (G' : Over (Spec (.of k))) [LocallyOfFiniteType G'.hom]

lemma ev_inj {a b : 𝟙_ (Over (Spec (.of k))) ⟶ G'} (h : ev G' a = ev G' b) : a = b :=
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq G'.hom (Over.w a) (Over.w b) h)

lemma ev_comp {B : Over (Spec (.of k))} (a : 𝟙_ (Over (Spec (.of k))) ⟶ B) (f : B ⟶ G') :
    ev G' (a ≫ f) = f.left (a.left (IsLocalRing.closedPoint k)) := rfl

end GrpPt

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

theorem sub_mul_uc {x : F} (hx : Transcendental k x) (c d : k) :
    (x - algebraMap k F d) * uc x c = 1 + algebraMap k F (c - d) * uc x c := by
  have h := sub_ne_zero_of_tr hx c
  rw [uc, map_sub]
  field_simp
  ring

/-- `P_A = k[1/(x - c) : c ∈ A]`. -/
noncomputable def polyA (x : F) (A : Finset k) : Subalgebra k F := Algebra.adjoin k (uc x '' (A : Set k))

theorem uc_mem_polyA (x : F) {A : Finset k} {c : k} (hc : c ∈ A) : uc x c ∈ polyA x A :=
  Algebra.subset_adjoin ⟨c, hc, rfl⟩

theorem polyA_mono (x : F) {A A' : Finset k} (h : A ⊆ A') : polyA x A ≤ polyA x A' :=
  Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr h))

/-- The chart ring `B_A`: the integral closure of `P_A` in `F`. -/
noncomputable def chartRing (x : F) (A : Finset k) : Subalgebra k F :=
  (integralClosure (polyA x A) F).restrictScalars k

theorem mem_chartRing {x : F} {A : Finset k} {y : F} : y ∈ chartRing x A ↔ IsIntegral (polyA x A) y := Iff.rfl

/-- `w = ∏_{d ∈ D} (x - d)/(x - c0)`. -/
noncomputable def wt (x : F) (c0 : k) (D : Finset k) : F := ∏ d ∈ D, (x - algebraMap k F d) * uc x c0

theorem wt_ne_zero {x : F} (hx : Transcendental k x) (c0 : k) (D : Finset k) : wt x c0 D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun d _ =>
    mul_ne_zero (sub_ne_zero_of_tr hx d) (inv_ne_zero (sub_ne_zero_of_tr hx c0))

/-- Clearing denominators in an integral equation: if `R'` lies in `R[1/w]`, then a multiple `w^n b` of an element `b`
integral over `R'` is integral over `R`. -/
theorem exists_pow_mul_isIntegral {R R' : Subalgebra k F} {w : F} (hw : w ∈ R)
    (h : ∀ y ∈ R', ∃ n : ℕ, w ^ n * y ∈ R) {b : F} (hb : IsIntegral R' b) :
    ∃ n : ℕ, IsIntegral R (w ^ n * b) := by
  obtain ⟨p, hp, hpb⟩ := hb
  set q : F[X] := p.map (algebraMap R' F) with hqdef
  have hq : q.Monic := hp.map _
  have hqb : q.eval b = 0 := by rw [hqdef, eval_map]; exact hpb
  have hcoeff : ∀ i, q.coeff i ∈ R' := fun i => by
    rw [hqdef, coeff_map]
    exact (p.coeff i).2
  choose m hm using fun i => h _ (hcoeff i)
  set N := ∑ i ∈ Finset.range (q.natDegree + 1), m i
  have hN : ∀ i ≤ q.natDegree, w ^ N * q.coeff i ∈ R := fun i hi =>
    pow_mul_mem_of_le hw (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (hm i)
  have hc : ∀ i, q.coeff i * (w ^ N) ^ (q.natDegree - i) ∈ R := by
    intro i
    rcases lt_trichotomy i q.natDegree with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, q.natDegree - i = j + 1 := ⟨q.natDegree - i - 1, by omega⟩
      have e : q.coeff i * (w ^ N) ^ (j + 1) = (w ^ N) ^ j * (w ^ N * q.coeff i) := by ring
      rw [hj, e]
      exact R.mul_mem (R.pow_mem (R.pow_mem hw _) _) (hN i hi.le)
    · rw [hi, hq.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]
      exact R.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact R.zero_mem
  have hlift : q.scaleRoots (w ^ N) ∈ Polynomial.lifts (algebraMap R F) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    exact ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨p', hp'1, -, hp'2⟩ :=
    lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff _).mpr hq)
  refine ⟨N, p', hp'2, ?_⟩
  rw [← eval_map, hp'1, scaleRoots_eval_mul, hqb, mul_zero]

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

theorem transcendental_uc (hx : Transcendental k x) (c : k) : Transcendental k (uc x c) := by
  intro h
  apply hx
  have h1 : IsAlgebraic k (x - algebraMap k F c) := IsAlgebraic.inv_iff.mp h
  simpa using h1.add (isAlgebraic_algebraMap (R := k) (A := F) c)

theorem polyA_singleton (x : F) (c : k) : polyA x {c} = Algebra.adjoin k {uc x c} := by
  rw [polyA, Finset.coe_singleton, Set.image_singleton]

theorem adjoin_uc_eq (hx : Transcendental k x) (c : k) : k⟮uc x c⟯ = k⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (sub_mem (IntermediateField.mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ c))
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h : (uc x c)⁻¹ + algebraMap k F c = x := by rw [uc, inv_inv, sub_add_cancel]
    exact (congrArg (· ∈ k⟮uc x c⟯) h).mp
      (add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self k (uc x c))) (IntermediateField.algebraMap_mem _ c))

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

/-- The Möbius coordinate `1/(X - c)` of `K(X)`. -/
noncomputable def mobU (c : K) : RatFunc K := JacSym.uc (RatFunc.X : RatFunc K) c

theorem transcendental_mobU (c : K) : Transcendental K (mobU K c) :=
  JacSym.transcendental_uc RatFunc.transcendental_X c

end Mob

section Syn

end Syn

section SynPlace

end SynPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_RfinSyn =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms

For `x = algebraMap K[X] F X` and `c : K`, the chart ring `chartRing x {c}` (the integral closure of `K[1/(x - c)]`)
is the ring of `x'`-integers of the synonym `SynF K F c` (coordinate `x' = 1/(x - c)`), as subsets of `F`:
* `ucPoly c : K[X] →ₐ[K] K[1/(x - c)]` (surjective), `synAlg_eq` (the structure map of `SynF` factors through it);
* **`mem_rfinSyn_iff`**, `chartRing_map_synEquiv`, `rfinSynEquiv : chartRing x {c} ≃ₐ[K] (x'-integers)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

section RfinSyn

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F]
  [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] (c : K)

/-- `K[X] → K[1/(x - c)]`, `X ↦ 1/(x - c)`. -/
noncomputable def ucPoly : K[X] →ₐ[K] JacSym.polyA (algebraMap K[X] F X) {c} :=
  aeval (⟨JacSym.uc (algebraMap K[X] F X) c, JacSym.uc_mem_polyA _ (Finset.mem_singleton_self c)⟩ :
    JacSym.polyA (algebraMap K[X] F X) {c})

end RfinSyn

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJConv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`

`F' = SynF K F c0` has coordinate `x' = 1/(x - c0)`. Every `w ∈ Rfin K F` has `x'^n w ∈ Rfin K F'`
(`exists_uc_pow_mul_chartRing`), so a `K`-point `e'` of `Rfin K F'` with `e'(x') ≠ 0` gives the `K`-point
`tpH e' : w ↦ e'(x'^n w)/e'(x')^n` of `Rfin K F` (`tp_eq`: independent of `n`), with the same place
(`synPlace_tpH`). `convSym`: a map `Sym^n(Rfin F') → R` with `N(x')` a unit becomes `Sym^n(Rfin F) → R`
(`liftPts`), with `divMap_Zdiv_convSym` for the divisors of its points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section AJConv

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- `K[X] → K[x]`. -/
noncomputable def xPoly : K[X] →ₐ[K] polyX K F :=
  aeval (⟨algebraMap K[X] F X, Algebra.self_mem_adjoin_singleton K _⟩ : polyX K F)

section ConvSym

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_CoreB_Dim =====
section

/-!
# Core B, O1: the heights on the Jacobian are bounded

* `ringKrullDim_le_of_finiteType`: a finite type algebra over a field has finite Krull dimension.
* `exists_coheight_le_of_isAffineOpen`: on an affine open of a scheme locally of finite type over a field,
  the coheights are bounded.
* `exists_height_le`: a quasi-compact scheme locally of finite type over a field has bounded heights
  (for the specialization order).
* `exists_height_max`: a bound on heights is attained by a least bound `g`.
* `exists_dim_Jac`: `∃ g, (∀ x, height x ≤ g) ∧ ∃ x, g ≤ height x` on `Jac K F`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open CategoryTheory AlgebraicGeometry Order

universe u

lemma exists_coheight_le_of_isAffineOpen {X : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ n : ℕ, ∀ x ∈ U, coheight x ≤ n := by
  have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
    (HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType) (f := f)).1 inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have hs : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective
  obtain ⟨n, hn⟩ := ringKrullDim_le_of_finiteType _
    (h1.comp (RingHom.FiniteType.of_surjective _ hs))
  refine ⟨n, fun x hx => ?_⟩
  rw [← SetLike.mem_coe, ← hU.range_fromSpec] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [coheight_eq_of_isOpenImmersion hU.fromSpec, ← idealHeight_eq_coheight]
  have : y.asIdeal.IsPrime := PrimeSpectrum.isPrime y
  have h2 := (Ideal.height_le_ringKrullDim_of_isPrime (I := y.asIdeal)).trans hn
  exact_mod_cast h2

end RamanujanPetersson.CoreB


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

/-- Sections are regular: `ord_z a ≥ 0` at every point of `U`. -/
lemma ord_germ_nonneg {U : X.Opens} [Nonempty U] (a : Γ(X, U)) {z : X} (hz : z ∈ U) :
    0 ≤ Scheme.ord (X.germToFunctionField U a) z := by
  by_cases ha : a = 0
  · simp [ha]
  have h := Scheme.ord_le_smul hz ha (1 : X.functionField)
  rw [ord_one, Algebra.smul_def, mul_one] at h
  exact h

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

set_option backward.isDefEq.respectTransparency.types false in
/-- The maximal ideal of the stalk at `fromSpec y` is generated by the germs of the elements of `y`. -/
lemma maximalIdeal_stalk_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (y : PrimeSpectrum Γ(X, U)) :
    maximalIdeal (X.presheaf.stalk (hU.fromSpec y)) =
      y.asIdeal.map (X.presheaf.germ U (hU.fromSpec y) (fromSpec_mem hU y)).hom := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, fromSpec_mem hU y⟩
  have : y.asIdeal.IsPrime := y.isPrime
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y (fromSpec_mem hU y)
  exact (IsLocalization.AtPrime.map_eq_maximalIdeal y.asIdeal
    (X.presheaf.stalk (hU.fromSpec y))).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma height_comap_germ {U : X.Opens} (hU : IsAffineOpen U) (y : PrimeSpectrum Γ(X, U))
    (Q : Ideal (X.presheaf.stalk (hU.fromSpec y))) :
    (Q.comap (X.presheaf.germ U (hU.fromSpec y) (fromSpec_mem hU y)).hom).height = Q.height := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, fromSpec_mem hU y⟩
  have : y.asIdeal.IsPrime := y.isPrime
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y (fromSpec_mem hU y)
  exact IsLocalization.height_under y.asIdeal.primeCompl Q

set_option backward.isDefEq.respectTransparency.types false in
lemma comap_germ_le {U : X.Opens} (hU : IsAffineOpen U) (y : PrimeSpectrum Γ(X, U))
    (Q : Ideal (X.presheaf.stalk (hU.fromSpec y))) (hQ : Q ≠ ⊤) :
    Q.comap (X.presheaf.germ U (hU.fromSpec y) (fromSpec_mem hU y)).hom ≤ y.asIdeal := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, fromSpec_mem hU y⟩
  have : y.asIdeal.IsPrime := y.isPrime
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y (fromSpec_mem hU y)
  intro r hr
  by_contra h
  exact hQ (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.mp hr)
    (IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec y))
      (⟨r, h⟩ : y.asIdeal.primeCompl)))

section

end

end RamanujanPetersson.JacDivisors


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

lemma ord_inv' {f : X.functionField} (hf : f ≠ 0) (z : X) :
    Scheme.ord f⁻¹ z = -Scheme.ord f z := by
  have h := Scheme.ord_mul (x := z) hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ord_one] at h
  omega

lemma germToFunctionField_ne_zero {U : X.Opens} [Nonempty U] {r : Γ(X, U)} (hr : r ≠ 0) :
    X.germToFunctionField U r ≠ 0 := by
  obtain ⟨⟨z, hz⟩⟩ := ‹Nonempty U›
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hz]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (germ_ne_zero hz hr)

end

end RamanujanPetersson.JacDivisors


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
variable {X Y : Scheme.{u}}

/-- The stalk map of a partial map at a point sent into an affine open `W` factors through `Spec Γ(Y, W)`. -/
lemma exists_specMap_fromSpecStalkOfMem (f : X.PartialMap Y) {W : Y.Opens} (hW : IsAffineOpen W) {z : X}
    (hz : z ∈ f.domain) (hzW : f.hom ⟨z, hz⟩ ∈ W) :
    ∃ θ : Γ(Y, W) ⟶ X.presheaf.stalk z, f.fromSpecStalkOfMem hz = Spec.map θ ≫ hW.fromSpec := by
  refine exists_specMap_of_range hW _ ?_
  have hcl' : f.domain.fromSpecStalkOfMem z hz (closedPoint (X.presheaf.stalk z)) = ⟨z, hz⟩ := by
    apply Subtype.ext
    change (f.domain.fromSpecStalkOfMem z hz ≫ f.domain.ι) (closedPoint (X.presheaf.stalk z)) = z
    rw [Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]
  have hcl : f.fromSpecStalkOfMem hz (closedPoint (X.presheaf.stalk z)) = f.hom ⟨z, hz⟩ := by
    rw [← hcl']
    rfl
  rintro _ ⟨q, rfl⟩
  exact ((specializes_closedPoint q).map (f.fromSpecStalkOfMem hz).continuous).mem_open W.isOpen
    (hcl ▸ hzW)

end

section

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

lemma fpull_algebraMap (u : Y.presheaf.stalk (f (genericPoint C))) :
    fpull f (algebraMap _ Y.functionField u) = (f.stalkMap (genericPoint C)).hom u := by
  have h : ∃ u' : Y.presheaf.stalk (f (genericPoint C)),
      algebraMap _ Y.functionField u' = algebraMap _ Y.functionField u := ⟨u, rfl⟩
  rw [fpull, dif_pos h]
  congr 1
  exact IsFractionRing.injective _ Y.functionField h.choose_spec

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

lemma avoid_add {D E : AlgebraicCycle Y ℤ} (hD : Avoid f D) (hE : Avoid f E) : Avoid f (D + E) := by
  obtain ⟨V, hV, h1, h2⟩ := hD
  obtain ⟨V', hV', h1', h2'⟩ := hE
  refine ⟨V ∩ V', hV.inter hV', ⟨h1, h1'⟩, fun w hw => ?_⟩
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, h2 w hw.1, h2' w hw.2, add_zero]

end

section

end

end RamanujanPetersson.ThetaSquare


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

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

theorem comp_transl {X : Over (Spec (.of k))} (f : X ⟶ A) (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    f ≫ transl A a = f * (toUnit X ≫ a) := by
  rw [transl, comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit]

theorem transl_one : transl A 1 = 𝟙 A := by
  rw [transl, comp_one, _root_.mul_one]

end Group

section Points

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- The point of `A` hit by the `k`-point `c`. -/
noncomputable def pt (c : 𝟙_ (Over (Spec (.of k))) ⟶ A) : A.left :=
  c.left (pt0 k)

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

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

theorem comp_ltransl {X : Over (Spec (.of k))} (f : X ⟶ A) (w : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    f ≫ ltransl A w = (toUnit X ≫ w) * f := by
  rw [ltransl, comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit]

theorem ltransl_one : ltransl A 1 = 𝟙 A := by
  rw [ltransl, comp_one, _root_.one_mul]

/-- The intersection of the translates `D i` by `a i` (all `g` divisors translated). -/
noncomputable def Zid {g : ℕ} (D : Fin g → A.left.IdealSheafData)
    (a : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A)) : A.left.IdealSheafData :=
  ⨆ i, (D i).comap (transl A (a i)).left

end Left

section Generic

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

/-- The coordinate projections of `A^n`. -/
noncomputable def proj : (n : ℕ) → Fin n → (Pw A n ⟶ A)
  | 0, i => i.elim0
  | n + 1, i => if h : (i : ℕ) < n then fst (Pw A n) A ≫ proj n ⟨i, h⟩ else snd (Pw A n) A

/-- The `k`-point of `A^n` with coordinates `a`. -/
noncomputable def ptOf : (n : ℕ) → (Fin n → (𝟙_ (Over (Spec (.of k))) ⟶ A)) →
    (𝟙_ (Over (Spec (.of k))) ⟶ Pw A n)
  | 0, _ => 𝟙 _
  | n + 1, a => lift (ptOf n (Fin.init a)) (a (Fin.last n))

end Pow

section Family

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- The section `x ↦ (x, c)` over a `k`-point `c` of `A^g`. -/
noncomputable def sec {g : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g) : A ⟶ A ⊗ Pw A g :=
  lift (𝟙 A) (toUnit A ≫ c)

end Family

/-- The length of a closed subscheme `J` of `A`: the rank of `J → Spec k` at the point. -/
noncomputable def len {k : Type u} [Field k] (A : Over (Spec (.of k))) (J : A.left.IdealSheafData) : ℕ :=
  Scheme.Hom.finrank (J.subschemeι ≫ A.hom) (pt0 k)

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

theorem isProper_Pw [IsProper A.hom] (n : ℕ) : IsProper (Pw A n).hom := by
  induction n with
  | zero => exact (inferInstance : IsProper (𝟙 (Spec (.of k))))
  | succ n ih =>
    have := ih
    exact (inferInstance : IsProper (pullback.fst (Pw A n).hom A.hom ≫ (Pw A n).hom))

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA_Cons =====
section

/-!
# S4-IntersectA, file Cons: generic flatness of a finite morphism

`GoodNbhd p`: an open `j : T ⟶ Y` (nonempty) over which `p : Z ⟶ Y` becomes finite flat of constant rank.
`exists_free_away`: a finite algebra `S` over a Noetherian domain `R` becomes free after inverting one
`r ≠ 0`. Hence `goodNbhd_SpecMap` (finite `Spec S → Spec R`), `goodNbhd_of_isFinite` (finite `q` over an
integral locally Noetherian base) and `goodNbhd_of_isProper` (proper `p` with one finite fibre, by
Zariski's main theorem `exists_isFinite_morphismRestrict_of_finite_preimage_singleton`).
-/

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace RamanujanPetersson.IntersectA

theorem GoodNbhd.of_isPullback {Z Y Z' Y' : Scheme.{u}} {p : Z ⟶ Y} {p' : Z' ⟶ Y'} {i' : Z' ⟶ Z}
    {j' : Y' ⟶ Y} [IsOpenImmersion j'] (h : IsPullback i' p' p j') (hp : GoodNbhd p') :
    GoodNbhd p := by
  obtain ⟨T, W, j, i, q, hj, hT, hsq, hfl, hfin, n, hn⟩ := hp
  haveI := hj
  exact ⟨T, W, j ≫ j', i ≫ i', q, inferInstance, hT, hsq.paste_horiz h, hfl, hfin, n, hn⟩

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

/-- A map into `A^n` with the given coordinates. -/
noncomputable def liftPw : (n : ℕ) → {X : Over (Spec (.of k))} → (Fin n → (X ⟶ A)) → (X ⟶ Pw A n)
  | 0, X, _ => toUnit X
  | n + 1, _, f => lift (liftPw n (Fin.init f)) (f (Fin.last n))

end Lift

section Reparam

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

theorem algV_spec (V : A.left.affineOpens) : Spec.map (algV A V) = V.2.fromSpec ≫ A.hom :=
  Spec.map_preimage _

end Aff

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Gen =====
section

/-!
# S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)

* `LocPrinAt I' m`: `I'` is principal near the maximal ideal `m`, phrased without localisation.
* `exists_gen_quot`: if `R/X` is finite over an infinite field `k` and `I'` is principal near every maximal ideal
  containing `X`, there are `u ∈ I'` and `s` with `s • I' ⊆ (u)` and `s` a unit modulo `X`.
* `weak_nzd`: if every associated prime of `R/J` containing `u` contains `s`, then `u x ∈ J → s^n x ∈ J`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.IntersectB

open Ideal

section Gen

variable {R : Type*} [CommRing R]

theorem mul_ne_self [IsDomain R] {I' m : Ideal R} (hm : m.IsMaximal) (h : LocPrinAt I' m)
    (hI : I' ≠ ⊥) : m * I' ≠ I' := by
  intro hEq
  obtain ⟨v, hv, t, ht, htv⟩ := h
  have key : ∀ x ∈ m * I', t * x ∈ m * span ({v} : Set R) := by
    intro x hx
    refine Submodule.mul_induction_on hx (fun a ha y hy => ?_) (fun x y hx hy => ?_)
    · rw [show t * (a * y) = a * (t * y) by ring]; exact mul_mem_mul ha (htv y hy)
    · rw [mul_add]; exact add_mem hx hy
  have h1 := key v (hEq.symm ▸ hv)
  rw [mul_comm m, mem_span_singleton_mul] at h1
  obtain ⟨z, hz, hzv⟩ := h1
  have ht0 : t - z ∉ m := fun h' => ht (by simpa using add_mem h' hz)
  have hv0 : v = 0 := by
    have : v * (t - z) = 0 := by rw [mul_sub, hzv]; ring
    exact (mul_eq_zero.1 this).resolve_right (fun h0 => ht0 (h0 ▸ m.zero_mem))
  apply hI
  rw [eq_bot_iff]
  intro y hy
  have := htv y hy
  rw [hv0, span_singleton_eq_bot.2 rfl, mem_bot] at this
  exact mem_bot.2 ((mul_eq_zero.1 this).resolve_left (fun h0 => ht (h0 ▸ m.zero_mem)))

end Gen

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Ass =====
section

/-!
# S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)

* `IsAssPt C V x hx`: the prime of `x` in the affine chart `V` is associated to `Γ(V) ⧸ C(V)`.
* `assSet C`: the points that are associated in some affine chart.
* `isAssPt_basicOpen`: being associated does not change when passing to a basic open.
* `assSet_finite`: on a quasi-compact locally Noetherian scheme `assSet C` is finite.
* `not_le_of_ass`: if no associated point lies in `supp I`, then `I(V)` lies in no associated prime of `Γ(V)/C(V)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.IntersectB

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

section AssAlg

end AssAlg

section Ass

variable {X : Scheme} (C : X.IdealSheafData)

/-- The associated points of `C` (in some affine chart). -/
def assSet : Set X := {x | ∃ (V : X.affineOpens) (hx : x ∈ (V : X.Opens)), IsAssPt C V x hx}

theorem isAssPt_congr {U U' : X.affineOpens} (h : U = U') (x : X) (hx : x ∈ (U : X.Opens))
    (hx' : x ∈ (U' : X.Opens)) : IsAssPt C U x hx ↔ IsAssPt C U' x hx' := by
  subst h; rfl

variable [IsLocallyNoetherian X]

theorem finite_isAssPt_chart (W : X.affineOpens) :
    {x | ∃ hx : x ∈ (W : X.Opens), IsAssPt C W x hx}.Finite := by
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian W
  have hA := associatedPrimes.finite Γ(X, W) (Γ(X, W) ⧸ C.ideal W)
  have hB : {P : PrimeSpectrum Γ(X, W) |
      P.asIdeal ∈ associatedPrimes Γ(X, W) (Γ(X, W) ⧸ C.ideal W)}.Finite :=
    hA.preimage (fun P _ Q _ h => PrimeSpectrum.ext h)
  refine (hB.image (fun P => W.2.fromSpec P)).subset ?_
  rintro x ⟨hx, hass⟩
  exact ⟨_, hass, W.2.fromSpec_primeIdealOf ⟨x, hx⟩⟩

end Ass

end RamanujanPetersson.IntersectB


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

/-- Local principality transported along a ring isomorphism. -/
theorem locPrinAt_comap {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (ψ : R' →+* R)
    (h1 : ∀ x, φ (ψ x) = x) (h2 : ∀ x, ψ (φ x) = x) {K : Ideal R'} {m : Ideal R}
    (h : LocPrinAt K (m.comap ψ)) : LocPrinAt (K.comap φ) m := by
  obtain ⟨v, hv, t, ht, htv⟩ := h
  refine ⟨ψ v, ?_, ψ t, ht, fun y hy => ?_⟩
  · show φ (ψ v) ∈ K
    rw [h1]; exact hv
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (htv (φ y) hy)
    refine Ideal.mem_span_singleton'.2 ⟨ψ a, ?_⟩
    rw [← map_mul, ha, map_mul, h2]

end Ring

section Sch

/-- `I` is principal near every maximal ideal of every affine chart. -/
def IsLocPrin {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ (V : X.affineOpens) (m : Ideal Γ(X, V)), m.IsMaximal → LocPrinAt (I.ideal V) m

end Sch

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

/-- `sqOpen D` as an object over `k`. -/
noncomputable abbrev sqOver (D : V.left.Opens) : Over (Spec (.of k)) :=
  Over.mk ((sqOpen D).ι ≫ (V ⊗ V).hom)

lemma fst_diag_apply (v : V.left) : (fst V V).left ((diag V).left v) = v := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
  rfl

lemma snd_diag_apply (v : V.left) : (snd V V).left ((diag V).left v) = v := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
  rfl

lemma diag_mem {D : V.left.Opens} {v : V.left} (hv : v ∈ D) : (diag V).left v ∈ sqOpen D :=
  ⟨show (fst V V).left ((diag V).left v) ∈ D by rw [fst_diag_apply]; exact hv,
   show (snd V V).left ((diag V).left v) ∈ D by rw [snd_diag_apply]; exact hv⟩

lemma sqOpen_le_fst (D : V.left.Opens) : sqOpen D ≤ (fst V V).left ⁻¹ᵁ D := inf_le_left

lemma sqOpen_le_snd (D : V.left.Opens) : sqOpen D ≤ (snd V V).left ⁻¹ᵁ D := inf_le_right

lemma diag_resLE_pr (D : V.left.Opens) (p : V ⊗ V ⟶ V) (hp : diag V ≫ p = 𝟙 V)
    (h₁ : D ≤ (diag V).left ⁻¹ᵁ sqOpen D) (h₂ : sqOpen D ≤ p.left ⁻¹ᵁ D) :
    (diag V).left.resLE (sqOpen D) D h₁ ≫ p.left.resLE D (sqOpen D) h₂ = 𝟙 _ := by
  rw [← cancel_mono D.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
    Scheme.Hom.resLE_comp_ι, Category.assoc, ← Over.comp_left, hp, Over.id_left,
    Category.comp_id, Category.id_comp]

/-- `f ∘ pr` on `sqOpen D`, as a map over `k`. -/
noncomputable def prRes (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom)
    (p : V ⊗ V ⟶ V) (hp : sqOpen f.domain ≤ p.left ⁻¹ᵁ f.domain) : sqOver f.domain ⟶ G :=
  Over.homMk (p.left.resLE f.domain (sqOpen f.domain) hp ≫ f.hom) (by
    change (p.left.resLE _ _ hp ≫ f.hom) ≫ G.hom = (sqOpen f.domain).ι ≫ (V ⊗ V).hom
    rw [Category.assoc, hf, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w p])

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

lemma slice_fst_apply (a : 𝟙_ (Over (Spec (.of k))) ⟶ V) (v : V.left) :
    (fst V V).left ((slice a).left v) = v := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
  rfl

lemma resLE_comp_resLE (D : V.left.Opens) (s : V ⟶ V ⊗ V) (p : V ⊗ V ⟶ V) (hp : s ≫ p = 𝟙 V)
    (h₁ : D ≤ s.left ⁻¹ᵁ sqOpen D) (h₂ : sqOpen D ≤ p.left ⁻¹ᵁ D) :
    s.left.resLE (sqOpen D) D h₁ ≫ p.left.resLE D (sqOpen D) h₂ = 𝟙 _ := by
  rw [← cancel_mono D.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
    Scheme.Hom.resLE_comp_ι, Category.assoc, ← Over.comp_left, hp, Over.id_left,
    Category.comp_id, Category.id_comp]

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

/-- Lifting generators: `μ(m) ≤ μ(m / x) + 1`. -/
theorem spanFinrank_maximalIdeal_le_quotient_add_one [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ span {x})] :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ span {x})).spanFinrank + 1 := by
  classical
  obtain ⟨t, hcard, ht⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (Ideal.fg_of_isNoetherianRing (maximalIdeal (R ⧸ span {x})))
  let g := Function.surjInv (Ideal.Quotient.mk_surjective (I := span {x}))
  have hg : ∀ s, Ideal.Quotient.mk (span {x}) (g s) = s := Function.surjInv_eq _
  let T : Finset R := insert x (t.image g)
  have hT : span (T : Set R) = maximalIdeal R := by
    apply le_antisymm
    · rw [span_le]
      intro y hy
      simp only [T, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe] at hy
      rcases hy with rfl | ⟨s, hs, rfl⟩
      · exact hx
      · rw [SetLike.mem_coe, mem_maximalIdeal_iff_quotient (x := x), hg, ← ht]
        exact subset_span hs
    · intro y hy
      have h1 : Ideal.Quotient.mk (span {x}) y ∈
          (span ((t.image g : Finset R) : Set R)).map (Ideal.Quotient.mk (span {x})) := by
        rw [Ideal.map_span, Finset.coe_image, ← Set.image_comp]
        have : (Ideal.Quotient.mk (span {x}) ∘ g) = id := funext hg
        rw [this, Set.image_id]
        change _ ∈ Submodule.span (R ⧸ span {x}) (t : Set (R ⧸ span {x}))
        rw [ht]
        exact (mem_maximalIdeal_iff_quotient (x := x) y).mp hy
      obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
      have hyz : y - z ∈ span {x} := Ideal.Quotient.eq.mp hzy.symm
      have hTx : span (T : Set R) = span {x} ⊔ span ((t.image g : Finset R) : Set R) := by
        simp only [T, Finset.coe_insert]
        exact Submodule.span_insert _ _
      rw [hTx]
      exact Submodule.mem_sup.mpr ⟨y - z, hyz, z, hz, by ring⟩
  calc (maximalIdeal R).spanFinrank = (span (T : Set R)).spanFinrank := by rw [hT]
    _ ≤ (T : Set R).ncard := Submodule.spanFinrank_span_le_ncard_of_finite T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ (t.image g).card + 1 := Finset.card_insert_le _ _
    _ ≤ t.card + 1 := by have := Finset.card_image_le (s := t) (f := g); omega
    _ = _ := by rw [hcard]

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_D =====
section

/-!
# S4-JacDivisors D (O3a and O4: Serre's hard direction)
* `hasPDLT_quotSMulTop` (O3a): `pd_{R/x} (M / x M) ≤ pd_R M` for `x` regular on `R` and `M`.
* `hasPDLT_residue_of_quotSMulTop`: for `x ∈ m \ m²`, the residue field of `R ⧸ (x)` is a retract
  of `m / x m`, so it inherits finite projective dimension.
* `isRegularLocalRing_of_hasPDLT` (O4): a Noetherian local ring whose residue field has finite
  projective dimension is regular.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal
open scoped Pointwise

universe u

variable {R : Type u} [CommRing R]

/-- O3a: `pd_{R/x} (M / x M) ≤ pd_R M` for `x` regular on `R` and on `M`. -/
theorem hasPDLT_quotSMulTop [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hxR : IsSMulRegular R x) : ∀ (n : ℕ) (M : ModuleCat.{u} R), Module.Finite R M →
      IsSMulRegular M x → HasProjectiveDimensionLT M (n + 1) →
        HasProjectiveDimensionLT (ModuleCat.of (R ⧸ span {x}) (QuotSMulTop x M)) (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ hM
    have : Projective M := projective_iff_hasProjectiveDimensionLT_one.mpr hM
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    have : Projective (ModuleCat.of (R ⧸ span {x}) (QuotSMulTop x M)) :=
      ModuleCat.projective_of_free (Module.Free.chooseBasis (R ⧸ span {x}) (QuotSMulTop x M))
    infer_instance
  | succ n ih =>
    intro M _ hxM hM
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    have hS := LinearMap.shortExact_shortComplexKer hf
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      ModuleCat.projective_of_free (Pi.basisFun R (Fin k))
    have hK := (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    have hxK : IsSMulRegular (LinearMap.ker f) x :=
      isSMulRegular_submodule (isSMulRegular_pi hxR k) _
    have hK' := ih (ModuleCat.of R (LinearMap.ker f)) inferInstance hxK hK
    have hsurj : Function.Surjective (algebraMap R (R ⧸ span {x})) := Ideal.Quotient.mk_surjective
    have hex : Function.Exact (QuotSMulTop.map x (LinearMap.ker f).subtype) (QuotSMulTop.map x f) :=
      QuotSMulTop.map_exact x (LinearMap.exact_subtype_ker_map f) hf
    have hinj : Function.Injective (QuotSMulTop.map x (LinearMap.ker f).subtype) := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [Submodule.mkQ_apply, QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨p, -, hp⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hq
      have hfp : f p = 0 := hxM (by
        change x • f p = x • 0
        rw [smul_zero, ← map_smul, hp]
        exact a.2)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨⟨p, hfp⟩, trivial, Subtype.ext hp⟩
    let g₁ := (QuotSMulTop.map x (LinearMap.ker f).subtype).extendScalarsOfSurjective hsurj
    let g₂ := (QuotSMulTop.map x f).extendScalarsOfSurjective hsurj
    have hS' : (ShortComplex.moduleCatMk g₁ g₂
        (LinearMap.ext fun q => hex.apply_apply_eq_zero q)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ hex hinj (QuotSMulTop.map_surjective x hf)
    have : Projective (ModuleCat.of (R ⧸ span {x}) (QuotSMulTop x (Fin k → R))) :=
      ModuleCat.projective_of_free
        (Module.Free.chooseBasis (R ⧸ span {x}) (QuotSMulTop x (Fin k → R)))
    exact hS'.hasProjectiveDimensionLT_X₃ (n + 1) hK'
      (hasProjectiveDimensionLT_of_ge (ModuleCat.of (R ⧸ span {x}) (QuotSMulTop x (Fin k → R)))
        1 (n + 2) (by omega))

/-- For `x ∈ m \ m²`, the residue field of `R ⧸ (x)` is a retract of `m / x m`; hence it
inherits a bound on projective dimension. -/
theorem hasPDLT_residue_of_quotSMulTop [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) [IsLocalRing (R ⧸ span {x})] (n : ℕ)
    (h : HasProjectiveDimensionLT
      (ModuleCat.of (R ⧸ span {x}) (QuotSMulTop x (maximalIdeal R))) n) :
    HasProjectiveDimensionLT (ModuleCat.of (R ⧸ span {x})
      ((R ⧸ span {x}) ⧸ maximalIdeal (R ⧸ span {x}))) n := by
  have hsurj : Function.Surjective (algebraMap R (R ⧸ span {x})) := Ideal.Quotient.mk_surjective
  let v : QuotSMulTop x (maximalIdeal R) := Submodule.Quotient.mk ⟨x, hx⟩
  have hi : maximalIdeal (R ⧸ span {x}) ≤
      LinearMap.ker (LinearMap.toSpanSingleton (R ⧸ span {x}) _ v) := by
    intro s hs
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hr : r ∈ maximalIdeal R := (mem_maximalIdeal_iff_quotient (x := x) r).mpr hs
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      Module.IsTorsionBy.mk_smul (Module.isTorsionBy_quotient_element_smul _ x) r v,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨⟨r, hr⟩, trivial, Subtype.ext (by change x * r = r * x; ring)⟩
  let i := (maximalIdeal (R ⧸ span {x})).liftQ _ hi
  have : (maximalIdeal R).IsMaximal := maximalIdeal.isMaximal R
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have hv : (maximalIdeal R).toCotangent ⟨x, hx⟩ ≠ 0 := by
    rw [Ne, Ideal.toCotangent_eq_zero]; exact hx2
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (R ⧸ maximalIdeal R) (maximalIdeal R).Cotangent,
      φ ((maximalIdeal R).toCotangent ⟨x, hx⟩) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff _ _).mp hc)
  let φ' := (φ ((maximalIdeal R).toCotangent ⟨x, hx⟩))⁻¹ • φ
  have hφ' : φ' ((maximalIdeal R).toCotangent ⟨x, hx⟩) = 1 := by
    simp [φ', hφ]
  let ψ := (φ'.restrictScalars R) ∘ₗ (maximalIdeal R).toCotangent
  have hψ : x • (⊤ : Submodule R (maximalIdeal R)) ≤ LinearMap.ker ψ := by
    intro a ha
    obtain ⟨b, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
    rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul]
  let ψ' := (x • (⊤ : Submodule R (maximalIdeal R))).liftQ ψ hψ
  have hθ : maximalIdeal R ≤
      LinearMap.ker (Algebra.linearMap R ((R ⧸ span {x}) ⧸ maximalIdeal (R ⧸ span {x}))) := by
    intro r hr
    rw [LinearMap.mem_ker, Algebra.linearMap_apply]
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk (span {x}) r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal_iff_quotient (x := x) r).mp hr)
  let θ := (maximalIdeal R).liftQ _ hθ
  let r := (θ ∘ₗ ψ').extendScalarsOfSurjective hsurj
  have hri : r ∘ₗ i = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext_ring
    have h1 : i (Submodule.Quotient.mk 1) = v := by
      simp only [i, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
    have h2 : r v = θ (φ' ((maximalIdeal R).toCotangent ⟨x, hx⟩)) := rfl
    have h3 : θ 1 = 1 := by
      change Algebra.linearMap R ((R ⧸ span {x}) ⧸ maximalIdeal (R ⧸ span {x})) 1 = 1
      rw [Algebra.linearMap_apply, map_one]
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply]
    rw [h1, h2, hφ', h3]
    rfl
  let rt : Retract (ModuleCat.of (R ⧸ span {x}) ((R ⧸ span {x}) ⧸ maximalIdeal (R ⧸ span {x})))
      (ModuleCat.of (R ⧸ span {x}) (QuotSMulTop x (maximalIdeal R))) :=
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, ModuleCat.hom_ext hri⟩
  exact rt.hasProjectiveDimensionLT n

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

lemma coe_support_primeI (z : X) : ((primeI z).support : Set X) = closure {z} := by
  simp [primeI]

lemma ideal_primeI (z : X) (V : X.affineOpens) :
    (primeI z).ideal V = PrimeSpectrum.vanishingIdeal (V.2.fromSpec ⁻¹' closure {z}) := by
  rw [primeI, Scheme.IdealSheafData.vanishingIdeal_ideal]
  rfl

/-- A codimension-one point is not dense. -/
lemma support_primeI_ne_top {z : X} (hz : coheight z = 1) : (primeI z).support ≠ ⊤ := by
  intro h
  have h1 : ¬ IsMax z := fun hmax => by
    rw [Order.coheight_eq_zero.mpr hmax] at hz; exact zero_ne_one hz
  obtain ⟨η, hη⟩ := not_isMax_iff.mp h1
  have hmem : η ∈ ((primeI z).support : Set X) := by rw [h]; exact Set.mem_univ _
  rw [coe_support_primeI] at hmem
  exact hη.not_ge (show η ≤ z from specializes_iff_mem_closure.mpr hmem)

/-- The UFD hypothesis at a closed point of a chart, transported to `R_m`. -/
lemma ufd_localization {V : X.Opens} (hV : IsAffineOpen V) (m : Ideal Γ(X, V)) [m.IsPrime]
    (hufd : UniqueFactorizationMonoid (X.presheaf.stalk (hV.fromSpec ⟨m, ‹_›⟩)))
    [IsDomain (X.presheaf.stalk (hV.fromSpec ⟨m, ‹_›⟩))] [IsDomain (Localization.AtPrime m)] :
    UniqueFactorizationMonoid (Localization.AtPrime m) := by
  let mm : PrimeSpectrum Γ(X, V) := ⟨m, ‹_›⟩
  let _ : Algebra Γ(X, V) (X.presheaf.stalk (hV.fromSpec mm)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hV.fromSpec mm, fromSpec_mem hV mm⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec mm)) m :=
    hV.isLocalization_stalk' mm (fromSpec_mem hV mm)
  exact (IsLocalization.algEquiv m.primeCompl (X.presheaf.stalk (hV.fromSpec mm))
    (Localization.AtPrime m)).toRingEquiv.toMulEquiv.uniqueFactorizationMonoid hufd

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Form2 =====
section

/-!
# S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)

* `multi_expand`: a slot-wise expansion rule expands all `n` slots at once.
* `effI D = ∏ᶠ z, P_z ^ (D z)⁺`; `inumZ_update_effI`: expansion of an effective Weil divisor in
  any slot.
* `iform D = Σ_z (∏ D_i(z_i)) · (P_{z_1} ⋯ P_{z_n})`: additive in each slot (`iform_update_add`),
  symmetric (`iform_perm`), and equal to `inumZ (effI ∘ D)` on effective Weil divisors
  (`iform_eq_inumZ`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.JacDivisors

section Comb

variable {α β : Type*}

lemma finite_support_prod {n : ℕ} (w : Fin n → α → ℤ) (hw : ∀ i, (Function.support (w i)).Finite)
    (G : (Fin n → α) → ℤ) :
    (Function.support (fun z : Fin n → α => (∏ i, w i (z i)) * G z)).Finite :=
  (Set.Finite.pi hw).subset (support_prod_subset w G)

end Comb

section Eff

variable {X : Scheme.{u}}

/-- The effective ideal sheaf `∏ P_z ^ (D z)⁺` of a cycle. -/
noncomputable def effI (D : AlgebraicCycle X ℤ) : X.IdealSheafData :=
  ∏ᶠ z, primeI z ^ (D z).toNat

lemma effI_eq_prod (D : AlgebraicCycle X ℤ) (s : Finset X) (hs : Function.support D ⊆ s) :
    effI D = ∏ z ∈ s, primeI z ^ (D z).toNat := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun z hz => hs fun h => hz ?_
  simp [h]

end Eff

section Iform

end Iform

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

/-- The projection of the affine line. -/
noncomputable abbrev prL (X : Scheme.{u}) : Ln X ⟶ X := 𝔸(PUnit.{u+1}; X) ↘ X

/-- Pulling back an element of an ideal sheaf lands in the pulled back ideal sheaf. -/
lemma appLE_mem_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) (U : Y.affineOpens)
    (W : X.affineOpens) (e : W.1 ≤ f ⁻¹ᵁ U.1) {r : Γ(Y, U)} (hr : r ∈ I.ideal U) :
    f.appLE U W e r ∈ (I.comap f).ideal W := by
  have hr' : I.subschemeι.app U r = 0 := by
    rw [← RingHom.mem_ker, ← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
    exact hr
  rw [Scheme.IdealSheafData.comap, Scheme.Hom.ker_apply, RingHom.mem_ker,
    Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    appLE_congr_hom pullback.condition, Scheme.Hom.comp_appLE, CommRingCat.comp_apply, hr',
    map_zero]

section Line
variable {X S : Scheme.{u}} (π : X ⟶ S)

/-- The `l`-point of the affine line over `S`. -/
noncomputable def ptL (l : Γ(S, ⊤)) : S ⟶ Ln S := AffineSpace.homOfVector (𝟙 S) fun _ => l

/-- The `l`-section of the affine line over `X`. -/
noncomputable def secL (l : Γ(S, ⊤)) : X ⟶ Ln X :=
  AffineSpace.homOfVector (𝟙 X) fun _ => π.appTop l

@[reassoc (attr := simp)]
lemma ptL_prL (l : Γ(S, ⊤)) : ptL l ≫ prL S = 𝟙 S := AffineSpace.homOfVector_over _ _

end Line

section Graph
variable {X S : Scheme.{u}} (C : X.IdealSheafData) (O : X.Opens)

/-- Its inclusion into `X`. -/
noncomputable def ιCO : (COo C O).toScheme ⟶ X := (COo C O).ι ≫ C.subschemeι

lemma le_ιCO_preimage : (⊤ : (COo C O).toScheme.Opens) ≤ ιCO C O ⁻¹ᵁ O := by
  rintro ⟨x, hx⟩ -
  exact hx

end Graph

end RamanujanPetersson.IntersectB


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

/-- The ring of functions on the affine line over an affine scheme. -/
noncomputable def lineEquiv (S : Scheme.{u}) [IsAffine S] : Γ(S, ⊤)[X] ≃+* Γ(Ln S, ⊤) :=
  (MvPolynomial.uniqueAlgEquiv Γ(S, ⊤) PUnit.{u+1}).symm.toRingEquiv.trans
    (RingEquiv.ofBijective (MvPolynomial.eval₂Hom ((prL S).appTop).hom (AffineSpace.coord S)) (by
      have h : MvPolynomial.eval₂Hom ((prL S).appTop).hom (AffineSpace.coord S) =
          ((Scheme.ΓSpecIso (.of (MvPolynomial PUnit.{u+1} Γ(S, ⊤)))).inv ≫
            (AffineSpace.isoOfIsAffine PUnit.{u+1} S).hom.appTop).hom := by
        rw [AffineSpace.isoOfIsAffine_hom_appTop, Iso.inv_hom_id_assoc]
        rfl
      haveI : IsIso (AffineSpace.isoOfIsAffine PUnit.{u+1} S).hom.appTop :=
        inferInstanceAs (IsIso ((AffineSpace.isoOfIsAffine PUnit.{u+1} S).hom.app ⊤))
      rw [h]
      exact ConcreteCategory.bijective_of_isIso _))

section Graph

end Graph

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen4 =====
section

/-!
# S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`

* `exists_regOpen`: the regular locus of a rational function on an integral scheme, with the
  section it defines there (sheaf gluing).
* `hid_of_res`: an identity of sections on `O ⊓ W` gives the identity on `C ∩ O` used by
  `isPullback_fibre`.
* `appLE_eq_of_local`: a section pulled back along a morphism is computed stalkwise.
* `pencil_chart`: near every point, local equations `u`, `v` of the zeros and poles of `f` with
  `(u - v) (f / (f - 1) - n) = h` for the generator `h` of the fibre over `n ∈ {0, 1}`.
* `isPullback_pencil`: the fibres over `0` and `1` of the graph family of `f / (f - 1)` on `C`
  are the subschemes `effI (div f) ⊔ C` and `effI (-div f) ⊔ C`, provided `C` misses the common
  points of the zero and pole divisors.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

section Reg

end Reg

section Hid

end Hid

section Pencil

variable {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (C : X.IdealSheafData) (O : X.Opens)

/-- A subscheme `J ≥ C` supported in `O` maps into `C ∩ O`. -/
noncomputable def mCO (J : X.IdealSheafData) (hCJ : C ≤ J) (hJO : (J.support : Set X) ⊆ O) :
    J.subscheme ⟶ (COo C O).toScheme :=
  IsOpenImmersion.lift (COo C O).ι (Scheme.IdealSheafData.inclusion hCJ) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show C.subschemeι (Scheme.IdealSheafData.inclusion hCJ y) ∈ O
    rw [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.inclusion_subschemeι]
    exact top_le_preimage J hJO (show y ∈ (⊤ : J.subscheme.Opens) from trivial))

end Pencil

end RamanujanPetersson.IntersectB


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

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) (φ : A ⟶ A)

/-- The endomorphism `φ × ⋯ × φ` of `A^n`. -/
noncomputable def Pmap : (n : ℕ) → (Pw A n ⟶ Pw A n)
  | 0 => 𝟙 _
  | n + 1 => lift (fst (Pw A n) A ≫ Pmap n) (snd (Pw A n) A ≫ φ)

end Pmap

section Variety

end Variety

end RamanujanPetersson.IntersectC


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

/-- `d x ∈ 𝔪 • Ω` for `x ∈ 𝔪_S R ⊔ 𝔪_R ^ 2`. -/
theorem D_mem_smul_of_mem {x : R}
    (hx : x ∈ Ideal.map (algebraMap S R) (maximalIdeal S) ⊔ maximalIdeal R ^ 2) :
    KaehlerDifferential.D S R x ∈ (maximalIdeal R) • (⊤ : Submodule R Ω[R⁄S]) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine Submodule.add_mem _ ?_ ?_
  · have key : y ∈ maximalIdeal R ∧
        KaehlerDifferential.D S R y ∈ (maximalIdeal R) • (⊤ : Submodule R Ω[R⁄S]) := by
      refine Submodule.span_induction (p := fun y _ ↦ y ∈ maximalIdeal R ∧
        KaehlerDifferential.D S R y ∈ (maximalIdeal R) • (⊤ : Submodule R Ω[R⁄S]))
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨algebraMap_mem_maximalIdeal hs, ?_⟩
        rw [(KaehlerDifferential.D S R).map_algebraMap]
        exact Submodule.zero_mem _
      · simp
      · intro a b _ _ ha hb
        rw [map_add]
        exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
      · intro a b _ hb
        refine ⟨Ideal.mul_mem_left _ a hb.1, ?_⟩
        rw [smul_eq_mul, Derivation.leibniz]
        exact Submodule.add_mem _ (Submodule.smul_mem _ a hb.2)
          (Submodule.smul_mem_smul hb.1 Submodule.mem_top)
    exact key.2
  · rw [pow_two] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro u hu v hv
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem_smul hu Submodule.mem_top)
        (Submodule.smul_mem_smul hv Submodule.mem_top)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

end Unram

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_Der =====
section

/-!
# S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)

`R` a local `k`-algebra with a `k`-point `ev : R →ₐ[k] k` (kernel `𝔪_R`), `S → R` local. If
`𝔪_R ⊄ 𝔪_S R + 𝔪_R²` (the cotangent map is not surjective) there is a `k`-algebra map
`h : R → k[ε]` lifting `ev`, killing `𝔪_S` in the `ε`-part and nonzero in the `ε`-part
(a nonzero tangent vector killed by the differential).
-/

set_option autoImplicit false

namespace RamanujanPetersson.IsogDegB

open IsLocalRing

section Der

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

theorem dmap_apply (ev : R →ₐ[k] k) (l : R →ₗ[k] k) (r : R) :
    dmap ev l r = l (r - algebraMap k R (ev r)) := rfl

/-- The `k`-linear map `r ↦ ev r + ε · dmap r` into the dual numbers. -/
def toDualLin (ev : R →ₐ[k] k) (l : R →ₗ[k] k) : R →ₗ[k] DualNumber k :=
  Algebra.linearMap k (DualNumber k) ∘ₗ ev.toLinearMap + TrivSqZeroExt.inrHom k k ∘ₗ dmap ev l

end Der

section Lambda

end Lambda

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

instance : IsLocalRing (K2 k) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
  rcases eq_or_ne x.fst 0 with h | h
  · right; rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]; simp [h]
  · left; rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]; exact h.isUnit

end Maps

section GroupLaw

end GroupLaw

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IntersectC_Pit =====
section

/-!
# S4-IntersectC, file Pit: Krull's height theorem on a scheme (L36, O8)

* `exists_gen_of_span`: if `J` is generated on an affine chart by `i` sections and `y` lies in
  its support with `i < coheight y`, some other point of the support generalizes `y`.
* `exists_span_of_iSup`: a finite sup of locally principal ideal sheaves is generated, near any
  point, by one section per term.
* `locPrin_comap_iso`: pulling back along an isomorphism keeps an ideal sheaf locally principal.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IntersectB

/-- A finite sup of locally principal ideal sheaves is locally generated by one section per term. -/
theorem exists_span_of_iSup {X : Scheme.{u}} {n : ℕ} (I : Fin n → X.IdealSheafData)
    (hI : ∀ j (x : X), ∃ W : X.affineOpens, x ∈ (W : X.Opens) ∧
      ∃ u, (I j).ideal W = Ideal.span {u}) (x : X) :
    ∃ W : X.affineOpens, x ∈ (W : X.Opens) ∧
      ∃ v : Fin n → Γ(X, W), (⨆ j, I j).ideal W = Ideal.span (Set.range v) := by
  choose W hxW u hu using fun j => hI j x
  let O : X.Opens := ⟨⋂ j, ((W j : X.Opens) : Set X), isOpen_iInter_of_finite fun j => (W j).1.2⟩
  have hxO : x ∈ O := Set.mem_iInter.mpr hxW
  obtain ⟨W0, hW0, hxW0, hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxO
  have hle' : ∀ j, (⟨W0, hW0⟩ : X.affineOpens) ≤ W j := fun j z hz => Set.mem_iInter.mp (hle hz) j
  refine ⟨⟨W0, hW0⟩, hxW0, fun j => X.presheaf.map (homOfLE (hle' j)).op (u j), ?_⟩
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, ← Set.iUnion_singleton_eq_range,
    Ideal.span_iUnion]
  exact iSup_congr fun j => ideal_res_span (I j) (hle' j) (hu j)

/-- Pulling back along an isomorphism keeps an ideal sheaf locally principal. -/
theorem locPrin_comap_iso {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) [IsIso f]
    (hI : ∀ y : Y, ∃ W : Y.affineOpens, y ∈ (W : Y.Opens) ∧ ∃ u, I.ideal W = Ideal.span {u})
    (x : X) : ∃ W : X.affineOpens, x ∈ (W : X.Opens) ∧ ∃ u, (I.comap f).ideal W = Ideal.span {u} := by
  obtain ⟨W, hxW, u, hu⟩ := hI (f x)
  let W' : X.affineOpens := ⟨f ⁻¹ᵁ W, W.2.preimage f⟩
  let W'' : Y.affineOpens := ⟨f ''ᵁ (W' : X.Opens), W'.2.image_of_isOpenImmersion f⟩
  have hle : W'' ≤ W := f.image_preimage_le W
  let σ : Γ(Y, (W'' : Y.Opens)) ≃+* Γ(X, (W' : X.Opens)) :=
    (f.appIso (W' : X.Opens)).commRingCatIsoToRingEquiv
  refine ⟨W', hxW, σ (Y.presheaf.map (homOfLE hle).op u), ?_⟩
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ideal_res_span I hle hu]
  change Ideal.comap (σ.symm : Γ(X, (W' : X.Opens)) →+* Γ(Y, (W'' : Y.Opens))) _ = _
  rw [Ideal.comap_coe, Ideal.comap_symm, Ideal.map_span, Set.image_singleton]

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_ThetaSquare_CPullOpen =====
section

/-!
# S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)

* `ringOrd_ringEquiv`: `Ring.ord` is invariant under ring isomorphisms.
* `ord_algebraMap_stalkMap`, `ord_ffMap_openImm`: an open immersion `ι` keeps orders of vanishing
  (`ord_x (ι^* h) = ord_{ι x} h`).
* `fpull_comp_left`, `avoid_comp_left`, **`cpull_comp_openImm`**: `cpull (ι ≫ f) D x = cpull f D (ι x)`.
* `isDominant_openImm`; `cpull_mono` (`D ≤ E` near `f x`) and `cpull_le_ord` (`D ≤ div g` near `f x`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RamanujanPetersson.ThetaSquare

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.JacDivisors
  RamanujanPetersson.IsogDegA

universe u

section

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

lemma avoid_sub {D E : AlgebraicCycle Y ℤ} (hD : Avoid f D) (hE : Avoid f E) : Avoid f (E - D) := by
  obtain ⟨V, hV, h1, h2⟩ := hD
  obtain ⟨V', hV', h1', h2'⟩ := hE
  refine ⟨V ∩ V', hV.inter hV', ⟨h1, h1'⟩, fun w hw => ?_⟩
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, h2 w hw.1, h2' w hw.2, sub_zero]

end

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Plus =====
section

/-!
# Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings

For a `g`-tuple `a` of `k`-points of `B` and a slot `i0`, `plusMap a i0 : Sym^g B → R` sends a symmetric tensor to its
value at `(a_1, .., P, .., a_g)` with the generic point `P` of `B` in slot `i0`, where `ι : B →ₐ R` is any map
(the inclusion of the curve's coordinate ring in a larger chart ring). On `R`-points it is
`y ∘ plusMap = symPt (update a i0 (y ∘ ι))` (`comp_plusMap`), and on norms
`plusMap (Nm w) = ι w * ∏_{i ≠ i0} a_i(w)` (`plusMap_normS`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacSym

section PlusRing

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {R : Type*} [CommRing R] [Algebra k R]
  {R' : Type*} [CommRing R'] [Algebra k R'] {g : ℕ}

theorem ptMLR_apply (a : Fin g → (B →ₐ[k] R)) (b : Fin g → B) : ptMLR a b = ∏ i, a i (b i) := by
  simp [ptMLR, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

theorem plusTuple_apply (ι : B →ₐ[k] R) (a : Fin g → (B →ₐ[k] k)) (i0 l : Fin g) (w : B) :
    plusTuple ι a i0 l w = if l = i0 then ι w else algebraMap k R (a l w) := by
  by_cases h : l = i0
  · subst h; simp [plusTuple]
  · simp [plusTuple, h]

end PlusRing

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Cube =====
section

/-!
# S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples

* general `cpull` facts: `avoid_zero`, `cpull_zero`, `avoid_neg`, `cpull_neg`, `avoid_sub`, `cpull_sub`,
  `avoid_nsmul`, `cpull_nsmul`;
* `div_mem_numKer`: principal divisors of `J` lie in `numKer` of the intersection form;
* **`mem_numKer_of_cpull_div`**: if `n • Z = div h` on any `P` and `L : J ⟶ P` avoids `Z`, then `L^* Z ∈ numKer`
  (the interface for the J^3 cube: `P = J^3`, `L = (α, β, γ)`);
* `cubeC c p q r`: the seven-term cube combination (hom-group law `*`).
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

lemma avoid_zero : Avoid f (0 : AlgebraicCycle Y ℤ) :=
  ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩

lemma avoid_neg {D : AlgebraicCycle Y ℤ} (hA : Avoid f D) : Avoid f (-D) := by
  obtain ⟨V, hV, h1, h2⟩ := hA
  refine ⟨V, hV, h1, fun w hw => ?_⟩
  rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, h2 w hw, neg_zero]

end General

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Lines =====
section

/-!
# S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection

For objects `W`, `C` over `Spec K` (`K` a field):
* `isOpenMap_fst`: the projection `W ⊗ C ⟶ W` is open (Mathlib: every morphism to `Spec K` is universally open);
* `cline W C w : C ⟶ W ⊗ C`, `c ↦ (w, c)` for a `K`-point `w` of `W`; `isPullback_cline`: it is the fibre of the
  projection over `w`; **`mem_range_cline`**: every point of `W ⊗ C` over `w` lies on it.
For `PP n = X1^n` (unit JacComplete):
* `line n i p : X1 ⟶ X1^n`, the `i`-th coordinate line through the `K`-point `p`; `line_val`: it passes through `p`;
  `line_castSucc_fst`: projecting a line of `X1^(n+1)` in a direction `< n` gives a line of `X1^n`;
  `mem_range_line_last`: the fibre of `X1^(n+1) ⟶ X1^n` through `p` is the last line through `p`;
* `exists_kpt_of_closed`: every closed point of `X1^n` is the value of a `K`-point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

universe u

section CLine

variable {K : Type u} [Field K]

lemma cline_fst (W C : Over (Spec (.of K))) (w : 𝟙_ (Over (Spec (.of K))) ⟶ W) :
    cline W C w ≫ fst W C = toUnit C ≫ w := lift_fst _ _

lemma cline_snd (W C : Over (Spec (.of K))) (w : 𝟙_ (Over (Spec (.of K))) ⟶ W) :
    cline W C w ≫ snd W C = 𝟙 C := lift_snd _ _

end CLine

section Lines

open Classical

end Lines

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Asm1 =====
section

/-!
# S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `tauS`, `j0S`: the enumeration of the block `{k | β k ∈ S}`;
* `HS`, `YS`, `Vp`, `VS`: the correction divisors; **`cancel_VS`**: their signed cube sum is `0`;
* **`test_S`**: off `bad i0`, both sides avoid and `cpull det_S = cpull Θ_S + VS_S (p_{i0})`.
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

section Asm1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem tauS_inj (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) : Function.Injective (tauS n β S) :=
  fun _ _ h => (Finset.univ.filter (fun k => β k ∈ S)).equivFin.symm.injective (Subtype.ext h)

theorem tauS_mem (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3))
    (j : Fin (Finset.univ.filter (fun k => β k ∈ S)).card) : β (tauS n β S j) ∈ S :=
  (Finset.mem_filter.mp ((Finset.univ.filter (fun k => β k ∈ S)).equivFin.symm j).2).2

theorem tauS_j0S (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n) (hi : β i0 ∈ S) :
    tauS n β S (j0S n β S i0 hi) = i0 := by
  simp [tauS, j0S]

end Asm1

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

lemma regAt_iff (x : Y) (G : Y.functionField) :
    RegAt x G ↔ ∃ w : Y.presheaf.stalk x, algebraMap _ Y.functionField w = G :=
  RingHom.mem_range

end Reg

section Comp

end Comp

section Agree

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **A rational function vanishing at the `K`-points of a nonempty open is zero.** -/
theorem eq_zero_of_kpt {X : Over (Spec (.of K))} [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (G : X.left.functionField) {V : Set X.left} (hV : IsOpen V) (hne : V.Nonempty)
    (h : ∀ p : 𝟙_ (Over (Spec (.of K))) ⟶ X, p.left (genericPoint _) ∈ V →
      ∃ w : X.left.presheaf.stalk (p.left (genericPoint _)), algebraMap _ X.left.functionField w = G ∧
        (p.left.stalkMap (genericPoint _)).hom w = 0) : G = 0 := by
  haveI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hpt : ∀ x ∈ closedPoints X.left, ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ X, p.left (genericPoint _) = x :=
    fun x hx => ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp _ _ _),
      pointOfClosedPoint_apply _ _ _ _⟩
  obtain ⟨x0, hx0V, hx0c⟩ := nonempty_inter_closedPoints hne hV.isLocallyClosed
  obtain ⟨p0, rfl⟩ := hpt x0 hx0c
  obtain ⟨w0, hw0, -⟩ := h p0 hx0V
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf w0
  haveI : Nonempty U := ⟨⟨_, hxU⟩⟩
  by_contra hG
  have hs : s ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hw0
    exact hG hw0.symm
  have hb : ((X.left.basicOpen s : X.left.Opens) : Set X.left).Nonempty := by
    by_contra hb
    exact hs ((basicOpen_eq_bot_iff s).mp ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp hb))
  obtain ⟨y, ⟨hyb, hyV⟩, hyc⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter (X.left.basicOpen s).isOpen hV hb ⟨_, hx0V⟩)
    ((X.left.basicOpen s).isOpen.inter hV).isLocallyClosed
  obtain ⟨p1, rfl⟩ := hpt y hyc
  obtain ⟨w1, hw1, hz⟩ := h p1 hyV
  have hyU : p1.left (genericPoint _) ∈ U := X.left.basicOpen_le s hyb
  have hu : IsUnit (X.left.presheaf.germ U _ hyU s) := (X.left.mem_basicOpen s _ hyU).mp hyb
  have e : w1 = X.left.presheaf.germ U _ hyU s := by
    apply IsFractionRing.injective (X.left.presheaf.stalk _) X.left.functionField
    rw [hw1, ← hw0, Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]
  rw [e] at hz
  exact (hu.map (p1.left.stalkMap _).hom).ne_zero hz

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

end Dom

section GrA

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem surjective_fst_left (A B : Over (Spec (.of K))) [Nonempty B.left] : Surjective (fst A B).left := by
  have := surjective_hom_of_nonempty B
  show Surjective (Limits.pullback.fst A.hom B.hom)
  infer_instance

theorem surjective_snd_left (A B : Over (Spec (.of K))) [Nonempty A.left] : Surjective (snd A B).left := by
  have := surjective_hom_of_nonempty A
  show Surjective (Limits.pullback.snd A.hom B.hom)
  infer_instance

end GrA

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

theorem polar_comm (a b : R) : polar Q a b = polar Q b a := by
  simp only [polar, add_comm a b]
  abel

theorem polar_add_left
    (hcube : ∀ a b e : R, Q (a + b + e) - Q (a + b) - Q (a + e) - Q (b + e) + Q a + Q b + Q e = 0)
    (a e b : R) : polar Q (a + e) b = polar Q a b + polar Q e b := by
  unfold polar
  rw [← sub_eq_zero]
  convert hcube a e b using 1
  abel

end Quad

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_JacAlg_Res =====
section

/-!
# Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)

* R1 `det_aeval_eq_resultant`: for a square matrix `A` over a domain, `det F(A) = Res(χ_A, F)` (degree
  parameters `card n`, `natDegree F`); `linearMap_det_aeval_eq_resultant`: the same for an endomorphism of a
  free finite module (parameters `finrank`, `natDegree F`).
* R2 `eq_of_norm_resultant_eq`: over an ultrametric nontrivially normed field, monic `P, Q` with
  `‖Res(P, G)‖ = ‖Res(Q, G)‖` for all `G` are equal. For a monic irreducible `φ` with `P = φ^d P₁`, `φ ∤ P₁`,
  `‖Res(P, φ + c)‖ = ‖c‖^(d deg φ) · ‖Res(P₁, φ)‖` for small `c` (`exists_norm_resultant_add_C`) reads off `d`;
  equal multiplicities give equal normalized factors. Milne's Lemma 10.21 without a Galois closure.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial UniqueFactorizationMonoid

section Det

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_aeval_eq_resultant_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (A : Matrix n n K) (F : K[X]) :
    (aeval A F).det = resultant A.charpoly F (Fintype.card n) F.natDegree := by
  have hF : F.Splits := IsAlgClosed.splits F
  have hcard : Multiset.card F.roots = F.natDegree := hF.natDegree_eq_card_roots.symm
  rw [resultant_comm, resultant_eq_prod_eval F A.charpoly _ (Matrix.charpoly_natDegree_eq_dim A).le hF]
  let ψ : K[X] →* K := Matrix.detMonoidHom.comp (aeval A).toRingHom.toMonoidHom
  have hψ : ∀ G : K[X], ψ G = (aeval A G).det := fun G => rfl
  rw [← hψ]
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [map_mul, map_multiset_prod, Multiset.map_map, hψ, aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.det_smul, Matrix.det_one, mul_one]
  have h1 : ∀ a : K, (⇑ψ ∘ fun a => X - C a) a =
      (-1) ^ Fintype.card n * A.charpoly.eval a := by
    intro a
    show (aeval A (X - C a)).det = _
    rw [map_sub, aeval_X, aeval_C, det_sub_algebraMap]
  rw [Multiset.map_congr rfl (fun a _ => h1 a), Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, hcard, ← pow_mul]
  ring

end Det

section Field

end Field

section Ultra

end Ultra

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Charpoly =====
section

/-!
# Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)

* C1 `norm_resultant_eq_of_int`, `norm_resultant_eq_of_int_rat`: for monic `P, Q` over `ℤ_l`, equal norms
  `‖Res(P, F)‖ = ‖Res(Q, F)‖` for all integer `F` with `p ∤ F(0)` (`p ≠ l` prime) extend to all `G` over `ℤ_l`
  (approximation mod `l^K`) and then over `ℚ_l` (clearing denominators; the degrees agree via `F = l`).
* C2 `charpoly_eq_of_norm_det`: if `‖Res(P₀, F)‖_l = ‖det F(M)‖_l` for those `F`, then `charpoly M = P₀`.
  `DegreeData.deg_eq_resultant`: `deg F = Res(P₀, F)` when `P_π = P₀` (Milne 10.22).
  `DegreeData.charpoly_eq`: `‖deg F‖_l = ‖det F(M)‖_l` for `p ∤ F(0)` gives `charpoly(M) = P_π` (Milne 10.20),
  and `DegreeData.finrank_eq`: the rank is `2g`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

variable {l : ℕ} [hl : Fact l.Prime]

lemma exists_int_approx {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) (G : ℤ_[l][X]) (K : ℕ) :
    ∃ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 ∧ F.natDegree ≤ G.natDegree ∧
      (F.map (Int.castRingHom ℤ_[l])).map (PadicInt.toZModPow K) = G.map (PadicInt.toZModPow K) := by
  have hsurj : Function.Surjective (Int.castRingHom (ZMod (l ^ K))) := ZMod.intCast_surjective
  obtain ⟨F₀, hF₀, hdeg⟩ := exists_natDegree_eq_of_mem_lifts
    (mem_lifts_of_surjective hsurj (G.map (PadicInt.toZModPow K)))
  have hcomp : (PadicInt.toZModPow K).comp (Int.castRingHom ℤ_[l]) = Int.castRingHom (ZMod (l ^ K)) :=
    RingHom.ext_int _ _
  have hdeg' : F₀.natDegree ≤ G.natDegree := by rw [hdeg]; exact natDegree_map_le
  by_cases h0 : (p : ℤ) ∣ F₀.coeff 0
  · refine ⟨F₀ + C ((l : ℤ) ^ K), ?_, ?_, ?_⟩
    · rw [coeff_add, coeff_C_zero]
      intro h
      exact not_dvd_of_prime_ne hp hpl K ((dvd_add_right h0).mp h)
    · exact natDegree_add_C.le.trans hdeg'
    · have hz : (Int.castRingHom (ZMod (l ^ K))) ((l : ℤ) ^ K) = 0 := by
        rw [map_pow, map_natCast]; exact_mod_cast ZMod.natCast_self (l ^ K)
      rw [Polynomial.map_map, hcomp, Polynomial.map_add, hF₀, map_C, hz, C_0, add_zero]
  · refine ⟨F₀, h0, hdeg', ?_⟩
    rw [Polynomial.map_map, hcomp, hF₀]

namespace DegreeData

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_CoreB_Pert =====
section

/-!
# Core B, O7: `charpoly(M) = P₀` from the norm identity for `deg F ≠ 0` only

`DegreeData.charpoly_eq` asks for `‖deg F‖_l = ‖det F(M)‖_l` for every `F` with `p ∤ F(0)`. When `deg F = 0`
(so `Res(P₀, F) = 0`) we perturb: `F + C (l^K p k)` keeps `p ∤ F(0)`, has `deg ≠ 0` for some `k` (a monic polynomial
in `c` has finitely many roots), and moves both resultants by at most `l^-K`; hence `det F(M) = 0`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg

variable {l : ℕ} [hl : Fact l.Prime]

/-- Changing the constant term by a multiple of `l^K` moves a resultant by at most `l^-K`. -/
theorem norm_resultant_add_C_sub_le (S G : ℤ_[l][X]) {c : ℤ_[l]} {K : ℕ}
    (hc : PadicInt.toZModPow K c = 0) (m n : ℕ) :
    ‖resultant S (G + C c) m n - resultant S G m n‖ ≤ (l : ℝ) ^ (-(K : ℤ)) := by
  apply norm_sub_le_of_toZModPow_eq
  rw [← resultant_map_map, ← resultant_map_map, Polynomial.map_add, map_C, hc, C_0, add_zero]

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_EtLpsi_Def =====
section

/-!
# S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)

The universal sheaf lives over `F_q`: `Lu = F_V` (S4-EtSheaves' FV construction) for the Artin-Schreier cover
`K0.asCover Fq` (`y ↦ y^q - y`, deck group `F_q` acting by translations) and the character `c ↦ ψ(-c)`
(**`asRep`**; the sign makes the generic monodromy equal to `ArtinSchreier.lpsi`). For a scheme `X`, a ring map
`ι : F_q → Γ(X)` and `f ∈ Γ(X)`, **`cls ι f : X ⟶ Spec(F_q[y]^{F_q})`** classifies `y^q - y ↦ f`, and
**`Lpsi X ι f := (cls ι f)^* Lu`** (so `f` may have coefficients in any `F_q`-algebra, e.g. `K` algebraically
closed). `isLisse_Lpsi`; **`pullLpsiIso`**: `φ^* L_ψ(f) ≅ L_ψ(f ∘ φ)`; **`stalkIso`**: every stalk is `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

theorem clsHom_asPA {R : Type} [CommRing R] (ι : Fq →+* R) (f : R) : clsHom Fq ι f (asPA Fq) = f := by
  simp [clsHom, ← asBaseEquiv_X' Fq]

theorem clsHom_algebraMap {R : Type} [CommRing R] (ι : Fq →+* R) (f : R) (a : Fq) :
    clsHom Fq ι f (algebraMap Fq (asBase Fq) a) = ι a := by
  simp [clsHom]

theorem comp_clsHom {R S : Type} [CommRing R] [CommRing S] (ι : Fq →+* R) (f : R) (g : R →+* S) :
    g.comp (clsHom Fq ι f) = clsHom Fq (g.comp ι) (g f) := by
  refine clsHom_ext Fq (fun a => ?_) ?_
  · simp [clsHom_algebraMap]
  · simp [clsHom_asPA]

/-- **The classifying map** `X ⟶ A^1_{F_q}` of `f ∈ Γ(X)` (`y^q - y ↦ f`). -/
def cls (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) : X ⟶ SX (asBase Fq) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (clsHom Fq ι f))

/-- **The Artin-Schreier sheaf `L_ψ(f) = (cls f)^* L_ψ`** on `X`. -/
def Lpsi (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) : EtSh Λ X :=
  (pull (cls Fq X ι f) Λ).obj (Lu Fq Λ ψ)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_Lift =====
section

/-!
# S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover

For a field `Ω`, a point `t : Spec Ω ⟶ A^1_{F_q} = Spec (F_q[y]^{F_q})` (ring map **`ptHom t`**, with value `a` at
`y^q - y`) and a root `y ∈ Ω` of `y^q - y = a`, **`liftAt t y : Spec Ω ⟶ Spec F_q[y]`** (`y ↦ y`) lies over `t`
(**`liftAt_pr`**). The coordinate of any lift `l` is **`yOf l`** (a root, `yOf_root`). For an automorphism `τ` of
`Spec Ω` over `t` (ring map `σ`), the deck transformation of `liftAt t y` is `c` iff `σ y = y + c`
(**`actOfL_liftAt_iff`**); hence the deck transformations of lifts at `y₀`, `y₁`, `y₀ + y₁` add
(**`actOfL_liftAt_add`**).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] {Ω : Type} [Field Ω]

/-- **The ring map of `g ≫ cls ι f`** is `clsHom ι f` followed by `g`. -/
theorem ptHom_cls {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) (ι : Fq →+* Γ(Z, ⊤)) (f : Γ(Z, ⊤)) :
    ptHom Fq (g ≫ cls Fq Z ι f) = (topHom g).comp (clsHom Fq ι f) := by
  refine ptHom_eq Fq ?_
  rw [CommRingCat.ofHom_comp, Spec.map_comp, spec_topHom, cls, Category.assoc]

end RamanujanPetersson.EtLpsi

end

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

/-- Tsen, abstract form: a field algebraic over `k(t)`, `k` algebraically closed, `t` transcendental, is C1. -/
theorem isC1_of_transcendental (k M : Type*) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] (t : M)
    (ht : Transcendental k t) [Algebra.IsAlgebraic (adjoin k {t}) M] : IsC1 M := by
  let e := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra (RatFunc k) (adjoin k {t}) := e.toRingEquiv.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic (RatFunc k) (adjoin k {t}) := ⟨fun x => by
    have h2 : algebraMap (RatFunc k) (adjoin k {t}) (e.symm x) = x := e.apply_symm_apply x
    exact h2 ▸ isAlgebraic_algebraMap _⟩
  exact (tsen k (adjoin k {t})).of_algebraic

section Const

end Const

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_PerfectCx_Z1Ex =====
section

/-!
# S4-PD (5), E2.1: locally constant 1-cocycles are exact under `H² = 0`

For a subgroup `Γ` of a topological group `G` and representations `ρ`, `σ` of `G`, an equivariant linear map
`q : M → N` induces `z1Map : Z¹(Γ, M) → Z¹(Γ, N)` (locally constant cocycles, the `S4-CurveCoh` convention).

* `H2Van ρ Γ K`: locally constant 2-cocycles with values in the submodule `K` are coboundaries of locally constant
  `K`-valued cochains (cochains on `Γ`, the `h2_eq_zero` shape);
* `z1Map_surjective`: if `q` is surjective and `H2Van` holds for `ker q`, then `z1Map` is surjective
  (lift a cocycle along a set-theoretic section, its coboundary lies in `ker q`, correct by a `ker q`-valued cochain);
* `H2All k G Γ l n`: `H² = 0` for every finite `lⁿ`-torsion representation with open kernel (the output shape of
  `h2_pi1geo_eq_zero` / `h2_closed_eq_zero`); `h2Van_of_all` passes it to subrepresentations, and
  `z1Map_surjective_of_all` is the exactness statement used for `E_Γ = Z¹(Γ; A)` and `E_s = Z¹(I_s; A)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k G M) (σ : Representation k G N) (Γ : Subgroup G)

theorem lcRep_of_isOpen (hρ : IsOpen (ρ.ker : Set G)) : LcRep ρ Γ :=
  fun m => CdOne.repAct_lc ρ Γ hρ m

/-- The coboundary of a locally constant 1-cochain is locally constant. -/
theorem lc_cob (hact : LcRep ρ Γ) {c : Γ → M} (hc : IsLocallyConstant c) :
    IsLocallyConstant fun p : Γ × Γ => ρ p.1 (c p.2) - c (p.1 * p.2) + c p.1 :=
  ((lc_act_comp ρ Γ hact hc).sub (hc.comp_continuous continuous_mul)).add
    (hc.comp_continuous continuous_fst)

/-- **Exactness of `Z¹(Γ; -)`**: if `H²(Γ, ker q) = 0`, cocycles lift along a surjective equivariant `q`. -/
theorem z1Map_surjective (hact : LcRep ρ Γ) (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m))
    (hsurj : Function.Surjective q) (hH2 : H2Van ρ Γ (LinearMap.ker q)) :
    Function.Surjective (z1Map ρ σ Γ q hq) := by
  rintro ⟨c'', hc''⟩
  obtain ⟨hlc'', hco''⟩ := (mem_Z1 σ Γ c'').1 hc''
  have hqs : ∀ y, q (Function.surjInv hsurj y) = y := Function.surjInv_eq hsurj
  obtain ⟨c, hcdef⟩ : ∃ c : Γ → M, c = Function.surjInv hsurj ∘ c'' := ⟨_, rfl⟩
  have hc : IsLocallyConstant c := by
    rw [hcdef]
    exact hlc''.comp _
  have hqc : ∀ g, q (c g) = c'' g := fun g => by
    rw [hcdef, Function.comp_apply, hqs]
  obtain ⟨b, hb, hbK, hfb⟩ := hH2 (fun p => ρ p.1 (c p.2) - c (p.1 * p.2) + c p.1) (lc_cob ρ Γ hact hc)
    (fun p => by
      rw [LinearMap.mem_ker]
      simp only [map_add, map_sub, hq, hqc]
      rw [hco'']
      abel)
    (fun g h j => by
      dsimp only
      simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub, map_add, mul_assoc]
      abel)
  refine ⟨⟨c - b, (mem_Z1 ρ Γ _).2 ⟨hc.sub hb, fun g h => ?_⟩⟩, ?_⟩
  · have e := hfb g h
    dsimp only at e
    have e' : c (g * h) = ρ g (c h) + c g - (ρ g (b h) - b (g * h) + b g) := by
      rw [← e]
      abel
    simp only [Pi.sub_apply, map_sub]
    rw [e']
    abel
  · refine Subtype.ext (funext fun g => ?_)
    show q (c g - b g) = c'' g
    rw [map_sub, LinearMap.mem_ker.1 (hbK g), sub_zero, hqc]

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Free =====
section

/-!
# S4-PD (5), E2(a) algebra: a freeness criterion over `O/λⁿ`

`Λ` is a local ring whose maximal ideal is generated by `ϖ`, with `ϖⁿ = 0` (e.g. `ZMod (lⁿ)` with `ϖ = l`, or
`O/λⁿ` with a uniformiser `ϖ`; review END-2, decision R19).

* `exists_eq_mul_of_not_isUnit`, `isUnit_sub_mul`: non-units are multiples of `ϖ`, a unit minus a multiple of `ϖ`
  is a unit;
* `free_of_torsion`: a finite `Λ`-module `E` in which `ϖᵐ • z = 0` (`m < n`) forces `z ∈ ϖ • E` is free (a minimal
  generating family is a basis: a relation with a unit coefficient would shorten it, and the hypothesis pushes
  every relation one power of `ϖ` deeper).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

open IsLocalRing

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {ϖ : Λ} (hϖ : maximalIdeal Λ = Ideal.span {ϖ})
include hϖ

/-- **Freeness criterion.** A finite `Λ`-module in which `ϖᵐ`-torsion (`m < n`) is divisible by `ϖ` is free. -/
theorem free_of_torsion {n : ℕ} (hn : ϖ ^ n = 0) {E : Type} [AddCommGroup E] [Module Λ E] [Module.Finite Λ E]
    (H : ∀ m < n, ∀ z : E, ϖ ^ m • z = 0 → ∃ w, z = ϖ • w) : Module.Free Λ E := by
  classical
  have hex : ∃ r, ∃ e : Fin r → E, Submodule.span Λ (Set.range e) = ⊤ := Module.Finite.exists_fin
  obtain ⟨r, ⟨e, he⟩, hmin⟩ : ∃ r, (∃ e : Fin r → E, Submodule.span Λ (Set.range e) = ⊤) ∧
      ∀ r' < r, ¬ ∃ e : Fin r' → E, Submodule.span Λ (Set.range e) = ⊤ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r' h => Nat.find_min hex h⟩
  -- a relation never has a unit coefficient (minimality)
  have hunit : ∀ c : Fin r → Λ, ∑ i, c i • e i = 0 → ∀ i, ¬ IsUnit (c i) := by
    intro c hc i hi
    obtain ⟨f, hf⟩ : ∃ f : Fin (Fintype.card {j : Fin r // j ≠ i}) → E,
        f = fun k => e ((Fintype.equivFin {j : Fin r // j ≠ i}).symm k) := ⟨_, rfl⟩
    have hmem : ∀ j, j ≠ i → e j ∈ Submodule.span Λ (Set.range f) := by
      intro j hj
      apply Submodule.subset_span
      exact ⟨Fintype.equivFin {j : Fin r // j ≠ i} ⟨j, hj⟩, by rw [hf]; simp⟩
    have hsum := Finset.add_sum_erase Finset.univ (fun j => c j • e j) (Finset.mem_univ i)
    rw [hc] at hsum
    have hrest : ∑ j ∈ Finset.univ.erase i, c j • e j ∈ Submodule.span Λ (Set.range f) :=
      Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (hmem j (Finset.ne_of_mem_erase hj))
    have hci : c i • e i ∈ Submodule.span Λ (Set.range f) := by
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact Submodule.neg_mem _ hrest
    have hei : e i ∈ Submodule.span Λ (Set.range f) := by
      obtain ⟨u, hu⟩ := hi
      have h1 : e i = (↑u⁻¹ : Λ) • (c i • e i) := by rw [smul_smul, ← hu, Units.inv_mul, one_smul]
      rw [h1]
      exact Submodule.smul_mem _ _ hci
    have hlt : Fintype.card {j : Fin r // j ≠ i} < r := by
      simpa using Fintype.card_subtype_lt (p := fun j : Fin r => j ≠ i) (x := i) (by simp)
    apply hmin _ hlt
    refine ⟨f, eq_top_iff.2 ?_⟩
    rw [← he, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      exact hei
    · exact hmem j hj
  have hli : LinearIndependent Λ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have key : ∀ m ≤ n, ∃ d : Fin r → Λ, ∀ i, c i = ϖ ^ m * d i := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨c, fun i => by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨d, hd⟩ := ih (by omega)
        have hz : ϖ ^ m • ∑ i, d i • e i = 0 := by
          rw [Finset.smul_sum, ← hc]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, hd i]
        obtain ⟨w, hw⟩ := H m (by omega) _ hz
        have hw' : w ∈ Submodule.span Λ (Set.range e) := by
          rw [he]
          exact Submodule.mem_top
        obtain ⟨ν, hν⟩ := (Submodule.mem_span_range_iff_exists_fun Λ).1 hw'
        have hrel : ∑ i, (d i - ϖ * ν i) • e i = 0 := by
          have h1 : ∑ i, (d i - ϖ * ν i) • e i = ∑ i, d i • e i - ϖ • ∑ i, ν i • e i := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sub_smul, mul_smul]
          rw [h1, hν, ← hw, sub_self]
        refine ⟨fun i => Classical.choose (exists_eq_mul_of_not_isUnit hϖ (hunit _ hrel i)) + ν i,
          fun i => ?_⟩
        have hy := Classical.choose_spec (exists_eq_mul_of_not_isUnit hϖ (hunit _ hrel i))
        rw [hd i]
        linear_combination ϖ ^ m * hy
    intro i
    obtain ⟨d, hd⟩ := key n le_rfl
    rw [hd i, hn, zero_mul]
  exact Module.Free.of_basis (Module.Basis.mk hli he.ge)

end PerfectCx
end RamanujanPetersson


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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Coefficientwise: `ϖᵐ`-torsion of `Λ[Gf]` (`m < n`) is divisible by `ϖ`. -/
theorem exists_smul_of_pow_smul [IsLocalRing Λ] [Finite Gf] {ϖ : Λ} (hϖ : maximalIdeal Λ = Ideal.span {ϖ})
    {m : ℕ} (hm : ϖ ^ m ≠ 0) (a : MonoidAlgebra Λ Gf) (ha : ϖ ^ m • a = 0) :
    ∃ b : MonoidAlgebra Λ Gf, a = ϖ • b := by
  have hx : ∀ x : Gf, ∃ y, a.coeff x = ϖ * y := fun x => by
    refine exists_eq_mul_of_not_isUnit hϖ fun hu => hm ?_
    have h1 : (ϖ ^ m • a).coeff x = 0 := by rw [ha]; rfl
    rw [coeff_smul_apply, smul_eq_mul] at h1
    simpa using (hu.mul_left_eq_zero).1 h1
  choose y hy using hx
  refine ⟨ofCoeff (Finsupp.equivFunOnFinite.symm y), ?_⟩
  ext x
  rw [coeff_smul_apply, hy x, smul_eq_mul]
  rfl

end Cocycles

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k G M) (σ : Representation k G N) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- The coboundary `m ↦ (g ↦ ρ g m - m)` as a locally constant cocycle on `Γ'`. -/
def cob (hρ : IsOpen (ρ.ker : Set G)) (Γ' : Subgroup G) : M →ₗ[k] Z1 ρ Γ' where
  toFun m := ⟨fun g => ρ g m - m, (mem_Z1 ρ Γ' _).2 ⟨(lcRep_of_isOpen ρ Γ' hρ m).sub (IsLocallyConstant.const m),
    fun g h => by
      simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub]
      abel⟩⟩
  map_add' m m' := Subtype.ext (funext fun g => by
    show ρ g (m + m') - (m + m') = (ρ g m - m) + (ρ g m' - m')
    rw [map_add]
    abel)
  map_smul' r m := Subtype.ext (funext fun g => by
    show ρ g (r • m) - r • m = r • (ρ g m - m)
    rw [map_smul, smul_sub])

variable (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m))

/-- The degree-1 term of `K` is functorial in the coefficients. -/
def K1map : Z1 ρ Γ × (S → M) →ₗ[k] Z1 σ Γ × (S → N) :=
  (z1Map ρ σ Γ q hq).prodMap (LinearMap.piMap fun _ => q)

/-- The degree-2 term of `K` is functorial in the coefficients. -/
def K2map : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 σ (Γ ⊓ I s)) :=
  LinearMap.piMap fun s => z1Map ρ σ (Γ ⊓ I s) q hq

end Generic

section Model

end Model

end

end PerfectCx
end RamanujanPetersson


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

theorem conjSub_val (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ') (g : Δ) :
    (conjSub x hx g : G) = x⁻¹ * g * x := rfl

theorem conjSub_mul (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ') (g g' : Δ) :
    conjSub x hx (g * g') = conjSub x hx g * conjSub x hx g' := by
  apply Subtype.ext
  show x⁻¹ * ((g : G) * g') * x = (x⁻¹ * g * x) * (x⁻¹ * g' * x)
  group

theorem continuous_conjSub (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ') :
    Continuous (conjSub x hx) := by
  have : Continuous fun g : Δ => x⁻¹ * (g : G) * x :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact this.subtype_mk _

theorem rho_conjSub (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ') (g : Δ) (m : M) :
    ρ x (ρ (conjSub x hx g : G) m) = ρ (g : G) (ρ x m) := by
  have e : x * (x⁻¹ * (g : G) * x) = (g : G) * x := by group
  calc ρ x (ρ (conjSub x hx g : G) m) = ρ (x * (x⁻¹ * (g : G) * x)) m := by rw [map_mul]; rfl
    _ = ρ (g : G) (ρ x m) := by rw [e, map_mul]; rfl

end Conj

section Frob

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N] (ρ : Representation k G M) (Γ : Subgroup G) [hΓ : Γ.Normal] {S : Type} (I : S → Subgroup G) (ψ : G) (t : S → S) (h : S → Γ)

theorem bdry_mem (hI : BdryCompat Γ I ψ t h) (s : S) :
    ∀ g ∈ Γ ⊓ I s, (ψ * (h s : G))⁻¹ * g * (ψ * (h s : G)) ∈ Γ ⊓ I (t s) := by
  intro g hg
  have hgΓ := (Subgroup.mem_inf.1 hg).1
  have e : (ψ * (h s : G))⁻¹ * g * (ψ * (h s : G)) = (h s : G)⁻¹ * (ψ⁻¹ * g * ψ) * (h s : G) := by group
  rw [e]
  exact Subgroup.mem_inf.2 ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (h s).2) (conj_mem_normal Γ ψ g hgΓ)) (h s).2,
    hI s ⟨g, hgΓ⟩ (Subgroup.mem_inf.1 hg).2⟩

end Frob

section Model

end Model

section TriMap

end TriMap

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

theorem mul_nS (a : MonoidAlgebra Λ Gf) : a * nS S = ∑ s : S, a * single ((s : Gf)⁻¹) (1 : Λ) :=
  Finset.mul_sum _ _ _

theorem nS_mul_single (s : S) : nS S * single ((s : Gf)⁻¹) (1 : Λ) = nS S := by
  unfold nS
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t => ?_
  simp only [single_mul_single, one_mul, Equiv.coe_mulLeft, Subgroup.coe_mul, mul_inv_rev]

/-- `(a, b) ↦ a·N_S + ϖ b`. -/
def psi (ϖ : Λ) : MonoidAlgebra Λ Gf × MonoidAlgebra Λ Gf →ₗ[Λ] MonoidAlgebra Λ Gf :=
  LinearMap.coprod (LinearMap.mulRight Λ (nS S)) (LinearMap.lsmul Λ _ ϖ)

end Norm

section Cocycles

end Cocycles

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] (D : Subgroup Gf)

theorem rcRep_mul_inv_mem (x : Gf) : rcRep D x * x⁻¹ ∈ D := by
  have h := @Quotient.exact _ (QuotientGroup.rightRel D) _ _
    (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel D) x))
  have h' : x * (rcRep D x)⁻¹ ∈ D := QuotientGroup.rightRel_apply.mp h
  simpa [mul_inv_rev] using D.inv_mem h'

theorem rcRep_mul (d x : Gf) (hd : d ∈ D) : rcRep D (d * x) = rcRep D x := by
  unfold rcRep
  congr 1
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa [mul_inv_rev] using D.inv_mem hd))

variable [Fintype D]

theorem coeff_nrmS_mul (a : MonoidAlgebra Λ Gf) (y : Gf) :
    (nrmS Λ D * a).coeff y = ∑ d : D, a.coeff ((d : Gf)⁻¹ * y) := by
  simp only [nrmS, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply, coeff_single_mul_apply, one_mul]

theorem nrmS_mul_single (p : Gf) (hp : p ∈ D) : nrmS Λ D * single p (1 : Λ) = nrmS Λ D := by
  simp only [nrmS, Finset.sum_mul, single_mul_single, one_mul]
  exact Fintype.sum_equiv (Equiv.mulRight ⟨p, hp⟩) _ _ (fun d => rfl)

end Free

section Coinv

end Coinv

section Cob

end Cob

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

variable {Gf : Type} [Group Gf] {G : Type} [Group G] (π : G →* Gf) (Δ : Subgroup G)

theorem secOf_mem (p : Gf) : secOf π Δ p ∈ Δ := by
  unfold secOf
  split_ifs with h
  · exact (Subgroup.mem_map.1 h).choose_spec.1
  · exact Δ.one_mem

theorem secOf_map {p : Gf} (hp : p ∈ Δ.map π) : π (secOf π Δ p) = p := by
  unfold secOf
  rw [dif_pos hp]
  exact (Subgroup.mem_map.1 hp).choose_spec.2

end Sec

section LC

end LC

section Ind

end Ind

section Norm

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf]

open Classical in
theorem coeff_nrmS (D : Subgroup Gf) [Fintype D] (z : Gf) :
    (nrmS Λ D).coeff z = if z ∈ D then 1 else 0 := by
  unfold nrmS
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  split_ifs with hz
  · rw [Finset.sum_eq_single ⟨z, hz⟩ (fun d _ hd => if_neg fun h => hd (Subtype.ext h))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  · exact Finset.sum_eq_zero fun d _ => if_neg fun h : (d : Gf) = z => hz (h ▸ d.2)

end Norm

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

end Circ

section Gen

variable {Γ : Type*} [Mul Γ] [TopologicalSpace Γ] {N : ℕ} [NeZero N] {M : Type*} [AddCommGroup M] (hM : ∀ m : M, N • m = 0)

include hM in
theorem one_val_nsmul (m : M) : (1 : ZMod N).val • m = m := by
  rw [ZMod.val_one_eq_one_mod, nsmul_mod_eq hM, one_nsmul]

end Gen

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SFrob =====
section

/-!
# S4-PD E4frob (generic): the Frobenius on the top term of the cone

For `ψ` with boundary data `(t, h)` (`BdryCompat`), bijective `t`, conjugate decomposition images `hD` and the twist
`hTW : e(φ_s⁻¹ σ_s φ_s) = c • e(σ_{t s})` (`φ_s = ψ h_s`), the residue carries the cone Frobenius `frob2` to
`c • (π ψ) ·` (`resL_frob2`), so `cokResEquiv` carries it to `c • lftΓ ψ` (`cokResEquiv_frob`).
* `single_mul_nrmS`: `x · N_{D'} = N_D · x` for `D = x D' x⁻¹`; `map_conj_mem`: `π ψ` normalises `π(Γ)`.
* `lftΓ ψ : A_Γ → A_Γ`, `[a] ↦ [π(ψ) a]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

section Nrm

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf]

/-- `x · N_{D'} = N_D · x` when `D = x D' x⁻¹`. -/
theorem single_mul_nrmS (D D' : Subgroup Gf) [Fintype D] [Fintype D'] (x : Gf)
    (hD : ∀ d, d ∈ D' ↔ x * d * x⁻¹ ∈ D) :
    single x (1 : Λ) * nrmS Λ D' = nrmS Λ D * single x (1 : Λ) := by
  let e : D' ≃ D :=
    { toFun := fun d => ⟨x * d * x⁻¹, (hD d).1 d.2⟩
      invFun := fun d => ⟨x⁻¹ * d * x, (hD _).2 (by simp [mul_assoc])⟩
      left_inv := fun d => Subtype.ext (by simp [mul_assoc])
      right_inv := fun d => Subtype.ext (by simp [mul_assoc]) }
  simp only [nrmS, Finset.mul_sum, Finset.sum_mul, single_mul_single, mul_one]
  exact Fintype.sum_equiv e _ _ (fun d => by simp [e, mul_assoc])

end Nrm

section Lft

end Lft

section Frob

namespace ResHyp

end ResHyp

end Frob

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

theorem trin_monic {p : ℕ} (hp : 0 < p) (F : L) : (trin p F).Monic := by
  rw [trin_eq]
  exact monic_X_pow_add (trin_degree_lt hp F)

theorem trin_natDegree {p : ℕ} (hp : 0 < p) (F : L) : (trin p F).natDegree = p + 1 := by
  rw [trin_eq, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact trin_degree_lt hp F

end Trin

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Fix =====
section

/-!
# Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)

* `abhy p N f = X^(N(p+1)) - f X^N + 1 ∈ A[X]`; in characteristic `p`, `z · G'(z) = -N` at every root
  (`abhy_ud`), so every root lies in `K_U` when `N` is a unit of `A` (`mem_maxUnram_abhy`).
* `valuation_smul_lt_one`: an inertia element preserves `v_P(w) < 1`.
* `fix_small_root`: an inertia element fixes the unique root `w` with `v_P(w) < 1` of a split trinomial
  `X^(p+1) - F X + 1` with `1 < v_P(F)` and `F` fixed (Newton uniqueness, `trin_existsUnique_small`).
* `one_lt_valuation_level`: a pole of `a ∈ K` at `x = Q ∩ R0` is a pole at the prime `Q ∩ B_L` of every level.
* `fix_of_inertia_small`: pro-chart inertia elements fix the small root at a finite Galois level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

section Abhy

variable {A : Type} [CommRing A]

theorem aeval_abhy {R : Type*} [CommRing R] [Algebra A R] (p N : ℕ) (f : A) (y : R) :
    aeval y (abhy p N f) = (y ^ N) ^ (p + 1) - algebraMap A R f * y ^ N + 1 := by
  simp [abhy, pow_mul]

theorem abhy_monic [Nontrivial A] {p N : ℕ} (hp : 0 < p) (hN : 0 < N) (f : A) : (abhy p N f).Monic := by
  have h : abhy p N f = X ^ (N * (p + 1)) + (C (-f) * X ^ N + C 1) := by
    rw [abhy, C_neg, C_1]; ring
  rw [h]
  refine monic_X_pow_add ?_
  calc degree (C (-f) * X ^ N + C 1) ≤ (N : WithBot ℕ) :=
        (degree_add_le _ _).trans (max_le (degree_C_mul_X_pow_le _ _)
          (degree_C_le.trans (by exact_mod_cast Nat.zero_le N)))
    _ < ((N * (p + 1) : ℕ) : WithBot ℕ) := by exact_mod_cast (show N < N * (p + 1) by nlinarith)

theorem aeval_derivative_abhy {R : Type*} [CommRing R] [Algebra A R] (p : ℕ) {N : ℕ} (hN : N ≠ 0)
    (f : A) (y : R) :
    y * aeval y (derivative (abhy p N f)) =
      ((N * (p + 1) : ℕ) : R) * y ^ (N * (p + 1)) - (N : R) * (algebraMap A R f * y ^ N) := by
  have h1 : N * (p + 1) ≠ 0 := Nat.mul_ne_zero hN (Nat.succ_ne_zero p)
  rw [abhy, derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow, derivative_X_pow,
    derivative_one, add_zero]
  simp only [map_sub, map_mul, aeval_C, aeval_X_pow, map_natCast]
  rw [← mul_pow_sub_one h1 y, ← mul_pow_sub_one hN y]
  ring

variable {K : Type} [Field K] [Algebra A K]

theorem map_abhy_one {L : Type*} [Field L] [Algebra K L] (p : ℕ) (f : A) :
    ((abhy p 1 f).map (algebraMap A K)).map (algebraMap K L) = trin p (algebraMap K L (algebraMap A K f)) := by
  simp [abhy, trin, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

end Abhy

section Gen

end Gen

section Level

end Level

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobE =====
section

/-!
# S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations

Let `S / A` be a finite torsion-free extension of Dedekind domains with Galois group `H` (`IsGaloisGroup H A S`),
`Q` a height-one prime of `S` with finite residue field and `p = Q ∩ A`. Then the ramification index of `Q`
over `p` is `|Q.inertia H|` (`card_inertia_eq_ramificationIdxIn`), so the `Q`-adic valuation restricts to
`|Q.inertia H|` times the `p`-adic one (`intValuation_liesOver`, `valuation_liesOver`). We record this for the
additive valuations `adicAdd` of `GlobV`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero

namespace RamanujanPetersson.Swan

section Core

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  (H : Type*) [Group H] [Finite H] [MulSemiringAction H S] [IsGaloisGroup H A S]
  (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)]

attribute [local instance] Ideal.Quotient.field in
/-- The ramification index of `Q` over `Q ∩ A` is the order of the inertia group of `Q` in `H`. -/
theorem ramificationIdx'_under_eq_card :
    (Q.under A).asIdeal.ramificationIdx' Q.asIdeal = Nat.card (Q.asIdeal.inertia H) := by
  have := liesOver_under (A := A) Q
  have : (Q.under A).asIdeal.IsMaximal := (Q.under A).isMaximal
  have : Finite (A ⧸ (Q.under A).asIdeal) :=
    Finite.of_injective (algebraMap (A ⧸ (Q.under A).asIdeal) (S ⧸ Q.asIdeal)) (RingHom.injective _)
  have : Finite (Q.under A).asIdeal.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField (Q.under A).asIdeal).2
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := H) (Q.under A).asIdeal Q.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under A).asIdeal Q.asIdeal H,
    Ideal.ramificationIdx'_eq_ramificationIdx (Q.under A).asIdeal Q.asIdeal (Q.under A).ne_bot]

end Core

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Cone_TwLoc =====
section

/-!
# S4-PD (4), arithmetic twist part A: the local twist of tame characters

For `J ≤ I(Q)` with `σ ^ (p^k d) ∈ J` on `I(Q)` (as in `tame_inertia_le`), and `φ` stabilising `Q` with
`φ ζ = ζ ^ q` (`ζ` a primitive `N d`-th root of unity fixed by inertia):

* `exists_twist_char`: a generator `θ : J → ℤ/N` of the locally constant characters with
  `θ (φ σ φ⁻¹) = q • θ σ` (the cyclotomic twist, from the twist clause of `exists_tame_char` at level `N d`).
* `twist_hom`: every locally constant homomorphism `χ : J → M` to an abelian group killed by `N` satisfies
  `χ (φ σ φ⁻¹) = q • χ σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section Alg

theorem val_nsmul_nsmul {N : ℕ} [NeZero N] {M : Type*} [AddCommGroup M] (hM : ∀ m : M, N • m = 0) (q : ℕ)
    (z : ZMod N) (m : M) : (q • z).val • m = q • z.val • m := by
  have e : q • z = ((q * z.val : ℕ) : ZMod N) := by
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast, nsmul_mod_eq hM, mul_nsmul']

end Alg

end

end TameInertia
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

@[simp] theorem geoToΓ_coe (h : geoU Γ H) : ((geoToΓ Γ H h : Γ) : G) = ((h : H) : G) := rfl

theorem geoToΓ_mul (a b : geoU Γ H) : geoToΓ Γ H (a * b) = geoToΓ Γ H a * geoToΓ Γ H b := rfl

theorem continuous_geoToΓ : Continuous (geoToΓ Γ H) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-! ## Extension from `Γ` to `G = H Γ` -/

section Ext

variable (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ)

theorem coindExt_apply (φ : Γ → M) (hφ : EquivOnΓ Γ H σ φ) (y : Γ) :
    coindExt Γ H σ hcov φ y = φ y :=
  (hφ _ _ _ (dec_spec Γ H hcov y)).symm

include hcov in
/-- Elements of `f_* M` are determined by their values on `Γ` when `G = H Γ`. -/
theorem coind_ext_Γ {F F' : coindV H.subtype σ} (hF : ∀ y : Γ, (F : G → M) y = (F' : G → M) y) :
    F = F' := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨h, γ, rfl⟩ := hcov x
  rw [coind_mul_apply, coind_mul_apply, hF γ]

end Ext

/-! ## Degree 0 -/

/-! ## Degree 1: the map -/

/-- Restriction to `Γ ∩ H` followed by evaluation at `1`, on 1-cochains. -/
def resEv : (Γ → coindV H.subtype σ) →ₗ[k] (geoU Γ H → M) where
  toFun c h := ((c (geoToΓ Γ H h) : coindV H.subtype σ) : G → M) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Z1_coind_apply {c : Γ → coindV H.subtype σ} (hc : c ∈ Z1 (pushRep H σ) Γ) (a b : Γ) (x : G) :
    ((c (a * b) : coindV H.subtype σ) : G → M) x =
      (c a : G → M) x + (c b : G → M) (x * a) := by
  rw [((mem_Z1 _ _ c).mp hc).2 a b]; rfl

/-! ## Degree 1: surjectivity (the Shapiro lift) -/

end

end CurveCoh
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

/-- The cover group fixes `Fq(X)`. -/
theorem smul_algebraMap_K (σ : C.G) (x : RatFunc Fq) :
    σ • algebraMap (RatFunc Fq) L x = algebraMap (RatFunc Fq) L x := by
  have := C.isGaloisGroup_frac (RatFunc Fq) L
  have : SMulCommClass C.G (RatFunc Fq) L := IsGaloisGroup.commutes
  exact smul_algebraMap σ x

end ASVal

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

theorem frobK_apply (x : k) : frobK Fq k x = x ^ Fintype.card Fq := rfl

theorem frobK_pow_finrank : frobK Fq k ^ Module.finrank Fq k = 1 := by
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (K := Fq) (L := k)]
  exact pow_orderOf_eq_one (FiniteField.frobeniusAlgEquivOfAlgebraic Fq k)

/-- The Frobenius conjugates `Q^{σ^j}` of a polynomial. -/
def conjPoly (Q : k[X]) (j : ℕ) : k[X] := Q.map ((frobK Fq k ^ j : k ≃ₐ[Fq] k) : k →+* k)

theorem conjPoly_coeff (Q : k[X]) (j n : ℕ) :
    (conjPoly Fq k Q j).coeff n = (frobK Fq k ^ j) (Q.coeff n) := by
  rw [conjPoly, Polynomial.coeff_map]
  rfl

theorem conjPoly_ne_zero {Q : k[X]} (hQ : Q ≠ 0) (j : ℕ) : conjPoly Fq k Q j ≠ 0 :=
  (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hQ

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

/-- `M` and `IntermediateField.extendScalars h` are the same field. -/
def eExt : M ≃ₐ[K] IntermediateField.extendScalars h where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end Ext

section Mem

end Mem

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrFix =====
section

/-!
# S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"

* `conj_mem_inertia`: inertia is stable under conjugation (translate the prime by the conjugating element).
* `mem_fixingSubgroup_iSup`: an automorphism fixes a compositum iff it fixes every piece.
* `exists_unramSet_ge`: a finite `E ⊆ K_U` lies in one unramified finite Galois `N`.
* `fix_of_unram`, `fix_of_unrIn`: an automorphism of `K̄` whose restriction to `M` is inertial fixes every unramified
  Galois `L ⊆ M` over `K`, and (if it fixes `E`) every unramified Galois `L' ⊆ M` over `E`.
* `le_sepCl_of_unrIn`: a Galois extension `L'` of `E ⊆ N` is separable over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Conj

end Conj

section Fix

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- An automorphism of `K̄` whose restriction to `M` is inertial fixes every unramified Galois `L ⊆ M`. -/
theorem fix_of_unram {L M : IntermediateField K (AlgebraicClosure K)} (hle : L ≤ M) [IsGalois K L] [Normal K M]
    (uL : IsUnramifiedSub A K L) (Q : Ideal (integralClosure A M)) [Q.IsPrime]
    (ρ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hρ : AlgEquiv.restrictNormalHom M ρ ∈ Q.inertia (M ≃ₐ[K] M)) : ∀ x ∈ L, ρ x = x := by
  have hP : (Q.comap (incl A K hle)).IsPrime := Ideal.IsPrime.comap _
  have hin : AlgEquiv.restrictNormalHom L ρ ∈ (Q.comap (incl A K hle)).inertia (L ≃ₐ[K] L) := by
    intro y
    show (incl A K hle) (AlgEquiv.restrictNormalHom L ρ • y - y) ∈ Q
    have h : AlgEquiv.restrictNormalHom M ρ • incl A K hle y - incl A K hle y ∈ Q := hρ (incl A K hle y)
    convert h using 2
    apply Subtype.ext; apply Subtype.ext
    show ((AlgEquiv.restrictNormalHom L ρ (y : L) : L) : AlgebraicClosure K) - ((y : L) : AlgebraicClosure K)
      = ((AlgEquiv.restrictNormalHom M ρ (incl A K hle y : M) : M) : AlgebraicClosure K)
        - ((y : L) : AlgebraicClosure K)
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    rfl
  rw [uL _ hP, Subgroup.mem_bot] at hin
  intro x hx
  have h1 := AlgEquiv.restrictNormalHom_apply L ρ ⟨x, hx⟩
  rw [hin] at h1
  exact h1.symm

/-- A Galois extension `L'` of `E ⊆ N` (`N` Galois over `K`) is separable over `K`. -/
theorem le_sepCl_of_unrIn {E N : IntermediateField K (AlgebraicClosure K)} (hN : N ∈ unramSet A K) (hEN : E ≤ N)
    (L' : IntermediateField E (AlgebraicClosure K)) [Algebra.IsSeparable E L'] :
    L'.restrictScalars K ≤ separableClosure K (AlgebraicClosure K) := by
  have := hN.2.1
  have : Algebra.IsSeparable K E :=
    Algebra.IsSeparable.of_algHom (F := K) (E' := N) (f := IntermediateField.inclusion hEN)
  intro x hx
  rw [mem_separableClosure_iff]
  have h1 : IsSeparable E (L'.val ⟨x, (IntermediateField.mem_restrictScalars K).1 hx⟩) :=
    IsSeparable.map L'.val L'.val.toRingHom.injective (Algebra.IsSeparable.isSeparable E _)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable K h1

end Fix

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Sub =====
section

/-!
# S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`

`ιE : Ē ≃ₐ[E] K̄`; `map_maxUnram`: `ιE` maps `K_U(E)` onto `K_U` (as `E`-field), giving `jE`; `theta`:
`π₁(E) → π₁(K)`, `σ ↦ jE σ jE⁻¹`, injective, continuous, with range the automorphisms fixing `E`; `thetaHomeo`:
`π₁(E) ≃ₜ* Δ` for `Δ` the fixing group of `E`; `exists_sub_of_isOpen`: every open `Δ` is such a fixing group.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh Topology

noncomputable section

section Pi1Sub

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (E : IntermediateField K (AlgebraicClosure K))

instance isAlgClosure_sub : IsAlgClosure E (AlgebraicClosure K) :=
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) E⟩

end Pi1Sub

end

end Lefschetz
end RamanujanPetersson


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

variable {Gf : Type} [Group Gf] (g : Pi1 A K) (ζ : maxUnram A K)

theorem ginv_pow_apply {q Q : ℕ} (hg : ∀ x : maxUnram A K, IsConst q x → g⁻¹ x = x ^ Q) (hζc : IsConst q ζ)
    (n : ℕ) : (g⁻¹ ^ n) ζ = ζ ^ (Q ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one, AlgEquiv.one_apply]
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hg ζ hζc, map_pow, ih, ← pow_mul, ← pow_succ]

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) {S T : Type} (I : S → Subgroup G) (J : T → Subgroup H) (π : T → S) (xT : T → Γ)

/-- On `Γ ∩ H` the inertia at the boundary point `t` of `U` is `x_t I_{π t} x_t⁻¹`. -/
def InertiaLift : Prop :=
  ∀ (t : T) (h : geoU Γ H), (h : H) ∈ J t ↔ (xT t : G)⁻¹ * ((h : H) : G) * xT t ∈ I (π t)

/-- The double cosets `(Γ ∩ H) x_t (I_s ∩ Γ)`, `π t = s`, cover `Γ`. -/
def DCover : Prop :=
  ∀ (s : S) (y : Γ), ∃ t : T, π t = s ∧
    ∃ (h : geoU Γ H) (g : Γ), (g : G) ∈ I s ∧ (y : G) = ((h : H) : G) * xT t * g

/-- Distinct `x_t` over the same `s` lie in distinct double cosets. -/
def DDisj : Prop :=
  ∀ (t t' : T), π t = π t' → ∀ (h : geoU Γ H) (g : Γ), (g : G) ∈ I (π t) →
    (xT t : G) = ((h : H) : G) * xT t' * g → t = t'

/-! ## Identities for cocycles with values in `f_* M` -/

/-! ## The map -/

/-! ## Injectivity -/

/-! ## Surjectivity -/

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtE =====
section

/-!
# S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count

* `mem_range_thetaE_iff_fix`: `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise;
* `resPt_mem_fix_iff`: `resPt x ∈ Gal(L/E) ↔ x` fixes `E`;
* `rfixE`: the `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`; `rfixEquiv : R_E ≃+* rfixE`;
* `kcInc`, `toStar`, `kappaE`: the constants of `E` in `K_U`, in `kStar`, in `rfixE`;
* `frob_apply_kStar`: a normalized Frobenius acts on `kStar` as `x ↦ x^Q`;
* `hGH_ptE`, `hcond_ptE`, `hRpG_ptE`, `hRpD_ptE`: the hypotheses of `card_fixed_blk_lift`;
* `card_pt_blk`: the `k_E`-points of `R_E` over a point `u` of `U` = `#{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

theorem isConst_pow_ptE {L : Type} [Field L] {q : ℕ} {x : L} (k : ℕ) (hx : IsConst q x) : IsConst q (x ^ k) := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

section PtE

section RFix

end RFix

section Hyp

end Hyp

end PtE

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] (Γ : Subgroup G) [hΓ : Γ.Normal] {S : Type} (I : S → Subgroup G)

theorem conjΓ_one' (g : Γ) : conjΓ Γ (1 : G) g = g := by
  ext
  simp

theorem conjΓ_mul' (ψ ψ' : G) (g : Γ) : conjΓ Γ (ψ * ψ') g = conjΓ Γ ψ' (conjΓ Γ ψ g) := by
  ext
  simp [mul_assoc]

/-! ## Composition -/

/-! ## Inner twists act trivially -/

theorem bdryCompat_inner (γ0 : Γ) : BdryCompat Γ I (γ0 : G) id (fun _ => γ0⁻¹) := by
  intro s g hg
  have e : ((γ0⁻¹ : Γ) : G)⁻¹ * ((γ0 : G)⁻¹ * g * γ0) * ((γ0⁻¹ : Γ) : G) = g := by
    simp only [Subgroup.coe_inv, inv_inv]
    group
  beta_reduce
  rw [e]
  exact hg

/-! ## Powers -/

/-- The correcting elements of `F(ψ, τ, h)^m`. -/
def hpow (ψ : G) (τ : S → S) (h : S → Γ) : ℕ → S → Γ
  | 0 => fun _ => 1
  | m + 1 => fun s => conjΓ Γ (ψ ^ m) (h s) * hpow ψ τ h m (τ s)

/-! ## Changing the correcting elements inside the inertia -/

/-! ## `H²_c` -/

end

end Lefschetz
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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) [Γ.Normal] {S T : Type} (I : S → Subgroup G) (π : T → S) (xT : T → Γ)

/-- The Frobenius data `(ψ, τ, h)` on `V` and `(ψ, τ', h')` on the cover `U` match. -/
def FrobMatch (ψ : H) (τ : S → S) (h : S → Γ) (τ' : T → T) (h' : T → geoU Γ H) : Prop :=
  ∀ t : T, π (τ' t) = τ (π t) ∧
    (((h' t : H) : G) * (xT (τ' t) : G))⁻¹ * ((ψ : G)⁻¹ * (xT t : G) * (ψ : G) * (h (π t) : G)) ∈ I (τ (π t))

end Shap

/-! ## Ambient transport commutes with Frobenius -/

section Amb

open CupDuality

variable {k : Type} [CommRing k] {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] {M : Type} [AddCommGroup M] [Module k M] {Δ₁ : Subgroup G₁} {Δ₂ : Subgroup G₂} [Δ₁.Normal] [Δ₂.Normal] {e : Δ₁ ≃ₜ* Δ₂}

theorem conjΓ_tr (E : G₁ ≃* G₂) (hE : ∀ g : Δ₁, ((e g : Δ₂) : G₂) = E g) (ψ : G₁) (g : Δ₂) :
    conjΓ Δ₁ ψ (e.symm g) = e.symm (conjΓ Δ₂ (E ψ) g) := by
  have key : E ((e.symm g : Δ₁) : G₁) = (g : G₂) := by
    rw [← hE, ContinuousMulEquiv.apply_symm_apply]
  have h1 : e (conjΓ Δ₁ ψ (e.symm g)) = conjΓ Δ₂ (E ψ) g :=
    Subtype.ext (by rw [hE, conjΓ_val, conjΓ_val, map_mul, map_mul, map_inv, key])
  rw [← h1, ContinuousMulEquiv.symm_apply_apply]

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

include hσ in
theorem coind_triv_mul (F : coindV H.subtype σ) (h : H) (x : G) :
    (F : G → k) ((h : G) * x) = (F : G → k) x := by
  rw [coind_mul_apply, hσ]
  rfl

end H2Sh

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwNorm =====
section

/-!
# S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation

The twisted forms of `kchar_conj`, `norm_conj`, `normAll_conj` and `chi_eq_of_norm` (`Def_RP_Cone_ResTr`): if `x`
acts on `ζ_N` by `x ζ_N = ζ_N ^ w` (e.g. a Frobenius lift, `w = q`), then conjugating a normalised generator by `x`
gives a generator `w`-normalised at `x • Q` (`NormAllTw`), and a `w`-normalised generator has `w` times the
`χ`-value of a normalised one at the same prime (`chi_eq_of_normTw`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section ConjTw

variable {K E : Type} [Field K] [Field E] [Algebra K E] {N : ℕ} [NeZero N] {ζ : E}

/-- **Kummer characters under twisted conjugation**: if `α = γ β`, `γ ζ = ζ ^ w` and `(τ β / β) ^ N = 1`, then
`kchar α (γ τ γ⁻¹) = w * kchar β τ`. -/
theorem kchar_conj_tw (hζ : IsPrimitiveRoot ζ N) {J J' : Subgroup (E ≃ₐ[K] E)} {γ : E ≃ₐ[K] E} {w : ZMod N}
    (hγ : γ ζ = epow ζ w) {α β : Eˣ} (hβ : (α : E) = γ (β : E)) (τ : J)
    (hτ' : γ * (τ : E ≃ₐ[K] E) * γ⁻¹ ∈ J') (hpow : ((τ : E ≃ₐ[K] E) (β : E) / β) ^ N = 1) :
    kchar hζ (Γ := J') α ⟨γ * (τ : E ≃ₐ[K] E) * γ⁻¹, hτ'⟩ = w * kchar hζ (Γ := J) β τ := by
  have h1 : (γ * (τ : E ≃ₐ[K] E) * γ⁻¹) (α : E) / α = γ ((τ : E ≃ₐ[K] E) (β : E) / β) := by
    rw [map_div₀, hβ]
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have e1 : (τ : E ≃ₐ[K] E) (β : E) / β = ζ ^ (dlog hζ ((τ : E ≃ₐ[K] E) (β : E) / β)).val :=
    (epow_dlog hζ hpow).symm
  have h2 : γ ((τ : E ≃ₐ[K] E) (β : E) / β) = epow ζ (w * dlog hζ ((τ : E ≃ₐ[K] E) (β : E) / β)) := by
    calc γ ((τ : E ≃ₐ[K] E) (β : E) / β)
        = γ (ζ ^ (dlog hζ ((τ : E ≃ₐ[K] E) (β : E) / β)).val) := congrArg (fun z => γ z) e1
      _ = (γ ζ) ^ (dlog hζ ((τ : E ≃ₐ[K] E) (β : E) / β)).val := map_pow _ _ _
      _ = epow ζ (w * dlog hζ ((τ : E ≃ₐ[K] E) (β : E) / β)) := by rw [hγ, epow_pow hζ]
  show dlog hζ _ = w * dlog hζ _
  rw [h1, h2, dlog_epow]

end ConjTw

section Conj

end Conj

section S3

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Cancel =====
section

/-!
# S4-Lefschetz (L2): cancelling a non-unit factor by lifting the coefficient level

The Hattori-Stallings centraliser formula only gives `|Z(γ)| * τ_[γ] = |Z(γ)| * N_γ` in `ℤ/lᵐ`, and `|Z(γ)|` need not
be a unit. The cure: compute at the higher level `ℤ/l^(n+k)` with `|Z(γ)| ∣ l^k`-part absorbed, then reduce to `ℤ/lⁿ`.
* `cast_eq_of_mul_eq`: if `a * x = a * y` in `ZMod (l ^ (n + k))` and `a ∣ l ^ k`, then `x` and `y` have the same image
  in `ZMod (l ^ n)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.Lefschetz

/-- **Cancellation by lifting the level.** If `a * x = a * y` in `ℤ/l^(n+k)` and `a ∣ l^k`, then `x ≡ y` in `ℤ/lⁿ`. -/
theorem cast_eq_of_mul_eq {l : ℕ} (hl : 0 < l) (n k a : ℕ) (ha : a ∣ l ^ k)
    (x y : ZMod (l ^ (n + k))) (h : (a : ZMod (l ^ (n + k))) * x = a * y) :
    ZMod.castHom (lvl_dvd l n k) (ZMod (l ^ n)) x = ZMod.castHom (lvl_dvd l n k) (ZMod (l ^ n)) y := by
  have : NeZero (l ^ (n + k)) := ⟨pow_ne_zero _ hl.ne'⟩
  rw [← sub_eq_zero, ← map_sub]
  have h0 : (a : ZMod (l ^ (n + k))) * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rw [← ZMod.natCast_zmod_val (x - y), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨b, hb⟩ := ha
  have hapos : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hb
    exact pow_ne_zero _ hl.ne' hb
  have hdvd : l ^ n ∣ (x - y).val := by
    have h1 : a * (l ^ n * b) ∣ a * (x - y).val := by
      have he : a * (l ^ n * b) = l ^ (n + k) := by rw [pow_add, hb]; ring
      rw [he]
      exact h0
    exact dvd_trans (dvd_mul_right _ b) ((mul_dvd_mul_iff_left hapos).1 h1)
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff]
  exact hdvd

end RamanujanPetersson.Lefschetz


end

-- ===== S4.Def_RP_EtOrth_AsGeo =====
section

/-!
# S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`

For any field `k ⊇ 𝔽_q` of characteristic `p` and `f ∈ k[X]` of degree `N ≥ 1` with `p ∤ N`, the Artin-Schreier
value `asVal f : π₁(k[X]) → 𝔽_q` is **surjective** (`asVal_surjective`). Proof (trace trick): if the range `H` is
proper, some `a ≠ 0` has `Tr(a·H) = 0` (`exists_trace_vanish`); then `w = Σ_{i<n} (a y)^{p^i}` is fixed by `π₁`, so
`w ∈ FK`, integral over `k[X]`, hence `w ∈ k[X]` with `w^p - w = -a f`, impossible for degree reasons
(`not_as_poly`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open ArtinSchreier

section Dual

end Dual

section Deg

end Deg

section Geo

variable (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p]
  (k : Type) [Field k] [Algebra Fq k]
  (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

theorem cU_eq (c : Fq) : cU Fq k[X] FK c = cUHom Fq k FK c := rfl

theorem isIntegral_cU (c : Fq) : IsIntegral k[X] (cU Fq k[X] FK c) := by
  have : cU Fq k[X] FK c = algebraMap k[X] (maxUnram k[X] FK) (algebraMap Fq k[X] c) := by
    rw [cU, IsScalarTower.algebraMap_apply Fq k[X] FK, ← IsScalarTower.algebraMap_apply k[X] FK]
  rw [this]
  exact isIntegral_algebraMap

end Geo

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_GosSw =====
section

/-!
# S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count

For the Artin-Schreier field `M_f` of `f ∈ 𝔽_q[T]` (`π = asPi`): **`val_asPi`** (the AS value of the cover is `asVal`),
**`iotaG_asPi`** (`iotaG = id`), **`swanQ_as`** (Swan conductor at `∞` of any representation: `N · cod`),
`invCardAs` (`|Gal(M_f/K)|` invertible in `𝔽_l`) and the arithmetic step `count_alg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

theorem fixd_top_eq {k V : Type} [Field k] [AddCommGroup V] [Module k V] {G : Type} [Group G]
    (ρ : Representation k G V) : Swan.fixd ρ ⊤ = invariants ρ := by
  ext v
  rw [Swan.mem_fixd, mem_invariants]
  exact ⟨fun h g => h g (Subgroup.mem_top g), fun h g _ => h g⟩

end AS

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPi1Geo_Gen =====
section

/-!
# S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial

* `exists_isConst_gen`: finitely many constants `x` (`IsConst p x`) of a field of characteristic `p` are `0` or
  powers of ONE constant `ζ` (the constants of a common level form a finite field, whose unit group is cyclic).
* `exists_const_of_finset`: if `FK` is generated over `F` by its constants, finitely many elements of `FK` lie in
  `F⟮ζ⟯` for one constant `ζ`.
* `eval_mem_of_coeff_mem`, `sub_mem_of_eval_map`: `τ x - x ∈ Q` for `x = f(ζ)`, `τ ζ = ζ`, `f` over a subring on
  which `τ` acts through an inertia element.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section Gen

variable {Ω : Type} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

/-- Finitely many constants are `0` or powers of one constant. -/
theorem exists_isConst_gen (s : Finset Ω) (hs : ∀ x ∈ s, IsConst p x) :
    ∃ ζ : Ω, IsConst p ζ ∧ ∀ x ∈ s, x = 0 ∨ ∃ k : ℕ, ζ ^ k = x := by
  classical
  let n : Ω → ℕ := fun x => if h : IsConst p x then h.choose else 1
  have hn : ∀ x, 0 < n x := fun x => by
    by_cases h : IsConst p x
    · simp only [n, dif_pos h]; exact h.choose_spec.1
    · simp only [n, dif_neg h]; exact Nat.one_pos
  set N := ∏ x ∈ s, n x with hN
  have hN0 : 0 < N := Finset.prod_pos fun x _ => hn x
  have hxN : ∀ x ∈ s, x ^ p ^ N = x := fun x hx => by
    have h := hs x hx
    have h1 : x ^ p ^ n x = x := by simp only [n, dif_pos h]; exact h.choose_spec.2
    obtain ⟨m, hm⟩ : n x ∣ N := Finset.dvd_prod_of_mem n hx
    rw [hm]
    exact pow_pow_mul_eq_self h1 m
  let S : Subfield Ω := (iterateFrobenius Ω p N).eqLocusField (RingHom.id Ω)
  have hmemS : ∀ y : Ω, y ∈ S ↔ y ^ p ^ N = y := fun y => by
    show iterateFrobenius Ω p N y = y ↔ _
    rw [iterateFrobenius_def]
  have h1 : 1 < p ^ N := Nat.one_lt_pow hN0.ne' hp.out.one_lt
  have hpoly : (X ^ p ^ N - X : Polynomial Ω) ≠ 0 :=
    (monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by exact_mod_cast h1))).ne_zero
  have hfin : (S : Set Ω).Finite := by
    refine Set.Finite.subset (Polynomial.rootSet_finite (X ^ p ^ N - X : Polynomial Ω) Ω) fun y hy => ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨hpoly, ?_⟩
    rw [map_sub, map_pow, aeval_X, (hmemS y).1 hy, sub_self]
  have : Finite S := hfin.to_subtype
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Sˣ)
  refine ⟨((g : S) : Ω), ⟨N, hN0, (hmemS _).1 (g : S).2⟩, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  right
  have hxS : x ∈ S := (hmemS x).2 (hxN x hx)
  let u : Sˣ := Units.mk0 ⟨x, hxS⟩ (fun h => hx0 (congrArg Subtype.val h))
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).2 (hg u)
  refine ⟨k, ?_⟩
  have := congrArg (fun v : Sˣ => ((v : S) : Ω)) hk
  simpa [u] using this

variable {F FK : Type} [Field F] [Field FK] [Algebra F FK] [CharP FK p]

/-- If `FK` is generated over `F` by constants, finitely many elements lie in `F⟮ζ⟯` for one constant `ζ`. -/
theorem exists_const_of_finset (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (T : Finset FK) :
    ∃ ζ : FK, IsConst p ζ ∧ ∀ c ∈ T, c ∈ F⟮ζ⟯ := by
  classical
  have key : ∀ c : FK, ∃ Tc : Finset FK, (Tc : Set FK) ⊆ {x : FK | IsConst p x} ∧ c ∈ adjoin F (Tc : Set FK) :=
    fun c => exists_finset_of_mem_adjoin (hgen c)
  choose Tc hTc1 hTc2 using key
  obtain ⟨ζ, hζ, hgenζ⟩ := exists_isConst_gen p (T.biUnion Tc) fun x hx => by
    obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.1 hx
    exact hTc1 c hxc
  refine ⟨ζ, hζ, fun c hc => ?_⟩
  refine (adjoin_le_iff.2 fun y hy => ?_) (hTc2 c)
  rcases hgenζ y (Finset.mem_biUnion.2 ⟨c, hc, hy⟩) with h0 | ⟨k, hk⟩
  · rw [h0]; exact zero_mem _
  · rw [← hk]; exact pow_mem (mem_adjoin_simple_self F ζ) k

end Gen

section Eval

end Eval

end

end EtPi1Geo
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

omit hp [CharP F p] [Algebra.IsAlgebraic F FK] in
/-- Two `F`-algebra maps out of `FK` that agree on constants agree (`hgen`). -/
theorem algHom_ext_const (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) {M : Type} [Field M]
    [Algebra F M] {f g : FK →ₐ[F] M} (h : ∀ x : FK, IsConst p x → f x = g x) : f = g := by
  have hS : (⊤ : IntermediateField F FK) = adjoin F {x : FK | IsConst p x} :=
    (eq_top_iff.2 fun c _ => hgen c).symm
  have hfg : f.comp (topEquiv : (⊤ : IntermediateField F FK) ≃ₐ[F] FK).toAlgHom =
      g.comp (topEquiv : (⊤ : IntermediateField F FK) ≃ₐ[F] FK).toAlgHom :=
    algHom_ext_of_eq_adjoin F hS fun x hx => h x hx
  ext c
  exact DFunLike.congr_fun hfg ⟨c, mem_top⟩

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_InstF =====
section

/-!
# S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants

For `k` algebraic over a finite field (so every `c : k` is a constant, `isConst_of_isIntegral`) and
`FK = F(k)` (`hFK`): `hgen_of` (`FK` generated by constants), `isAlgebraic_of`; for `k` algebraically closed
`hcl_of_isAlgClosed` (every constant of `F̄K` lies in `FK`); `isIntegral_polyMap` (`R[X] → k[X]` integral).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section InstF

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- An element integral over a finite field is a constant. -/
theorem isConst_of_isIntegral {Fq L : Type} [Field Fq] [Finite Fq] [Field L] [CharP L p] [Algebra Fq L]
    {c : L} (hc : IsIntegral Fq c) : IsConst p c := by
  haveI := adjoin.finiteDimensional hc
  haveI : Finite Fq⟮c⟯ := Module.finite_of_finite Fq
  letI : Fintype Fq⟮c⟯ := Fintype.ofFinite _
  haveI : CharP Fq⟮c⟯ p := (RingHom.charP_iff_charP (algebraMap Fq⟮c⟯ L) p).2 inferInstance
  obtain ⟨n, -, hn⟩ := FiniteField.card Fq⟮c⟯ p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card (⟨c, mem_adjoin_simple_self Fq c⟩ : Fq⟮c⟯)
  rw [hn] at h
  simpa using congrArg (fun x : Fq⟮c⟯ => (x : L)) h

/-- A constant of a field `M` with an algebraically closed `k → M` lies in the image of `k`. -/
theorem exists_algebraMap_eq_of_isConst (k M : Type) [Field k] [Field M] [Algebra k M] [IsAlgClosed k]
    (x : M) (hx : IsConst p x) : ∃ a : k, algebraMap k M a = x := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hint : IsIntegral k x := isIntegral_of_pow_eq_self p hn hxn
  exact minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))

end InstF

/-- `R[X] → S[X]` (coefficientwise) is integral when every element of `S` is a constant. -/
theorem isIntegral_polyMap (p : ℕ) [Fact p.Prime] {R S : Type} [CommRing R] [Field S] [Algebra R S]
    (hS : ∀ c : S, IsConst p c) :
    @Algebra.IsIntegral R[X] S[X] _ _ (mapRingHom (algebraMap R S)).toAlgebra := by
  letI := (mapRingHom (algebraMap R S)).toAlgebra
  refine ⟨fun f => ?_⟩
  rw [f.as_sum_range_C_mul_X_pow]
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ (IsIntegral.pow ?_ _)
  · obtain ⟨n, hn, h⟩ := hS (f.coeff i)
    exact isIntegral_of_pow_eq_self p hn (by rw [← C_pow, h])
  · have : (X : S[X]) = algebraMap R[X] S[X] X := (map_X _).symm
    rw [this]
    exact isIntegral_algebraMap

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Inv =====
section

/-!
# S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order

* `i_pow_of_coprime`: for a ramification function `R`, `R.i (σ ^ c) = R.i σ` when `c` is prime to `ord σ`;
* `iQ_pow_of_coprime`: the same for `i_Q` on the inertia group `I_Q`;
* **`Phi_pow_of_coprime`**: `Φ(τ ^ c) = Φ(τ)` for `c` prime to `ord τ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Oinf)
open RamanujanPetersson.RR

section RamPow

variable {H : Type*} [Group H] (R : Swan.RamFn H)

theorem i_le_i_pow (σ : H) (k : ℕ) : R.i σ ≤ R.i (σ ^ k) := by
  induction k with
  | zero => rw [pow_zero, R.i_one]; exact le_top
  | succ k ih =>
    rw [pow_succ]
    exact le_trans (le_min ih le_rfl) (R.le_mul _ _)

theorem i_pow_of_coprime (σ : H) {c : ℕ} (hc : Nat.Coprime c (orderOf σ)) : R.i (σ ^ c) = R.i σ := by
  obtain ⟨d, hd⟩ := exists_pow_eq_self_of_coprime hc
  refine le_antisymm ?_ (i_le_i_pow R σ c)
  calc R.i (σ ^ c) ≤ R.i ((σ ^ c) ^ d) := i_le_i_pow R _ d
    _ = R.i σ := by rw [hd]

end RamPow

section IQ

end IQ

section Tow

end Tow

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_LIFTb =====
section

/-!
# S4-GOS-C, part LIFTb: lifting the idempotent of a projective module

For `Λ → Λ'` onto with kernel `t Λ`, `t ^ N = 0`, a free finite `Λ'`-module `Y'` with basis `b` and a projective
(Higman) `Λ'`-representation `σ'`: **`exists_idem_lift`** gives an equivariant section `s'` of `pMap σ' b` and an
equivariant idempotent `e` of the free permutation module `G × ι → Λ` with `red ∘ e = (s' ∘ pMap) ∘ red`
(lift `s' ∘ pMap` equivariantly, then correct it to an idempotent by `1 - (1 - x ^ n) ^ n`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

attribute [local instance] leftAct

section Int

variable {Λ Λ' : Type*} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {X : Type*}

theorem int_pow {a : Module.End Λ (X → Λ)} {a' : Module.End Λ (X → Λ')} (ha : red X ∘ₗ a = a' ∘ₗ red X) :
    ∀ k : ℕ, red X ∘ₗ (a ^ k) = (a' ^ k) ∘ₗ red X
  | 0 => by rw [pow_zero, pow_zero]; exact int_one
  | k + 1 => by rw [pow_succ, pow_succ]; exact int_mul (int_pow ha k) ha

end Int

end RamanujanPetersson.GOS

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

end Ring

section Pull

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] {X : Type} [AddCommGroup X] [Module k X]
  {ρ : Representation k G M} {ρX : Representation k G X}

/-- Cocycles with values in the image of an injective `f` come from the source. -/
theorem exists_pull_Z1 (Γ' : Subgroup G) {f : M →ₗ[k] X} (hf : IsEquivariant ρ ρX f)
    (hinj : Function.Injective f) (c : Z1 ρX Γ') (h : ∀ g, (c : Γ' → X) g ∈ Set.range f) :
    ∃ c' : Z1 ρ Γ', ∀ g, f ((c' : Γ' → M) g) = (c : Γ' → X) g := by
  obtain ⟨hlc, hcoc⟩ := (mem_Z1 ρX Γ' _).1 c.2
  set a : Γ' → M := fun g => Function.invFun f ((c : Γ' → X) g) with ha
  have fa : ∀ g, f (a g) = (c : Γ' → X) g := fun g => Function.invFun_eq (h g)
  refine ⟨⟨a, (mem_Z1 ρ Γ' _).2 ⟨hlc.comp (Function.invFun f), fun g g' => hinj ?_⟩⟩, fa⟩
  show f (a (g * g')) = f (a g + ρ g (a g'))
  rw [map_add, hf, fa, fa, fa]
  exact hcoc g g'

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

/-- The `F_q`-structure of `Γ(Y, ⊤)` for `Y` over `Spec K`. -/
def ιOf {Y : Scheme.{0}} (gY : Y ⟶ Spec (CommRingCat.of K)) : Fq →+* Γ(Y, ⊤) :=
  gY.appTop.hom.comp (ιA Fq K)

omit [Fintype Fq] in
theorem ιOf_comp {Y Z : Scheme.{0}} (φ : Z ⟶ Y) (gY : Y ⟶ Spec (CommRingCat.of K)) :
    φ.appTop.hom.comp (ιOf Fq K gY) = ιOf Fq K (φ ≫ gY) := by
  ext a
  simp only [ιOf, RingHom.comp_apply, appTop_comp_apply]

omit [Fintype Fq] in
theorem ιOf_A1 : ιOf Fq K (A1.toSpecK K) = ιA Fq K[X] := by
  ext a
  simp only [ιOf, ιA, RingHom.comp_apply, A1.toSpecK, γA]
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

/-- A ring map from a field to `Γ(A^1_K, ⊤) = K[T]` takes constant values. -/
theorem exists_const_of_field {F : Type} [Field F] (φ : F →+* Γ(A1 K, ⊤)) (c : F) :
    ∃ a : K, φ c = γA K[X] (C a) := by
  let e := Scheme.ΓSpecIso (CommRingCat.of K[X])
  let φ' : F →+* K[X] := e.hom.hom.comp φ
  obtain ⟨a, ha⟩ : ∃ a : K, φ' c = C a := by
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    · obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 ((IsUnit.mk0 c hc).map φ')
      exact ⟨r, hr.symm⟩
  refine ⟨a, ?_⟩
  rw [← ha]
  exact (e.hom_inv_id_apply (φ c)).symm

variable {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

/-- The coordinate `t` on `A^1_S`. -/
def tP : Γ(pullback (A1.toSpecK K) gS, ⊤) := (pullback.fst (A1.toSpecK K) gS).appTop.hom (γA K[X] X)

/-- `pr^* g` on `A^1_S`. -/
def liftP (g : Γ(S, ⊤)) : Γ(pullback (A1.toSpecK K) gS, ⊤) := (pullback.snd (A1.toSpecK K) gS).appTop.hom g

/-- `pr^* g + t · pr^* h` on `A^1_S`. -/
def linP (g h : Γ(S, ⊤)) : Γ(pullback (A1.toSpecK K) gS, ⊤) := liftP K gS g + tP K gS * liftP K gS h

/-- The `F_q`-structure of `A^1_S`. -/
abbrev ιP : Fq →+* Γ(pullback (A1.toSpecK K) gS, ⊤) := ιOf Fq K (pullback.snd (A1.toSpecK K) gS ≫ gS)

end RamanujanPetersson.EtOrth

end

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

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ]

omit [IsAlgClosed K] in
theorem toSpecK_γA (a : K) : (A1.toSpecK K).appTop.hom (γA K a) = γA K[X] (C a + X * C 0) := by
  rw [map_zero, mul_zero, add_zero]
  simp only [A1.toSpecK, γA]
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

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

include he in
theorem h0_eq : H0 (ρ.comp φ) Γ' = H0 ρ Γ := by
  ext m
  rw [mem_H0, mem_H0]
  constructor
  · intro h g
    have h1 := h (e.symm g)
    rwa [MonoidHom.comp_apply, ← he, ContinuousMulEquiv.apply_symm_apply] at h1
  · intro h g
    rw [MonoidHom.comp_apply, ← he]
    exact h (e g)

/-- **`H⁰` transport.** -/
def h0Tr : H0 (ρ.comp φ) Γ' ≃ₗ[k] H0 ρ Γ := LinearEquiv.ofEq _ _ (h0_eq ρ φ e he)

theorem coe_h0Tr (m : H0 (ρ.comp φ) Γ') : (h0Tr ρ φ e he m : M) = m := rfl

end Tr

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_LpsiTr =====
section

/-!
# S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace

`A` a `k'`-algebra (`𝔽_q ⊆ k'` finite, compatible towers), `y` a root of `X^{q'} - X + f` (Katz's sign
`y - y^{q'} = f`): `z := Σ_{i < [k':𝔽_q]} y^{q^i}` is a root of `X^q - X + f` (`zU_mem_rootSet`) and
`σ z - z = Tr_{k'/𝔽_q}(σ y - y)`, so **`asVal_trace`**: `asVal_{𝔽_q} f σ = Tr (asVal_{k'} f σ)` and
**`lpsi_trace`**: `lpsi ψ f = lpsi (ψ ∘ Tr) f`; `traceChar_ne_one`: `ψ ∘ Tr ≠ 1` for `ψ ≠ 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial ArtinSchreier

noncomputable section

section LpsiTr

variable (Fq k' : Type) [Field Fq] [Fintype Fq] [Field k'] [Fintype k'] [Algebra Fq k']

/-- `ψ ∘ Tr_{k'/𝔽_q}` as an additive character of `k'`. -/
def traceChar {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) : AddChar k' Λ :=
  ψ.compAddMonoidHom (Algebra.trace Fq k').toAddMonoidHom

omit [Fintype Fq] [Fintype k'] in
theorem traceChar_apply {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) (a : k') :
    traceChar Fq k' ψ a = ψ (Algebra.trace Fq k' a) := rfl

theorem sub_pow_card_pow {R : Type} [CommRing R] [Algebra Fq R] (a b : R) (i : ℕ) :
    (a - b) ^ Fintype.card Fq ^ i = a ^ Fintype.card Fq ^ i - b ^ Fintype.card Fq ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, sub_pow_card Fq]

theorem sum_pow_card {R : Type} [CommRing R] [Algebra Fq R] {ι : Type} (s : Finset ι) (g : ι → R) :
    (∑ i ∈ s, g i) ^ Fintype.card Fq = ∑ i ∈ s, g i ^ Fintype.card Fq :=
  map_sum (FiniteField.frobeniusAlgHom Fq R) g s

end LpsiTr

end

end EtPi1Geo
end RamanujanPetersson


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

end BcBc

section Line

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)] (hg : g ≫ gS = A1.toSpecK K)

set_option backward.isDefEq.respectTransparency false in
/-- `1 × g : A¹_T × A¹_s ⟶ A¹_T × S`. -/
abbrev lineMap : pullback (A1.toSpecK K) (A1.toSpecK K) ⟶ pullback (A1.toSpecK K) gS :=
  pullback.map _ _ _ _ (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])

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

variable (K : Type) [Field K] [IsAlgClosed K] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

/-- The function `Q(T)` on `A¹_T × S`. -/
def liftT (Q : K[X]) : Γ(pullback (A1.toSpecK K) gS, ⊤) :=
  (pullback.fst (A1.toSpecK K) gS).appTop.hom (γA K[X] Q)

end Coord

section Swap

variable (K : Type) [Field K]

theorem swap_liftP (P : Γ(A1 K, ⊤)) :
    (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom (liftP K (A1.toSpecK K) P) =
      (pullback.fst (A1.toSpecK K) (A1.toSpecK K)).appTop.hom P := by
  rw [liftP, ← appTop_comp_apply, pullbackSymmetry_hom_comp_snd]

theorem swap_tP :
    (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom (tP K (A1.toSpecK K)) =
      (pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom (γA K[X] X) := by
  rw [tP, ← appTop_comp_apply, pullbackSymmetry_hom_comp_fst]

theorem fst_const_eq_snd (c : K) :
    (pullback.fst (A1.toSpecK K) (A1.toSpecK K)).appTop.hom (γA K[X] (C c)) =
      (pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom (γA K[X] (C c)) := by
  have h := toSpecK_γA K c
  rw [map_zero, mul_zero, add_zero] at h
  rw [← h, ← appTop_comp_apply, ← appTop_comp_apply, pullback.condition]

end Swap

section Fam

end Fam

section Line

end Line

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineInst =====
section

/-!
# S4-EtOrth, part 28: the named FOV-LINE instances (a)-(d)

Over `K` algebraically closed and algebraic over `F_q`, `Λ` finite with `l^m Λ = 0`, `(l : K) ≠ 0`
(LPSI-LIN `lpsiLin` discharges the `LpsiLin` hypothesis):
* **`fovLine_G2`** (a): `H⁰_c(A¹_s, g^* R¹ pr_! L_ψ(T^N + z₁·T + z₂·T^e)) = 0` on `A¹_T × S`, for every line
  `g : A¹_s ⟶ S` over `K` with `g^* z_i = a_i + s·b_i` (`e = 2`, or `3` in characteristic 2);
* **`fovLine_K6`** (b): the same with `L_ψ(...) ⊗ pr_T^* F`, `F` lisse on `A¹` with free closed stalks;
* **`fovLine_K7`** (c): `H⁰_c(A¹_s, R¹ pr_s! (L_ψ(s·T^N) ⊗ pr_T^* F)) = 0`;
* **`fovLine_NFT`** (d): `H⁰_c(A¹_y, R¹ pr_y! (L_ψ(x·y) ⊗ pr_x^* G)) = 0` (`H⁰_c(A¹, NFT G) = 0`);
* `unitSh_closed_basis`: stalks of `Λ_{A¹}` are free of rank one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtLpsi

/-- Stalks of `Λ_{A¹}` are free of rank one. -/
theorem unitSh_closed_basis (K : Type) [Field K] (Λ : Type) [CommRing Λ] (x : A1 K) :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj (unitSh Λ (A1 K)))) :=
  ⟨0, ⟨(Module.Basis.singleton (Fin 1) Λ).map
    (constStalkIso Λ (geomPtAt x) (ModuleCat.of Λ Λ)).toLinearEquiv.symm⟩⟩

section Fam

end Fam

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_Lisse2D_Wrap =====
section

/-!
# S4-Lisse2D, part 0: small-type wrappers for `Λ`-linear cohomology isomorphisms

Kernel cost (measured 12-01): every declaration that applies a generic combinator (`LinearEquiv.trans`,
`AddEquiv.toLinearEquiv`, `Basis.map`, ...) at `H^n` / `H^n_c` types with the synthesized `Ext` instances pays
about 7-10 s of kernel type checking (the instance terms carry the whole étale-sheaf abelian structure).
Named instances keep those terms out of later statements:
* scoped instances `hAddG`, `hMod`: `AddCommGroup (H Λ F n)`, `Module Λ (H Λ F n)` (definitionally the
  synthesized ones);
* `HisoW`, `pbcW`: `HisoL` and `pbcEquivL` restated with these instances;
* `hcMapU_smul`: `hcMapU (r • 𝟙)` is multiplication by `r`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLin RamanujanPetersson.EtArithA

universe u

/-- `H^n(X, F)` as an additive group (named, to keep `Ext` instance terms out of statements). -/
scoped instance (priority := 10000) hAddG {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (F : EtSh Λ X) (n : ℕ) :
    AddCommGroup (H Λ F n) := inferInstance

end RamanujanPetersson.Lisse2D

end

end

-- ===== S4.Def_RP_Lisse2D_G2 =====
section

/-!
# S4-Lisse2D, part 3: the G2 SUB-GATE (decision R27)

On `A^2_K = Spec K[z₀, z₁]` (`K` algebraically closed, algebraic over `F_q`), with `pr : A^1_T × A^2 ⟶ A^2` and
`G_q := R^q pr_! L_ψ(T^N + z₀·T + z₁·T^e)` (`e < N`, `p ∤ N`; the G2 family is `e = 2`, or `e = 3` in
characteristic 2):
* **`g2_stalk_basis`**: at every `K`-rational geometric point the stalk of `G_1` is free of rank `N - 1`
  (`rshriekStalkA1L`, `fibFamIso`, S4-EtOrth COUNT `lpsiCount`);
* **`g2_isLisse`**: `G_1` is lisse (S4-EtFinite LISSE-SURF `isLisse_of_lines`, line hypothesis S4-EtOrth FOV-LINE (a)
  `fovLine_G2`);
* **`g2_subgate`**: `G_1` lisse with free closed stalks of rank `N - 1`, `G_0 = 0`, `G_q = 0` for `q ≥ 3`.
  (`G_2 = 0` is clause G2b, owner S4-EtH2-W.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite

section Coord

variable (K : Type) [Field K]

/-- The coordinate `z_i` on `A^2_K = Spec K[z₀, z₁]`. -/
abbrev zc (i : Fin 2) : Γ(AnP K 2, ⊤) := γA (MvPolynomial (Fin 2) K) (MvPolynomial.X i)

/-- On the line `t ↦ z + t·d`: `z_i ↦ z_i + t·d_i`. -/
theorem line_zc (z d : Fin 2 → K) (i : Fin 2) :
    (line K 2 z d).appTop.hom (zc K i) = γA K[X] (C (z i) + X * C (d i)) := by
  simp only [line, γA]
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  simp only [CommRingCat.hom_ofHom, lineHom, MvPolynomial.eval₂Hom_X']
  ring

theorem natDegree_g2 (N e : ℕ) (a b : K) (hN : 1 < N) (he : e < N) :
    (X ^ N + C a * X + C b * X ^ e : K[X]).natDegree = N := by
  have h1 : (C a * X + C b * X ^ e : K[X]).natDegree < (X ^ N : K[X]).natDegree := by
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_C_mul_le a X) (by rw [natDegree_X]; exact hN)
    · exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le b e) he
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

end Coord

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (m : ℕ)

theorem smul_eq_zero_of_cast {Λ : Type} [CommRing Λ] {l m : ℕ} (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (x : Λ) :
    (l ^ m) • x = 0 := by
  rw [nsmul_eq_mul, hΛ', zero_mul]

end RamanujanPetersson.Lisse2D

end

end


