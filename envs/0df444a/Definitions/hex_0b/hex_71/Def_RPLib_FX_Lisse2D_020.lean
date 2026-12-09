-- Prove2me | Definitions.hex_0b.hex_71.Def_RPLib_FX_Lisse2D_020
-- name    : RPLib_FX_Lisse2D_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:54:10.756519+00:00
-- url     : https://prove2.me/theorems/0b712dca-1649-59f8-8250-6a4dbe3cd898
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 020
-- statement:
--   File 020 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
--   * `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
--   * `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
--   * `S4.Def_RP_CoreA_Tate`: S4-CoreA part S2b: the Tate module coordinates and the matrix of an endomorphism
--   * `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
--   * `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
--   * `S4.Def_RP_JacSymA_C`: S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)
--   * `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
--   * `S4.Def_RP_JacLaw_Nu`: S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
--   * `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
--   * `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
--   * `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
--   * `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
--   * `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
--   * `S4.Def_RP_JacAlg_Defs`: Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)
--   * `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
--   * `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
--   * `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
--   * `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
--   * `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
--   * `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
--   * `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
--   * `S4.Def_RP_IntersectB_Ass`: S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)
--   * `S4.Def_RP_IntersectB_Add`: S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)
--   * `S4.Def_RP_IntersectB_Pen3`: S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function
--   * `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
--   * `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
--   * `S4.Def_RP_IntersectC_Rank`: S4-IntersectC, file Rank: ranks multiply in a finite flat tower over a field (L35 core)
--   * `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_Sep`: S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity
--   * `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
--   * `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
--   * `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
--   * `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
--   * `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
--   * `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
--   * `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
--   * `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
--   * `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
--   * `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
--   * `S4.Def_RP_Swan_GlobE`: S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations
--   * `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
--   * `S4.Def_RP_GOS_B_Cot3`: S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula
--   * `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
--   * `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--   * `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
--   * `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
--   * `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
--   * `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
--   * `S4.Def_RP_Lefschetz_PDiv2`: S4-Lefschetz, L6e (2): transport of Dedekind models and valuations along field isomorphisms
--   * `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
--   * `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
--   * `S4.Def_RP_GOS_B_Mob`: S4-GOS-B, part Mob: a class function on cyclic subgroups is determined by its subgroup sums
--   * `S4.Def_RP_GOS_C_LIFTa`: S4-GOS-C, part LIFTa: permutation modules and reduction maps for lifting projective modules
--   * `S4.Def_RP_GOS_C_B1b`: S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements
--   * `S4.Def_RP_EtOrth_LConst`: S4-EtOrth, part 7: `L_psi` of a constant on `A^1_K`
--   * `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_2d.hex_69.Def_RPLib_FX_EtPBCC3_039
import Definitions.hex_9f.hex_c4.Def_RPLib_FX_Lisse2D_017
import Definitions.hex_0a.hex_3f.Def_RPLib_FX_Lisse2D_018
import Definitions.hex_b9.hex_3e.Def_RPLib_FX_Lisse2D_019

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 020

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
* `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
* `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
* `S4.Def_RP_CoreA_Tate`: S4-CoreA part S2b: the Tate module coordinates and the matrix of an endomorphism
* `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
* `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
* `S4.Def_RP_JacSymA_C`: S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)
* `S4.Def_RP_JacLaw_Diag`: S4-JacLaw, file O4a: diagonalising a finite commutative algebra by one element
* `S4.Def_RP_JacLaw_Nu`: S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
* `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
* `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
* `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
* `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
* `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
* `S4.Def_RP_JacAlg_Defs`: Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)
* `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
* `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
* `S4.Def_RP_JacFrob_Sig`: S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
* `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `S4.Def_RP_IsogDegA_FF`: S4-IsogDegA, file FF: the function-field map of a dominant morphism and the degree (O2, O5)
* `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
* `S4.Def_RP_IntersectB_Sym`: S4-IntersectB, file Sym: symmetry and translation invariance of `inum` (L33, part 1)
* `S4.Def_RP_IntersectB_Ass`: S4-IntersectB, file Ass: associated points of an ideal sheaf (L33, part 4)
* `S4.Def_RP_IntersectB_Add`: S4-IntersectB, file Add: additivity of `inum` in the first slot (L33, B3)
* `S4.Def_RP_IntersectB_Pen3`: S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function
* `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
* `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
* `S4.Def_RP_IntersectC_Rank`: S4-IntersectC, file Rank: ranks multiply in a finite flat tower over a field (L35 core)
* `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_Sep`: S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity
* `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
* `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
* `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
* `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
* `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
* `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
* `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
* `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
* `S4.Def_RP_TameInertia_Unr`: Tame inertia, part Unr: the unit-derivative criterion (S4-PD item (2), T5)
* `S4.Def_RP_Swan_GlobE`: S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations
* `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
* `S4.Def_RP_GOS_B_Cot3`: S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula
* `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
* `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
* `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
* `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
* `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
* `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
* `S4.Def_RP_Lefschetz_PDiv2`: S4-Lefschetz, L6e (2): transport of Dedekind models and valuations along field isomorphisms
* `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
* `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
* `S4.Def_RP_GOS_B_Mob`: S4-GOS-B, part Mob: a class function on cyclic subgroups is determined by its subgroup sums
* `S4.Def_RP_GOS_C_LIFTa`: S4-GOS-C, part LIFTa: permutation modules and reduction maps for lifting projective modules
* `S4.Def_RP_GOS_C_B1b`: S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements
* `S4.Def_RP_EtOrth_LConst`: S4-EtOrth, part 7: `L_psi` of a constant on `A^1_K`
* `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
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

variable (R0 : Type) [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0] [Algebra R0 K]
  [IsFractionRing R0 K] [Algebra R0 L] [IsScalarTower R0 K L]

/-- Over any integrally closed `R0` with fraction field `K`, the chart is Galois with group `C.G`. -/
theorem isGaloisGroup_chart :
    letI := C.chartAction K L R0
    IsGaloisGroup C.G R0 (integralClosure R0 L) := by
  haveI := C.isGaloisGroup_frac K L
  haveI := C.smulCommClass_chart K L R0
  haveI := C.finiteDimensional_frac K L
  haveI : IsFractionRing (integralClosure R0 L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K L
  exact IsGaloisGroup.of_isFractionRing C.G R0 (integralClosure R0 L) K L

/-- The inertia group of the chart at a prime `P` (nontrivial exactly at ramified boundary places). -/
noncomputable def chartInertia (P : Ideal (integralClosure R0 L)) : Subgroup C.G :=
  letI := C.chartAction K L R0
  P.inertia C.G

end Charts

/-! ### The two charts of a base curve inside `𝔸¹`: finite (`Fq[X]`) and infinity (`O_∞`) -/

section CurveCharts

open Polynomial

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

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-! ## Frobenius operators -/

section Frob

variable [IsTopologicalGroup G] [hΓ : Γ.Normal]

/-- Frobenius on `H¹`. -/
noncomputable def frobH1 (ψ : G) : H1 ρ Γ →ₗ[k] H1 ρ Γ :=
  Submodule.mapQ _ _ ((twist ρ Γ ψ).restrict (fun c hc => twist_mem_Z1 ρ Γ ψ hc))
    (fun c hc => twist_mem_B1 ρ Γ ψ hc)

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

end Classes

section Frob

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] {N : ℕ} [NeZero N] {Γ : Subgroup (E ≃ₐ[K] E)} [hΓ : Γ.Normal]

theorem frobH1_mk (ψ : E ≃ₐ[K] E) (c : Z1 (triv K E N) Γ) :
    frobH1 (triv K E N) Γ ψ (H1.mk (triv K E N) Γ c) =
      H1.mk (triv K E N) Γ ⟨twist (triv K E N) Γ ψ c, twist_mem_Z1 _ Γ ψ c.2⟩ :=
  rfl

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

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

instance pi1geo_normal : (pi1geo A K q).Normal where
  conj_mem σ hσ τ := by
    refine (mem_pi1geo A K q _).2 fun x hx => ?_
    have h1 : σ (τ.symm x) = τ.symm x := hσ _ (hx.map τ.symm)
    show τ (σ (τ.symm x)) = x
    rw [h1, AlgEquiv.apply_symm_apply]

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

-- ===== S4.Def_RP_Kummer_Const =====
section

/-!
# S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory

`K` of characteristic `p`, `q = p ^ e` (`e > 0`), `A` any ring with `K = Frac`-like algebra `A → K` (no hypothesis on
`A` is needed: constant extensions are unramified over every `A`).

* `constLevel K p k = K(roots of X^(p^k) - X)` is a finite Galois subextension of `K̄/K` with trivial inertia at every
  prime of the integral closure of `A` (`constLevel_mem_unramSet`): an inertia element `σ` moves a root `s` to a root,
  `σ s - s` is again a root (Frobenius is additive), hence `0` or a unit, and it lies in the prime;
* `mem_maxUnram_of_isConst`: every constant of `K̄` lies in `K_U = maxUnram A K`;
* `exists_zeta`: for `N` prime to `p` there is a primitive `N`-th root of unity `ζ ∈ K_U` which is a constant;
  `zeta_fixed`: `π₁^geo` fixes it; `frobLift_zeta`: an arithmetic Frobenius lift sends `ζ ↦ ζ ^ q`;
* `curveKummerEquiv`: `H¹(U ⊗ 𝔽̄, ZMod N) ≃ rad / (π₁^geo-fixed units)`, and `geomFrobH1_kclass`:
  `F [kchar α] = q • [kchar (φ⁻¹ α)]` for the GEOMETRIC Frobenius of `Def_RP_CurveCoh_Curve` (review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

section Level

end Level

section Zeta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {e : ℕ} (N : ℕ) [NeZero N]

variable {A K p N}

theorem zeta_fixed {ζ : maxUnram A K} (hc : IsConst (p ^ e) ζ) : ∀ σ ∈ pi1geo A K (p ^ e), σ ζ = ζ :=
  fun σ hσ => (mem_pi1geo A K _ σ).1 hσ ζ hc

end Zeta

section Curve

end Curve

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

theorem degD_sub (D E : ι →₀ ℤ) : d.degD (D - E) = d.degD D - d.degD E := by
  rw [sub_eq_add_neg, degD_add, degD_neg, sub_eq_add_neg]

theorem degD_nsmul (n : ℕ) (D : ι →₀ ℤ) : d.degD (n • D) = n * d.degD D := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, degD_add, ih]; push_cast; ring

/-! #### Balls, adeles and Riemann-Roch spaces -/

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

end Data

end RamanujanPetersson.RR


end

-- ===== S3.SB_Core =====
section

/-!
# Stepanov-Bombieri, abstract core (twisted form)

For abstract Riemann-Roch data `d : Data Fq F ι` (RR_A/RR_B), a ring endomorphism `τ` of `F`
moving the valuations along a permutation `π` of the places, a place `P0` with `deg P0 = ℓ(0)`
(rational over the constant field) and `Q0 = p ^ k` (`p` the characteristic of `F`): every
finite set `T` of places such that `τ f ≡ f ^ (Q0 ^ 2)` at `P` for every `P`-integral `f` satisfies
`Q0 * Σ_{P ∈ T, P ≠ P0} deg P ≤ ℓ(0) * (Q0 (Q0 - 1) + Q0 ^ 2 B)`
as soon as `ℓ(0) B ≥ ℓ(0) Q0 + 2g` and `(g + ℓ(0)) ^ 2 < ℓ(0) ^ 2 Q0`.

Proof (Bombieri): `f_a` (`a ∈ S`) elements of `L((Q0-1) P0)` with pairwise distinct pole orders
`a < Q0` at `P0`; the additive map `g ↦ Σ f_a ^ Q0 τ(g_a)` from `L(B P0) ^ S` to
`L(Q0 (Q0-1) P0 + B π(P0))` has a nonzero kernel element (counting); then
`H = Σ f_a ^ Q0 g_a ^ (Q0 ^ 2) = (Σ f_a g_a ^ Q0) ^ Q0` is nonzero (distinct valuations at `P0`),
has its poles at `P0` only and vanishes to order `≥ Q0` on `T`; `deg div H = 0` gives the bound.
No linearity of `τ` over `Fq` is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.ZetaSB

open RR

/-! ### Arithmetic in `ℤᵐ⁰` and `ℤ` -/

/-! ### Divisor helpers -/

section Core

variable {Fq F ι : Type*} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F]

theorem degD_sum_single (d : Data Fq F ι) (s : Finset ι) (c : ℤ) :
    d.degD (∑ P ∈ s, Finsupp.single P c) = c * ∑ P ∈ s, (d.deg P : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Data.degD]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, d.degD_add, ih, d.degD_single]; ring

/-! ### Elements with distinct pole orders at `P0` -/

/-! ### The twisted Stepanov-Bombieri bound -/

end Core

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

end Valuation

section NoPoles

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- A polynomial in `x` that is regular at `x = ∞` is a constant. -/
theorem mem_range_of_mem_Oinf {p : Fq[X]} (h : algebraMap Fq[X] (RatFunc Fq) p ∈ Oinf Fq) :
    algebraMap Fq[X] (RatFunc Fq) p ∈ Set.range (algebraMap Fq (RatFunc Fq)) := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  have hne : algebraMap Fq[X] (RatFunc Fq) p ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))]
  have h2 := (mem_Oinf_iff' Fq hne).mp h
  rw [RatFunc.intDegree_polynomial] at h2
  have hdeg : p.natDegree = 0 := by omega
  refine ⟨p.coeff 0, ?_⟩
  rw [IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq), Polynomial.algebraMap_eq,
    ← eq_C_of_natDegree_eq_zero hdeg]

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.Places

end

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

/-- **Abstract zeta lemma.** -/
theorem powerSum_of_newton (a b : ℕ → ℂ) (Q : ℂ) (K : ℕ) (hK : 1 ≤ K) (ha0 : a 0 = 1)
    (hnewt : ∀ k : ℕ, ((k : ℂ) + 1) * a (k + 1) = ∑ j ∈ Finset.range (k + 1), b (j + 1) * a (k - j))
    (hrec : ∀ k : ℕ, K ≤ k + 2 → a (k + 2) + Q * a k = (1 + Q) * a (k + 1))
    (h1 : K ≤ 1 → a 1 = (1 + Q) * a 0) :
    ∃ c : Multiset ℂ, Multiset.card c ≤ K - 1 ∧
      ∀ k : ℕ, b (k + 1) = 1 + Q ^ (k + 1) - (c.map (· ^ (k + 1))).sum := by
  obtain ⟨Z, hZ⟩ : ∃ Z : PowerSeries ℂ, Z = PowerSeries.mk a := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries ℂ, G = PowerSeries.mk fun i => b (i + 1) := ⟨_, rfl⟩
  have hdZ : derivative ℂ Z = G * Z := by
    ext n
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hZ, coeff_mk]
    simp only [hG, coeff_mk]
    linear_combination hnewt n
  obtain ⟨W, hW⟩ : ∃ W : PowerSeries ℂ, W = (1 - C Q * X) * Z := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : PowerSeries ℂ, P = (1 - C 1 * X) * W := ⟨_, rfl⟩
  have hWc : ∀ n, coeff (n + 1) W = a (n + 1) - Q * a n := by
    intro n
    rw [hW, coeff_succ_one_sub_mul, hZ, coeff_mk, coeff_mk]
  have hW0 : coeff 0 W = a 0 := by rw [hW, coeff_zero_one_sub_mul, hZ, coeff_mk]
  have hP0 : coeff 0 P = 1 := by rw [hPdef, coeff_zero_one_sub_mul, hW0, ha0]
  have hPv : ∀ n, K ≤ n → coeff n P = 0 := by
    intro n hn
    rcases n with _ | _ | k
    · omega
    · rw [hPdef, coeff_succ_one_sub_mul, hWc, hW0, h1 hn]
      ring
    · have h : a (k + 1 + 1) + Q * a k = (1 + Q) * a (k + 1) := hrec k hn
      rw [hPdef, coeff_succ_one_sub_mul, hWc, hWc]
      linear_combination h
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  set p := trunc (K' + 1) P with hpdef
  have hp : (p : PowerSeries ℂ) = P := by
    ext n
    rw [Polynomial.coeff_coe, hpdef, coeff_trunc]
    split_ifs with h
    · rfl
    · exact (hPv n (by omega)).symm
  have hpc0 : p.coeff 0 = 1 := by rw [hpdef, coeff_trunc, if_pos (Nat.succ_pos K'), hP0]
  obtain ⟨c, hcard, hpc⟩ := exists_factor p hpc0
  refine ⟨c, ?_, ?_⟩
  · rw [hcard, Nat.add_sub_cancel]
    exact Nat.lt_succ_iff.mp (natDegree_trunc_lt P K')
  have hPc : P = (c.map fun r => 1 - C r * X).prod := by
    rw [← hp, hpc, coe_prod_one_sub]
  have h2 : P = ((1 ::ₘ {Q} : Multiset ℂ).map fun r => 1 - C r * X).prod * Z := by
    rw [hPdef, hW, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, mul_assoc]
  have hne : P ≠ 0 := by
    intro h
    rw [h, map_zero] at hP0
    exact zero_ne_one hP0
  have hd1 : derivative ℂ P = -(P * psumSeries c) := by rw [hPc, deriv_prod]
  have hd2 : derivative ℂ P = P * (G - psumSeries (1 ::ₘ {Q})) := by
    rw [h2, Derivation.leibniz, hdZ, deriv_prod, smul_eq_mul, smul_eq_mul]
    ring
  have hGeq : G - psumSeries (1 ::ₘ {Q}) = -psumSeries c := by
    apply mul_left_cancel₀ hne
    rw [← hd2, hd1]
    ring
  intro k
  have hk := congrArg (coeff k) hGeq
  rw [map_sub, map_neg, hG, coeff_mk] at hk
  simp only [psumSeries, coeff_mk, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, one_pow] at hk
  linear_combination hk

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

/-! ### (a) Vanishing -/

/-- Two exponential polynomials with equal values for all `m ≥ 1` have equal coefficients at
all nonzero bases. -/
theorem expSum_coeff_eq_of_eq (s : Finset ℂ) (a b : ℂ → ℂ)
    (h : ∀ m : ℕ, 1 ≤ m → ∑ z ∈ s, a z * z ^ m = ∑ z ∈ s, b z * z ^ m) :
    ∀ z ∈ s, z ≠ 0 → a z = b z := by
  intro z hz hz0
  have : a z - b z = 0 := expSum_coeff_eq_zero_of_ne_zero s (fun z => a z - b z)
    (fun m hm => by simp only [sub_mul, Finset.sum_sub_distrib, h m hm, sub_self]) z hz hz0
  exact sub_eq_zero.1 this

/-! ### (b) Growth -/

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

/-- **(c)** Signed integer-multiplicity form (S4_DESIGN.md §6 (III)): if the power sums satisfy
`N(m) = H1(m) - H2(m) + ∑_{z ∈ s} e z * z ^ m` for all `m ≥ 1`, then
`n(λ) - e(λ) = h1(λ) - h2(λ)` for every `λ ≠ 0` (with `e(λ) = 0` off `s`). -/
theorem count_sub_eq_of_trace_identity (Nm H1 H2 : Multiset ℂ) (s : Finset ℂ) (e : ℂ → ℤ)
    (h : ∀ m : ℕ, 1 ≤ m → (Nm.map (· ^ m)).sum =
      (H1.map (· ^ m)).sum - (H2.map (· ^ m)).sum + ∑ z ∈ s, (e z : ℂ) * z ^ m) :
    ∀ z : ℂ, z ≠ 0 →
      (Nm.count z : ℤ) - (if z ∈ s then e z else 0) = H1.count z - H2.count z := by
  intro z hz0
  set T : Finset ℂ := (Nm + H1 + H2).toFinset ∪ s with hT
  have hNT : Nm.toFinset ⊆ T := fun x hx => by
    simp only [hT, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢
    tauto
  have hH1T : H1.toFinset ⊆ T := fun x hx => by
    simp only [hT, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢
    tauto
  have hH2T : H2.toFinset ⊆ T := fun x hx => by
    simp only [hT, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢
    tauto
  have hsT : s ⊆ T := Finset.subset_union_right
  have key : ∀ m : ℕ, 1 ≤ m →
      ∑ z ∈ T, (((Nm.count z : ℤ) + H2.count z : ℤ) : ℂ) * z ^ m =
        ∑ z ∈ T, (((H1.count z : ℤ) + (if z ∈ s then e z else 0) : ℤ) : ℂ) * z ^ m := by
    intro m hm
    simp only [Int.cast_add, Int.cast_natCast, add_mul, Finset.sum_add_distrib]
    rw [← powerSum_eq_sum_count_of_subset Nm hNT, ← powerSum_eq_sum_count_of_subset H2 hH2T,
      ← powerSum_eq_sum_count_of_subset H1 hH1T, ← sum_eq_sum_ite_of_subset s T hsT e m, h m hm]
    ring
  by_cases hzT : z ∈ T
  · have := expSum_coeff_eq_of_eq T _ _ key z hzT hz0
    have h' : (Nm.count z : ℤ) + H2.count z = H1.count z + (if z ∈ s then e z else 0) := by
      exact_mod_cast this
    linarith
  · have hzN : z ∉ Nm := fun hz => hzT (hNT (Multiset.mem_toFinset.2 hz))
    have hz1 : z ∉ H1 := fun hz => hzT (hH1T (Multiset.mem_toFinset.2 hz))
    have hz2 : z ∉ H2 := fun hz => hzT (hH2T (Multiset.mem_toFinset.2 hz))
    have hzs : z ∉ s := fun hz => hzT (hsT hz)
    simp [Multiset.count_eq_zero.2 hzN, Multiset.count_eq_zero.2 hz1,
      Multiset.count_eq_zero.2 hz2, hzs]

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

theorem mem_Oinf_div {K : Type*} [Field K] [DecidableEq (RatFunc K)] {p d : K[X]} (hd : d ≠ 0)
    (h : p.natDegree ≤ d.natDegree) :
    algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) d ∈ Oinf K := by
  by_cases hp : p = 0
  · rw [hp, map_zero, zero_div]; exact zero_mem _
  rw [mem_Oinf_iff' K (div_ne_zero (alg_ne_zero hp) (alg_ne_zero hd)), intDegree_div_poly hp hd]
  omega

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

theorem compat_rat_hom (hx : algebraMap F F' (xF Fq F) = xF L F') :
    (algebraMap (RatFunc L) F').comp (ratMap Fq L) = (algebraMap F F').comp (algebraMap (RatFunc Fq) F) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors Fq[X]) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply]
  rw [ratMap_algebraMap, ← IsScalarTower.algebraMap_apply L[X] (RatFunc L) F',
    ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) F, compat_poly hx]

end Compat

section Generic

end Generic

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

/-- `L_n`: the fixed field of the `q ^ n`-Frobenius. -/
noncomputable def Lc (n : ℕ) : IntermediateField Fq Ω :=
  Subalgebra.toIntermediateField (AlgHom.equalizer (frobPow Fq Ω n) (AlgHom.id Fq Ω)) fun x hx => by
    rw [AlgHom.mem_equalizer, frobPow_apply, AlgHom.id_apply] at hx ⊢
    rw [inv_pow, hx]

end Frob

section Ext

section FF

end FF

end Ext

end RamanujanPetersson.PicDescent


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

theorem tensorMap_sum (a : ι → A) :
    tensorMap Fq L F F' A (∑ j, c j ⊗ₜ a j) =
      ∑ j, algebraMap A F (a j) • algebraMap L F' (c j) := by
  rw [map_sum]
  simp only [tensorMap_tmul]

end TensorIso

section Instances

end Instances

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D1 =====
section

/-!
# S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension

Generic setting of C1 (`F'` with an `F`-basis `c'_j = algebraMap L F' (c j)`, `c` an `Fq`-basis of `L`).
* `fieldEquiv : L ⊗[Fq] F ≃ₐ[L] F'`; `gal τ : F' ≃ₐ[F] F'` acts by `τ ⊗ id`; `galHom` is an injective group hom;
  `gal_algebraMap_L : gal τ l' = (τ l)'`.
* `mem_range_of_forall_gal`: the fixed field of all `gal τ` is `F` (Artin, `[F' : F] = [L : Fq] = #Gal(L/Fq)`).
* On a ring `A' ≃ L ⊗ A` (C1 `tensorEquiv`): `galA' τ` with `algebraMap_galA'`, `galA'Hom`, `toA' : A → A'`,
  `exists_toA'_eq` (fixed elements of `A'` come from `A`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace RamanujanPetersson.PicDescent

section Galois

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L] {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F'] {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}

theorem tensorMap_one_tmul (f : F) : tensorMap Fq L F F' F (1 ⊗ₜ f) = algebraMap F F' f := by
  rw [tensorMap_tmul, map_one, Algebra.smul_def, mul_one]
  rfl

theorem tensorMap_tmul_one {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
    (l : L) : tensorMap Fq L F F' A (l ⊗ₜ[Fq] (1 : A)) = algebraMap L F' l := by
  rw [tensorMap_tmul, map_one, one_smul]

section Rings

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (η : U')

/-- `chainIso` is natural in the sheaf. -/
theorem chainIso_natural {G G' : EtSh Λ Y} (φ : G ⟶ G') :
    ((geomPtAt (j' η)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (chainIso j' i Λ G' η).hom =
      (chainIso j' i Λ G η).hom ≫ ((geomPtAt (i η)).stalkF Λ).map φ := by
  have h1 := resTrIso_natural Λ j' η ((push j' Λ).map ((res i Λ).map φ))
  have h1' : ((geomPtAt (j' η)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G'))).inv =
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
        ((geomPtAt η).stalkF Λ).map ((res j' Λ).map ((push j' Λ).map ((res i Λ).map φ))) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have h2 : (res j' Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (resAdj j' Λ).counit.app ((res i Λ).obj G') =
      (resAdj j' Λ).counit.app ((res i Λ).obj G) ≫ (res i Λ).map φ :=
    (resAdj j' Λ).counit.naturality ((res i Λ).map φ)
  have h3 := resTrIso_natural Λ i η φ
  rw [chainIso_hom, chainIso_hom, reassoc_of% h1', ← Functor.map_comp_assoc, h2, Functor.map_comp_assoc, h3]
  simp only [Category.assoc]

end Chain

section Gen

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i] (Λ : Type) [CommRing Λ]

omit [IsDomain A0] [IsDomain A] in
/-- `trIso` is natural in the sheaf. -/
theorem trIso_natural (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt x0).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (trIso A0 A j' i Λ G' η h0 h1).hom =
      (trIso A0 A j' i Λ G η h0 h1).hom ≫ ((geomPtAt x1).stalkF Λ).map φ := by
  subst h0 h1
  exact chainIso_natural j' i Λ η φ

/-- **`genIso` is natural in the sheaf.** -/
theorem genIso_natural [Nonempty U'] {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt (GenBr.genPt A0)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫
        (genIso A0 A j' i Λ G').hom =
      (genIso A0 A j' i Λ G).hom ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ :=
  trIso_natural A0 A j' i Λ _ _ _ φ

end Gen

section BC

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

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

theorem fixingSubgroup_constFieldU (q : ℕ) : (constFieldU A K q).fixingSubgroup = pi1geo A K q := by
  ext σ
  constructor
  · intro hσ
    rw [mem_pi1geo]
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff ..).1 hσ x (IntermediateField.subset_adjoin K _ hx)
  · intro hσ
    exact mem_fixingSubgroup_adjoin' fun x hx => (mem_pi1geo A K q σ).1 hσ x hx

end Fix

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- `resTrIso⁻¹` is natural in the sheaf. -/
theorem resTrIso_inv_natural {U : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U) {F F' : EtSh Λ X}
    (φ : F ⟶ F') :
    ((geomPtAt (g y)).stalkF Λ).map φ ≫ (resTrIso g y Λ F').inv =
      (resTrIso g y Λ F).inv ≫ ((geomPtAt y).stalkF Λ).map ((res g Λ).map φ) := by
  rw [Iso.comp_inv_eq, Category.assoc, resTrIso_natural Λ g y φ, Iso.inv_hom_id_assoc]

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.SpPr

end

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

/-- **V1.** -/
theorem exists_norm_pow_sub_one_eq {l : ℕ} (hl : l.Prime) (hl0 : (l : K) ≠ 0) (hl1 : ‖(l : K)‖ < 1) {β : K}
    (hβ : ∀ N : ℕ, 0 < N → β ^ N ≠ 1) {M : ℕ} (hM : 0 < M) (hM1 : ‖β ^ M - 1‖ < 1) :
    ∃ d0 : ℕ, 0 < d0 ∧ ∃ r : ℝ, 0 < r ∧ (∀ n : ℕ, 0 < n → ‖β ^ (d0 * n) - 1‖ = r * ‖(n : K)‖) ∧
      (∀ N : ℕ, 0 < N → r * ‖(N : K)‖ ≤ ‖β ^ N - 1‖) := by
  obtain ⟨x, hx⟩ : ∃ x, x = β ^ M := ⟨_, rfl⟩
  rw [← hx] at hM1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = max ‖(l : K)‖ ‖x - 1‖ := ⟨_, rfl⟩
  have hρ1 : ρ < 1 := hρ ▸ max_lt hl1 hM1
  have hρ0 : 0 ≤ ρ := hρ ▸ le_max_of_le_left (norm_nonneg _)
  have hrj : ∀ j : ℕ, ‖x ^ (l ^ j) - 1‖ ≤ ρ ^ j * ‖x - 1‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hle : ‖x ^ (l ^ j) - 1‖ ≤ ‖x - 1‖ :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ0 hρ1.le))
      have hlt1 : ‖x ^ (l ^ j) - 1‖ < 1 := lt_of_le_of_lt hle hM1
      calc ‖x ^ (l ^ (j + 1)) - 1‖ = ‖(x ^ (l ^ j)) ^ l - 1‖ := by rw [pow_succ l j, pow_mul]
        _ ≤ ‖x ^ (l ^ j) - 1‖ * max ‖(l : K)‖ ‖x ^ (l ^ j) - 1‖ := norm_pow_sub_one_le_mul_max hlt1 l
        _ ≤ (ρ ^ j * ‖x - 1‖) * ρ :=
            mul_le_mul ih (hρ ▸ max_le_max le_rfl hle) (le_max_of_le_left (norm_nonneg _))
              (mul_nonneg (pow_nonneg hρ0 j) (norm_nonneg _))
        _ = ρ ^ (j + 1) * ‖x - 1‖ := by ring
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hl0) hρ1
  obtain ⟨d0, hd0def⟩ : ∃ d0, d0 = M * l ^ J := ⟨_, rfl⟩
  have hd0 : 0 < d0 := hd0def ▸ Nat.mul_pos hM (pow_pos hl.pos J)
  have hz : β ^ d0 = x ^ (l ^ J) := by rw [hd0def, pow_mul, hx]
  have hzlt : ‖β ^ d0 - 1‖ < ‖(l : K)‖ := by
    rw [hz]
    calc ‖x ^ (l ^ J) - 1‖ ≤ ρ ^ J * ‖x - 1‖ := hrj J
      _ ≤ ρ ^ J := mul_le_of_le_one_right (pow_nonneg hρ0 J) hM1.le
      _ < ‖(l : K)‖ := hJ
  have hzpos : 0 < ‖β ^ d0 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hβ d0 hd0))
  have key : ∀ n : ℕ, 0 < n → ‖(β ^ d0) ^ n - 1‖ = ‖β ^ d0 - 1‖ * ‖(n : K)‖ := by
    intro n hn
    obtain ⟨a, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' l hl.ne_one
    have hn'1 : ‖(n' : K)‖ = 1 := norm_natCast_eq_one_of_not_dvd hl hl1 hn'
    have ha := norm_pow_prime_pow_sub_one hzlt a
    have hlt : ‖(β ^ d0) ^ (l ^ a) - 1‖ < ‖(n' : K)‖ := by
      rw [ha, hn'1]
      calc ‖(l : K)‖ ^ a * ‖β ^ d0 - 1‖ ≤ 1 * ‖β ^ d0 - 1‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hl1.le) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hzlt.trans hl1
    rw [pow_mul, norm_pow_sub_one_eq hlt, ha, hn'1, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hn'1]
    ring
  have hβ1 : ‖β‖ = 1 := by
    have h1 : ‖β ^ M‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (hx ▸ hM1)
    rw [norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').mp h1
  refine ⟨d0, hd0, ‖β ^ d0 - 1‖, hzpos, fun n hn => by rw [pow_mul]; exact key n hn, fun N hN => ?_⟩
  have e1 : (β ^ N) ^ d0 = (β ^ d0) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]
  calc ‖β ^ d0 - 1‖ * ‖(N : K)‖ = ‖(β ^ N) ^ d0 - 1‖ := by rw [e1, key N hN]
    _ ≤ ‖β ^ N - 1‖ := norm_pow_sub_one_le (by rw [norm_pow, hβ1, one_pow]) d0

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

section Stable

variable {l k0 : ℕ}
  (hk0 : ∀ j : ℕ, ∀ y : A, l • y = 0 → (∃ a, l ^ k0 • a = y) → ∃ b, l ^ (k0 + j) • b = y)
include hk0

variable (htors : ∀ x : A, ∃ k, l ^ k • x = 0)
include htors

/-- `A[l] ⊆ D` forces `D = A`. -/
theorem mem_of_torsion_le (hsub : ∀ x : A, l • x = 0 → x ∈ (smulHom A (l ^ k0)).range) (x : A) :
    x ∈ (smulHom A (l ^ k0)).range := by
  obtain ⟨m, hm⟩ := htors x
  induction m generalizing x with
  | zero =>
    rw [pow_zero, one_smul] at hm
    rw [hm]; exact AddSubgroup.zero_mem _
  | succ m ih =>
    have h1 : l • (l ^ m • x) = 0 := by rw [smul_smul, ← pow_succ']; exact hm
    obtain ⟨z, hz, hzx⟩ := divisible hk0 htors m (l ^ m • x) (hsub _ h1)
    have hxz := ih (x - z) (by rw [smul_sub, hzx, sub_self])
    have hx : x = (x - z) + z := (sub_add_cancel x z).symm
    rw [hx]
    exact AddSubgroup.add_mem _ hxz hz

end Stable

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Tate =====
section

/-!
# S4-CoreA part S2b: the Tate module coordinates and the matrix of an endomorphism

With `tateBasis` from S2a, `tateMap N : (Fin s → ZMod (l^N)) →+ G` is injective with range `G[l^N]`.
Every additive endomorphism `φ` of `G` has a unique matrix `M` over `ℤ_[l]` with
`φ (tateMap N c) = tateMap N (M.map (toZModPow N) *ᵥ c)` for all `N` (`IsTateMat`); this is compatible with
`1`, products, differences and powers.
-/

set_option autoImplicit false

open scoped Matrix

namespace RamanujanPetersson.CoreA

variable {G : Type*} [AddCommGroup G] {l : ℕ}

section Tate

variable (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G) (hb1 : ∀ i, l • b1 i = 0)

/-- Coordinates at level `N`: `c ↦ ∑ c i • tateBasis N i`. -/
noncomputable def tateMap (N : ℕ) : (Fin s → ZMod (l ^ N)) →+ G :=
  ∑ i, (ZMod.lift (l ^ N) ⟨zmultiplesHom G (tateBasis hdiv b1 N i), by
      rw [zmultiplesHom_apply, natCast_zsmul, tateBasis_pow_smul_self hdiv b1 hb1 N i]⟩).comp
    (Pi.evalAddMonoidHom (fun _ : Fin s => ZMod (l ^ N)) i)

theorem tateMap_intCast (N : ℕ) (c : Fin s → ℤ) :
    tateMap hdiv b1 hb1 N (fun i => (c i : ZMod (l ^ N))) = ∑ i, c i • tateBasis hdiv b1 N i := by
  simp [tateMap, AddMonoidHom.finsetSum_apply]

theorem tateMap_smul_eq_zero (N : ℕ) (cb : Fin s → ZMod (l ^ N)) : l ^ N • tateMap hdiv b1 hb1 N cb = 0 := by
  obtain ⟨c, rfl⟩ := exists_intCast cb
  rw [tateMap_intCast, Finset.smul_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [smul_comm, tateBasis_pow_smul_self hdiv b1 hb1, smul_zero]

variable (h1inj : ∀ d : Fin s → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i)
  (h1span : ∀ x : G, l • x = 0 → ∃ d : Fin s → ℤ, ∑ i, d i • b1 i = x)

include h1inj in
theorem tateMap_injective (N : ℕ) : Function.Injective (tateMap hdiv b1 hb1 N) := by
  refine (injective_iff_map_eq_zero _).mpr (fun cb hcb => ?_)
  obtain ⟨c, rfl⟩ := exists_intCast cb
  rw [tateMap_intCast] at hcb
  funext i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_of_sum_tateBasis_eq_zero hdiv b1 hb1 h1inj N c hcb i)

include h1span in
theorem exists_tateMap_eq (N : ℕ) (x : G) (hx : l ^ N • x = 0) : ∃ cb, tateMap hdiv b1 hb1 N cb = x := by
  obtain ⟨c, hc⟩ := exists_sum_tateBasis_eq hdiv b1 hb1 h1span N x hx
  exact ⟨fun i => (c i : ZMod (l ^ N)), by rw [tateMap_intCast, hc]⟩

variable [Fact l.Prime]

/-- `M` is the matrix of `φ` on the Tate module. -/
def IsTateMat (φ : AddMonoid.End G) (M : Matrix (Fin s) (Fin s) ℤ_[l]) : Prop :=
  ∀ N (cb : Fin s → ZMod (l ^ N)),
    φ (tateMap hdiv b1 hb1 N cb) = tateMap hdiv b1 hb1 N (M.map (PadicInt.toZModPow N) *ᵥ cb)

include h1inj h1span in
theorem exists_isTateMat (φ : AddMonoid.End G) :
    ∃ M : Matrix (Fin s) (Fin s) ℤ_[l], IsTateMat hdiv b1 hb1 φ M := by
  have hφ : ∀ N j, l ^ N • φ (tateBasis hdiv b1 N j) = 0 := fun N j => by
    rw [← map_nsmul, tateBasis_pow_smul_self hdiv b1 hb1, map_zero]
  choose col hcol using fun N j => exists_sum_tateBasis_eq hdiv b1 hb1 h1span N _ (hφ N j)
  have hcompat : ∀ i j N, ((l ^ N : ℕ) : ℤ) ∣ col (N + 1) j i - col N j i := by
    intro i j N
    have h0 : ∑ i, (col (N + 1) j i - col N j i) • tateBasis hdiv b1 N i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← smul_sum_tateBasis_succ hdiv b1 hb1 N (col (N + 1) j), hcol (N + 1) j, hcol N j, ← map_nsmul,
        tateBasis_succ hdiv b1 hb1, sub_self]
    exact dvd_of_sum_tateBasis_eq_zero hdiv b1 hb1 h1inj N _ h0 i
  choose M hM using fun i j => exists_padicInt_compat (l := l) (fun N => col N j i) (hcompat i j)
  refine ⟨Matrix.of M, fun N cb => ?_⟩
  obtain ⟨c, rfl⟩ := exists_intCast cb
  have hv : (Matrix.of M).map (PadicInt.toZModPow N) *ᵥ (fun j => (c j : ZMod (l ^ N))) =
      fun i => ((∑ j, col N j i * c j : ℤ) : ZMod (l ^ N)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, hM]
  rw [hv, tateMap_intCast, tateMap_intCast, map_sum]
  simp only [map_zsmul, ← hcol N, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [mul_comm]))

theorem isTateMat_one : IsTateMat hdiv b1 hb1 (1 : AddMonoid.End G) (1 : Matrix (Fin s) (Fin s) ℤ_[l]) := by
  intro N cb
  have e : (1 : Matrix (Fin s) (Fin s) ℤ_[l]).map (PadicInt.toZModPow N) = 1 :=
    (PadicInt.toZModPow (p := l) N).mapMatrix.map_one
  rw [e, Matrix.one_mulVec]
  rfl

theorem IsTateMat.mul {φ χ : AddMonoid.End G} {M M' : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ M) (h' : IsTateMat hdiv b1 hb1 χ M') :
    IsTateMat hdiv b1 hb1 (φ * χ) (M * M') := by
  intro N cb
  show φ (χ _) = _
  rw [h', h, Matrix.mulVec_mulVec, Matrix.map_mul]

theorem IsTateMat.sub {φ χ : AddMonoid.End G} {M M' : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ M) (h' : IsTateMat hdiv b1 hb1 χ M') :
    IsTateMat hdiv b1 hb1 (φ - χ) (M - M') := by
  intro N cb
  have e : (M - M').map (PadicInt.toZModPow N) = M.map (PadicInt.toZModPow N) - M'.map (PadicInt.toZModPow N) :=
    (PadicInt.toZModPow (p := l) N).mapMatrix.map_sub M M'
  show φ _ - χ _ = _
  rw [h, h', e, Matrix.sub_mulVec, map_sub]

end Tate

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

theorem endD_fix_iff (pi : A →+ A) (n m : ℕ) (x : (smulHom A n).range) :
    (1 - endD pi n ^ m) x = 0 ↔ pi^[m] (x : A) = x := by
  show x - (endD pi n ^ m) x = 0 ↔ pi^[m] (x : A) = x
  rw [sub_eq_zero, eq_comm, Subtype.ext_iff, endD_pow_apply]

/-- Fixed points on `D` are fixed points on `A`. -/
def fixVal (pi : A →+ A) (n m : ℕ) (x : {y : (smulHom A n).range // (1 - endD pi n ^ m) y = 0}) :
    {y : A // pi^[m] y = y} :=
  ⟨x.1, (endD_fix_iff pi n m x.1).mp x.2⟩

/-- `x ↦ n • x` from fixed points on `A` to fixed points on `n • A`. -/
def fixSmul (pi : A →+ A) (n m : ℕ) (x : {y : A // pi^[m] y = y}) :
    {y : (smulHom A n).range // (1 - endD pi n ^ m) y = 0} :=
  ⟨⟨n • x.1, mem_range_smulHom.mpr ⟨x.1, rfl⟩⟩, (endD_fix_iff pi n m _).mpr (by
    show pi^[m] (n • x.1) = n • x.1
    rw [iterate_nsmul, x.2])⟩

section Mat

end Mat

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

section Top

variable {l k0 : ℕ}
  (hk0 : ∀ j : ℕ, ∀ y : A, l • y = 0 → (∃ a, l ^ k0 • a = y) → ∃ b, l ^ (k0 + j) • b = y)
  (htors : ∀ x : A, ∃ k, l ^ k • x = 0)
include hk0 htors

theorem divD : ∀ y : (smulHom A (l ^ k0)).range, ∃ z, l • z = y := by
  intro y
  obtain ⟨z, hz, hzy⟩ := divisible hk0 htors 1 y y.2
  exact ⟨⟨z, hz⟩, Subtype.ext (by rw [AddSubgroup.coe_nsmul, ← hzy, pow_one])⟩

/-- `Phi = 0` (that is, `D = A`) iff `A` is `l`-divisible. -/
theorem range_eq_top_iff_divisible : (smulHom A (l ^ k0)).range = ⊤ ↔ ∀ y : A, ∃ z, l • z = y := by
  constructor
  · intro htop y
    obtain ⟨z, -, hz⟩ := divisible hk0 htors 1 y (by rw [htop]; exact AddSubgroup.mem_top y)
    exact ⟨z, by rw [← hz, pow_one]⟩
  · intro hd
    have hpow : ∀ k (y : A), ∃ z, l ^ k • z = y := by
      intro k
      induction k with
      | zero => exact fun y => ⟨y, by rw [pow_zero, one_smul]⟩
      | succ k ih =>
        intro y
        obtain ⟨z, hz⟩ := hd y
        obtain ⟨w, hw⟩ := ih z
        exact ⟨w, by rw [pow_succ', mul_smul, hw, hz]⟩
    exact (AddSubgroup.eq_top_iff' _).mpr fun x => mem_range_smulHom.mpr (hpow k0 x)

end Top

end RamanujanPetersson.CoreA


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

theorem ratHom_algebraMap (hh : Transcendental K h) (p : K[X]) :
    ratHom K hh (algebraMap K[X] (RatFunc K) p) = aeval h p := by
  have e := RatFunc.liftAlgHom_apply_div (aeval h) (le_comap_aeval K hh) p 1
  simp only [map_one, div_one] at e
  exact e

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_IsogDegA_Fib1 =====
section

/-!
# S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.IsogDegA

section FinDim

end FinDim

section Fibre

variable (k : Type*) [Field k]
variable {R : Type*} (B : Type*) [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

variable {k B}

/-- Two points of the fibre agreeing at `β` agree, provided every generator of `B` over `R` has a
`q`-power that is (up to a unit at `χ`) a polynomial in `β`. -/
theorem fiber_ext {χ : R →ₐ[k] k} (s : Set B) (hs : Submodule.span R s = ⊤) (β : B)
    (q : ℕ) [ExpChar k q]
    (hgen : ∀ b ∈ s, ∃ n : ℕ, ∃ c : R, ∃ h : R[X],
      χ c ≠ 0 ∧ algebraMap R B c * b ^ q ^ n = aeval β h)
    (ψ₁ ψ₂ : fiber k B χ) (hβ : ψ₁.1 β = ψ₂.1 β) : ψ₁ = ψ₂ := by
  have hgen' : ∀ b ∈ s, ψ₁.1 b = ψ₂.1 b := by
    intro b hb
    obtain ⟨n, c, h, hc, hbh⟩ := hgen b hb
    have e1 := congrArg ψ₁.1 hbh
    have e2 := congrArg ψ₂.1 hbh
    rw [map_mul, map_pow, fiber_apply_algebraMap, fiber_aeval] at e1 e2
    rw [hβ] at e1
    have h3 : ψ₁.1 b ^ q ^ n = ψ₂.1 b ^ q ^ n := mul_left_cancel₀ hc (e1.trans e2.symm)
    apply iterateFrobenius_inj k q n
    simpa [iterateFrobenius_def] using h3
  apply Subtype.ext
  apply AlgHom.ext
  intro x
  have hx : x ∈ Submodule.span R s := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact hgen' y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul r y _ hy =>
    rw [Algebra.smul_def, map_mul, map_mul, fiber_apply_algebraMap, fiber_apply_algebraMap, hy]

end Fibre

end RamanujanPetersson.IsogDegA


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

theorem ptMaxEquiv_asIdeal [IsAlgClosed k] [Algebra.FiniteType k B] (φ : B →ₐ[k] k) :
    (ptMaxEquiv φ).asIdeal = RingHom.ker φ := rfl

/-- For a Dedekind domain `B` of finite type over algebraically closed `k` that is not a field (an affine chart of a
smooth curve), `k`-points of `Spec B` are the prime divisors `HeightOneSpectrum B` supported on the chart. -/
noncomputable def ptDivEquiv [IsAlgClosed k] [Algebra.FiniteType k B] [IsDedekindDomain B] (hB : ¬ IsField B) :
    (B →ₐ[k] k) ≃ HeightOneSpectrum B :=
  ptMaxEquiv.trans (HeightOneSpectrum.equivMaximalSpectrum hB).symm

end RamanujanPetersson.JacSym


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
theorem mul_eigen_aux (c : C) (j : ι) :
    c * v j = (eigBasis hlam hv hwv hcard).repr (c * v j) j • v j := by
  set b := eigBasis hlam hv hwv hcard
  have hx : w * (c * v j) = lam j • (c * v j) := by
    rw [mul_left_comm, hwv j, mul_smul_comm]
  have hz : ∀ i, i ≠ j → b.repr (c * v j) i = 0 := by
    intro i hij
    have := repr_mul_w hlam hv hwv hcard (c * v j) i
    rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    have h2 : (lam i - lam j) * b.repr (c * v j) i = 0 := by rw [sub_mul, ← this, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr fun h => hij (hlam h))
  conv_lhs => rw [← b.sum_repr (c * v j)]
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [hz i hij, zero_smul]) (by simp), coe_eigBasis]

end Diag

section Sep

end Sep

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Nu =====
section

/-!
# S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`

For choice data `D : NuData K F d` (`N = d + g`), `D.Rg = Sym^d(B)[1/good]` is the coordinate ring of the basic
open `D(good)`. At a point `x` of it with image `y = yOf x` in `Sym^d`, `A = liftTuple y` are `d` distinct
points, `s = sec y` spans `L(N P∞ - A)` and has `N` simple zeros `zeroFin s ⊇ A`; `ν(A) = Z(s) - A` is the
finset `nuSet x` of `g` points. The norms `N(w)(ν(A)) = ∏_{P ∈ ν(A)} w(P)` are the regular functions
`nrm w = (-1)^g coeff_0 ((Δ_1⁻¹ Δ_{X-w}) /ₘ ∏_{i}(X - w(a_i)))` on `D(good)` (`apply_nrm`), so the morphism
criterion (`liftPts`) gives `nuMap : Sym^g(B) →ₐ D.Rg` with points `nuPt x = ν(A)` (`comp_nuMap`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

/-- Value at a point of `(-1)^#T coeff_0 ((u⁻¹ P) /ₘ M)` when `P = u ∏_Z (X - v)` and `M = ∏_a (X - v)` there. -/
theorem apply_divByMonic_coeff {k R ι : Type*} [Field k] [CommRing R] [Algebra k R] [DecidableEq ι]
    (x : R →ₐ[k] k) (u : Rˣ) (P M : R[X]) (hM : M.Monic) (Z : Finset ι) {n : ℕ} (a : Fin n → ι)
    (ha : Function.Injective a) (haZ : ∀ i, a i ∈ Z) (v : ι → k)
    (hP : P.map x.toRingHom = C (x u) * ∏ φ ∈ Z, (X - C (v φ)))
    (hMx : M.map x.toRingHom = ∏ i, (X - C (v (a i)))) :
    x ((-1) ^ (Z \ Finset.univ.image a).card * ((C (↑u⁻¹ : R) * P) /ₘ M).coeff 0) =
      ∏ φ ∈ Z \ Finset.univ.image a, v φ := by
  have h1 : x.toRingHom ↑u⁻¹ * x u = 1 := by
    change x ↑u⁻¹ * x u = 1
    rw [← map_mul, Units.inv_mul, map_one]
  have hP' : (C (↑u⁻¹ : R) * P).map x.toRingHom = ∏ φ ∈ Z, (X - C (v φ)) := by
    rw [Polynomial.map_mul, Polynomial.map_C, hP, ← mul_assoc, ← C_mul, h1, C_1, one_mul]
  have hc : x (((C (↑u⁻¹ : R) * P) /ₘ M).coeff 0) =
      (((C (↑u⁻¹ : R) * P) /ₘ M).map x.toRingHom).coeff 0 := (Polynomial.coeff_map _ _).symm
  rw [map_mul, map_pow, map_neg, map_one, hc, Polynomial.map_divByMonic _ hM, hP', hMx,
    prod_divByMonic_sdiff Z a ha haZ v]
  exact (prod_eq_sign_coeff_zero _ v).symm

section Nu

namespace NuData

end NuData

end Nu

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

@[reassoc (attr := simp)]
lemma TransData.bwdHom_ι (H : TransData Ω Φ m i π) :
    H.bwdHom ≫ (i ⁻¹ᵁ Ω).ι = trS i Φ ≫ Ω.ι ≫ π := liftO_ι _ _ _

lemma TransData.bwdHom_trR (H : TransData Ω Φ m i π) : H.bwdHom ≫ trR i Ω = trS i Φ := by
  rw [← cancel_mono Ω.ι]
  simp only [Category.assoc, trR_ι, H.bwdHom_ι_assoc, H.bwd_i]

/-- The translation isomorphism `i⁻¹Ω ≅ i⁻¹(range Φ)`. -/
noncomputable def TransData.iso (H : TransData Ω Φ m i π) :
    (i ⁻¹ᵁ Ω).toScheme ≅ (i ⁻¹ᵁ Φ.opensRange).toScheme where
  hom := H.fwdHom
  inv := H.bwdHom
  hom_inv_id := by
    rw [← cancel_mono (i ⁻¹ᵁ Ω).ι, Category.assoc, H.bwdHom_ι, Category.id_comp,
      ← Category.assoc, H.fwdHom_trS, trR_ι_assoc, H.sec, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_mono (i ⁻¹ᵁ Φ.opensRange).ι, Category.assoc, H.fwdHom_ι, Category.id_comp,
      ← Category.assoc, H.bwdHom_trR, ← H.comp, trS_Φ_assoc, H.sec, Category.comp_id]

end Generic

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]

namespace StrictChunk

variable (C : StrictChunk sX)

@[reassoc] lemma m_over : C.m ≫ sX = C.Ω.ι ≫ pullback.fst sX sX ≫ sX := by
  rw [← C.Φ_snd, Category.assoc, ← pullback.condition, C.Φ_fst_assoc]

@[reassoc] lemma m_over' : C.m ≫ sX = C.Ω.ι ≫ pullback.snd sX sX ≫ sX := by
  rw [C.m_over, pullback.condition]

lemma transL (a : X) (ha : IsClosed {a}) :
    TransData C.Ω C.Φ C.m (secL a ha) (pullback.snd sX sX) where
  sec := secL_snd a ha
  comp := C.Φ_snd
  fwd := by
    intro T g t hg
    apply pullback.hom_ext
    · simp only [Category.assoc, C.Φ_fst, secL_fst, C.m_over_assoc]
      simp only [reassoc_of% hg, secL_fst, secL_fst_assoc, pointOfClosedPoint_comp_assoc]
    · simp only [Category.assoc, C.Φ_snd, secL_snd, Category.comp_id]
  bwd := by
    intro T h t hh
    apply pullback.hom_ext
    · simp only [Category.assoc, secL_fst]
      rw [← pullback.condition_assoc, ← C.Φ_fst, ← C.Φ_fst_assoc]
      simp only [reassoc_of% hh, secL_fst, secL_fst_assoc, pointOfClosedPoint_comp_assoc]
    · simp only [Category.assoc, secL_snd, Category.comp_id]

lemma transR (b : X) (hb : IsClosed {b}) :
    TransData C.Ω C.Ψ C.m (secR b hb) (pullback.fst sX sX) where
  sec := secR_fst b hb
  comp := C.Ψ_fst
  fwd := by
    intro T g t hg
    apply pullback.hom_ext
    · simp only [Category.assoc, C.Ψ_fst, secR_fst, Category.comp_id]
    · simp only [Category.assoc, C.Ψ_snd, secR_snd, C.m_over'_assoc]
      simp only [reassoc_of% hg, secR_snd, secR_snd_assoc, pointOfClosedPoint_comp_assoc]
  bwd := by
    intro T h t hh
    apply pullback.hom_ext
    · simp only [Category.assoc, secR_fst, Category.comp_id]
    · simp only [Category.assoc, secR_snd]
      rw [pullback.condition_assoc, ← C.Ψ_snd, ← C.Ψ_snd_assoc]
      simp only [reassoc_of% hh, secR_snd, secR_snd_assoc, pointOfClosedPoint_comp_assoc]

end StrictChunk

namespace StrictChunk

end StrictChunk

end Chunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacLaw_ShrinkA =====
section

/-!
# S4-JacLaw, file O10d-1: tools for shrinking a chunk

* `pair a b`: the `K`-point `(a, b)` of `S ⊗ S`; slices `slL a` (`t ↦ t(a, ·)`), `slR b`.
* Nullstellensatz on a domain: three nonempty basic opens meet (`exists_pt_ne3`).
* `numA e`: a numerator of `e ∈ T[1/ω]` vanishing off `D(ω)`.
* `liftPt`: extend `A → B` to `A[1/ω]` when `ω` vanishes at no point of `B`.
* Base change to `R = S[1/u]`: `jj`, `extW`, `extK`, `extN` and their point lemmas.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Pair

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S]

theorem slL_pt (a b : S →ₐ[K] K) : b.comp (slL a) = pair a b :=
  Algebra.TensorProduct.ext' fun s t => by simp [slL, pair]

theorem slR_pt (a b : S →ₐ[K] K) : a.comp (slR b) = pair a b :=
  Algebra.TensorProduct.ext' fun s t => by simp [slR, pair]

end Pair

section Num

end Num

section Lift

end Lift

section Ext

end Ext

end RamanujanPetersson.JacLaw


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

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable [IsAlgClosed k] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [IrreducibleSpace X]

/-- Two composites of partial `k`-maps agreeing at closed points define the same rational map. -/
lemma comp_eq_comp_of_apply (f g f' g' : X.PartialMap X) [IsDominant f.hom] [IsDominant g.hom]
    [IsDominant f'.hom] [IsDominant g'.hom] [f.IsOver (Spec (.of k))] [g.IsOver (Spec (.of k))]
    [f'.IsOver (Spec (.of k))] [g'.IsOver (Spec (.of k))]
    (h : ∀ x (hx : x ∈ f.domain) (hx' : f.hom ⟨x, hx⟩ ∈ g.domain) (hy : x ∈ f'.domain)
      (hy' : f'.hom ⟨x, hy⟩ ∈ g'.domain), IsClosed {x} →
      g.hom ⟨f.hom ⟨x, hx⟩, hx'⟩ = g'.hom ⟨f'.hom ⟨x, hy⟩, hy'⟩) :
    f.toRationalMap.comp g.toRationalMap = f'.toRationalMap.comp g'.toRationalMap := by
  haveI := comp_isOver (k := k) f g
  haveI := comp_isOver (k := k) f' g'
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.RationalMap.toRationalMap_comp]
  refine toRationalMap_eq_of_apply (k := k) ?_
  intro x h1 h2 hc
  obtain ⟨hx, hx'⟩ := (mem_comp_domain f g).1 h1
  obtain ⟨hy, hy'⟩ := (mem_comp_domain f' g').1 h2
  rw [comp_hom_apply f g ⟨x, h1⟩ hx hx', comp_hom_apply f' g' ⟨x, h2⟩ hy hy']
  exact h x hx hx' hy hy' hc

lemma pi_comp_symm (f : X.PartialIso X) (hf : f.IsOver (X ↘ Spec (.of k)) (X ↘ Spec (.of k))) :
    haveI := pi_isDominant f
    f.toRationalMap.comp f.symm.toRationalMap = Scheme.RationalMap.id X := by
  haveI := pi_isDominant f; haveI := pi_isDominant f.symm
  haveI := pi_isOver f hf; haveI := pi_isOver f.symm hf.symm
  haveI := comp_isOver (k := k) f.toPartialMap f.symm.toPartialMap
  rw [Scheme.RationalMap.toRationalMap_comp]
  refine toRationalMap_eq_of_apply (k := k) ?_
  intro x h1 h2 _
  obtain ⟨hx, hx'⟩ := (mem_comp_domain _ _).1 h1
  rw [comp_hom_apply _ _ ⟨x, h1⟩ hx hx', id_hom_apply]
  have h := congrArg (fun φ => (φ ⟨x, hx⟩ : f.source.toScheme)) f.iso.hom_inv_id
  exact congrArg Subtype.val h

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

variable [X.IsSeparated] [IrreducibleSpace X]

/-- KL for a composite: if `σ` is defined at `x` and `τ` at `σ x`, then `ρ = τ σ` is defined at `x`. -/
lemma rep_comp_apply (σ τ ρ : Bir k X) (e : ρ = τ * σ) (x : X) (hx : x ∈ (rep σ).domain)
    (hx' : (rep σ).hom ⟨x, hx⟩ ∈ (rep τ).domain) :
    ∃ h : x ∈ (rep ρ).domain, (rep ρ).hom ⟨x, h⟩ = (rep τ).hom ⟨(rep σ).hom ⟨x, hx⟩, hx'⟩ := by
  haveI := comp_isOver (k := k) (rep σ) (rep τ)
  have h1 : x ∈ ((rep σ).comp (rep τ)).domain := (mem_comp_domain _ _).2 ⟨hx, hx'⟩
  obtain ⟨h, hv⟩ := rep_of_rep ((rep σ).comp (rep τ)) ρ (by rw [comp_rep_toRationalMap, e]) x h1
  exact ⟨h, hv.trans (comp_hom_apply _ _ ⟨x, h1⟩ hx hx')⟩

lemma rep_eq_one (ρ : Bir k X) (e : ρ = 1) (x : X) :
    ∃ h : x ∈ (rep ρ).domain, (rep ρ).hom ⟨x, h⟩ = x := by
  obtain ⟨h, hv⟩ := rep_of_rep (Scheme.PartialMap.id X) ρ (by rw [e]; rfl) x trivial
  exact ⟨h, hv.trans (id_hom_apply x _)⟩

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_Glue =====
section

/-!
# Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data

`PtGlue k X`: opens `V i j` of `X` (`V i i = ⊤`) and `k`-morphisms `t i j : V i j ⟶ V j i` with the
gluing identities checked at points. `PtGlue.toGlueData` turns it into a `Scheme.GlueData` whose charts are
all `X` (morphism identities follow from `ext_of_apply_eq`, since `X` is reduced, lft and separated over `k`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

namespace PtGlue

variable (D : PtGlue k X)

@[reassoc]
lemma cocycle_fst (i j l : D.J) :
    D.t' i j l ≫ D.t' j l i ≫ D.t' l i j ≫ pullback.fst _ _ = pullback.fst _ _ := by
  haveI := isReduced_of_isOpenImmersion (pullback.fst (D.V i j).ι (D.V i l).ι ≫ (D.V i j).ι)
  refine (cancel_mono (D.V i j).ι).1 ?_
  refine ext_X (pullback.fst _ _ ≫ (D.V i j).ι ≫ X ↘ Spec (.of k)) _ _ ?_ ?_ ?_
  · simp only [Category.assoc, D.t'_over]
  · simp only [Category.assoc]
  · intro p _
    change (pullback.fst (D.V i j).ι (D.V i l).ι (D.t' l i j (D.t' j l i (D.t' i j l p)))).1 =
      (pullback.fst (D.V i j).ι (D.V i l).ι p).1
    have hil : (pullback.fst (D.V i j).ι (D.V i l).ι p).1 ∈ D.V i l := by
      rw [D.P_val]; exact (pullback.snd (D.V i j).ι (D.V i l).ι p).2
    have hii : (pullback.fst (D.V i j).ι (D.V i l).ι p).1 ∈ D.V i i := by
      rw [D.V_self i]; trivial
    have e1 := D.t'_fst_val i j l p
    have e2 := D.t'_fst_val j l i (D.t' i j l p)
    have e3 := D.t'_fst_val l i j (D.t' j l i (D.t' i j l p))
    have c1 := D.t_cocycle_val i j l _ _ hil e1
    have c2 := D.t_cocycle_val i l i ⟨_, hil⟩ _ hii (e2.trans c1)
    exact e3.trans (c2.trans (D.t_self i _))

end PtGlue

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Act =====
section

/-!
# Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`

* `lamT_mul`: for a closed point `q` of `Ω`, `λ_{pr₁ q} λ_{pr₂ q} = λ_{m q}`;
* `act`: glued from the pieces `Ω ⟶ G ×_k X`, `(x, y) ↦ (ι σ x, y)` with value `ι σ (m(x, y))`;
  `PtT (act z) = PtT (pr₁ z) * lamT (pr₂ z)` at closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma isClosed_m (q : C.Ω) (hq : IsClosed {q.1}) : IsClosed {C.m q} :=
  isClosed_singleton_apply (C.Ω.ι ≫ pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫ X ↘ Spec (.of k))
    (X ↘ Spec (.of k)) C.m C.m_over q (C.isClosed_Ω q hq)

end StrictChunk

namespace StrictChunk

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

lemma sv_over (v : X) (hv : IsClosed {v}) :
    C.sv v hv ≫ C.Ω.ι ≫ pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫ X ↘ Spec (.of k) =
      (C.Uv v hv).ι ≫ X ↘ Spec (.of k) := by
  rw [pullback.condition (f := X ↘ Spec (.of k)) (g := X ↘ Spec (.of k)), ← C.Ψ_snd_assoc, trS_Φ_assoc,
    secL_snd_assoc]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Uniq =====
section

/-!
# Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`

* `Y_ext`: `k`-maps from a reduced lft `k`-scheme to a separated lft `k`-scheme agreeing on closed points agree;
* `glueY`: pointwise gluing of `k`-maps into a separated lft `k`-scheme `Y` (the `glueG` of B0 for any target);
* `hom_ext_ι1`: `k`-maps from `G` to a separated lft `k`-scheme are determined on the dense open `ι 1 : X ⟶ G`;
* `iso_ext_ι1`, `eq_id_of_ι1`: an isomorphism out of `G` is unique given its restriction to `X`, and a `k`-endomorphism
  of `G` fixing `X` is the identity ("unique up to unique isomorphism").
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

section GlueY

variable {T Y : Scheme.{u}} [IsReduced T] (sT : T ⟶ Spec (.of k)) [LocallyOfFiniteType sT]
  (sY : Y ⟶ Spec (.of k)) [IsSeparated sY] [LocallyOfFiniteType sY]

variable {J : Type u} (P : J → Scheme.{u}) (j : ∀ i, P i ⟶ T) [∀ i, IsOpenImmersion (j i)]
  (φ : ∀ i, P i ⟶ Y) (hcov : ∀ t, IsClosed {t} → ∃ i, ∃ p : P i, j i p = t)
  (hφ : ∀ i, φ i ≫ sY = j i ≫ sT)
  (hcomp : ∀ i i' (p : P i) (p' : P i'), IsClosed {p} → IsClosed {p'} → j i p = j i' p' → φ i p = φ i' p')

@[reassoc]
lemma glueY_fac (i : J) : j i ≫ glueY sT sY P j φ hcov hφ hcomp = φ i :=
  Scheme.Cover.ι_glueMorphisms (coverOfClosed sT P j hcov) φ _ i

end GlueY

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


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

/-- `tau K c` as an automorphism. -/
noncomputable def tauEquiv (c : K) : RatFunc K ≃ₐ[K] RatFunc K :=
  AlgEquiv.ofBijective (tau K c) ⟨(tau K c).toRingHom.injective, tau_surjective K c⟩

theorem tau_tauEquiv_symm (c : K) (r : RatFunc K) : tau K c ((tauEquiv K c).symm r) = r :=
  (tauEquiv K c).apply_symm_apply r

end Mob

section Syn

variable (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F]
  [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] (c : K)

theorem ratAlg_mobU :
    algebraMap (RatFunc K) F (mobU K c) = JacSym.uc (algebraMap K[X] F X) c := by
  simp only [mobU, JacSym.uc, map_inv₀, map_sub, ratAlg_const, ratAlg_X]

/-- The new structure map on polynomials: `p ↦ p(1/(x - c))`. -/
theorem synAlg_apply (p : K[X]) :
    algebraMap K[X] (SynF K F c) p = synEquiv K F c (aeval (JacSym.uc (algebraMap K[X] F X) c) p) := by
  have : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun a => (ratAlg_const K F a).symm)
  show algebraMap (RatFunc K) F (tau K c (algebraMap K[X] (RatFunc K) p)) =
    aeval (JacSym.uc (algebraMap K[X] F X) c) p
  rw [tau_algebraMap, ← Polynomial.aeval_algebraMap_apply, ratAlg_mobU]

/-- The new coordinate is `x' = 1/(x - c)`. -/
theorem synAlg_X :
    algebraMap K[X] (SynF K F c) X = synEquiv K F c (JacSym.uc (algebraMap K[X] F X) c) := by
  rw [synAlg_apply, aeval_X]

instance [FunctionField K F] : FunctionField K (SynF K F c) := by
  have h1 : (algebraMap (RatFunc K) F).Finite := RingHom.finite_algebraMap.2 inferInstance
  have h2 : ((tau K c).toRingHom : RatFunc K →+* RatFunc K).Finite :=
    RingHom.Finite.of_surjective _ (tau_surjective K c)
  have h : (synMap K F c).Finite := h1.comp h2
  exact RingHom.finite_algebraMap.1 h

instance [Algebra.IsSeparable (RatFunc K) F] : Algebra.IsSeparable (RatFunc K) (SynF K F c) :=
  Algebra.IsSeparable.of_equiv_equiv (tauEquiv K c).symm.toRingEquiv (synEquiv K F c).toRingEquiv
    (RingHom.ext fun r => by
      show algebraMap (RatFunc K) F (tau K c ((tauEquiv K c).symm r)) = algebraMap (RatFunc K) F r
      rw [tau_tauEquiv_symm])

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

/-- The structure map of `SynF K F c` is `K[X] → K[1/(x - c)] ⊆ F`. -/
theorem synAlg_eq :
    (algebraMap K[X] (SynF K F c) : K[X] →+* F) =
      (algebraMap (JacSym.polyA (algebraMap K[X] F X) {c}) F).comp (ucPoly (F := F) c).toRingHom :=
  RingHom.ext fun p => by
    show algebraMap K[X] (SynF K F c) p = ((ucPoly (F := F) c p : JacSym.polyA (algebraMap K[X] F X) {c}) : F)
    rw [synAlg_apply, ucPoly_coe]
    rfl

end RfinSyn

end RamanujanPetersson.JacComplete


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

theorem deg_C_mul (c : ℤ) (F : ℤ[X]) : D.deg (C c * F) = c.natAbs ^ (2 * g) * D.deg F := by
  rw [show (C c : ℤ[X]) = (c : ℤ[X]) from by simpa using C_eq_intCast (R := ℤ) c,
    D.deg_mul, D.deg_intCast]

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

variable {Fq F Ω} in
theorem mem_Fbar_of_mem_kbar {x : Ω} (hx : x ∈ kbar Fq Ω) : x ∈ Fbar Fq F Ω :=
  IntermediateField.subset_adjoin F _ hx

section FF

end FF

end Setup

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_FF =====
section

/-!
# S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`

* `ratK : Fq(x) →+* kbar(x)` and `compatK`: the maps `Fq(x) → kbar(x) → F-bar` and `Fq(x) → F → F-bar` agree.
* `aeval_map_ratK`, `isIntegral_img`, `isSeparable_img`: images of elements of `F` are integral and separable
  over `kbar(x)`.
* `adjoin_bimg_eq_top`: the images of an `Fq(x)`-basis of `F` generate `F-bar` as a `kbar(x)`-algebra.
* instances `functionField_Fbar : FunctionField kbar Fbar` and `isSeparable_Fbar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent

section FF

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

instance isScalarTower_FqFFbar : IsScalarTower Fq F (Fbar Fq F Ω) :=
  IsScalarTower.of_algebraMap_eq fun a => Subtype.ext (IsScalarTower.algebraMap_apply Fq F Ω a)

/-- The ring map `Fq(x) → kbar(x)`. -/
noncomputable def ratK : RatFunc Fq →+* RatFunc (kbar Fq Ω) :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap Fq (kbar Fq Ω)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap Fq (kbar Fq Ω)).injective))

end FF

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Sig =====
section

/-!
# S4-JacFrob, part Sig: `F-bar` as the union of the levels `F_{lev j}`, and the arithmetic Frobenius `σ`

* `Lc_le_kbar`, `Fc_le_Fbar`, `exists_lev_of_mem_kbar`, `exists_lev_of_mem_Fbar`: `k-bar = ⋃ L_{lev j}` and
  `F-bar = ⋃ F_{lev j}`; `Kc j` (the level `F_{lev j}` as an `F`-subalgebra of `Ω`) is directed, and
  `Kc i ≤ Kc j → i ≤ j` (degrees).
* `sig : F-bar ≃ₐ[F] F-bar`, glued from the level Frobenii `frobF` (`Subalgebra.iSupLift`):
  `coe_sig_of_mem` (on `F_{lev j}` it is `frobF` of that level) and `sig_algebraMap_kbar` (`c ↦ c ^ q` on `k-bar`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial RamanujanPetersson.PicDescent Places

section Lev

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

theorem Fbar_toSubalgebra :
    (Fbar Fq F Ω).toSubalgebra = Algebra.adjoin F (kbar Fq Ω : Set Ω) :=
  IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun _ hx => ((mem_algebraicClosure_iff'.1 hx).tower_top (A := F)).isAlgebraic)

end Lev

section Sig

end Sig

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

theorem gen_comp_rat : (algebraMap (RatFunc K') L').comp (ratHom ρ) = ψ.comp (algebraMap (RatFunc K) L) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors K[X]) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply]
  rw [ratHom_algebraMap, ← IsScalarTower.algebraMap_apply K'[X] (RatFunc K') L',
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  exact RingHom.congr_fun (gen_comp_poly ψ ρ hc hx) p

end Gen

section Lev

end Lev

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_DegPoly =====
section

/-!
# Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)

Milne, *Abelian Varieties*, Lemma 10.12 and Prop. 10.13, in hypothesis form and over pure algebra.

`I` is a `g`-linear integer form on an abelian group `M` (the intersection form on divisors of an abelian variety of
dimension `g`), `c : R → M` sends an endomorphism `a` to the class `a^* D` of a divisor `D = c 1`, and
`deg : R → ℕ` is the degree. Two classes are *numerically equivalent* when their difference lies in `numKer I`.
Assume
* `(D^g) ≠ 0`;
* the projection formula `((a^* D)^g) = deg a · (D^g)`;
* the quadratic relation `(n a + b)^* D ≡ n² a^* D + n e(a, b) + b^* D` for all `a, b` (this is where `D` symmetric
  enters), and `0^* D ≡ 0`.
Then `n ↦ deg (n a + b)` is a polynomial of degree `≤ 2g` with rational coefficients, and `deg n = n ^ (2g)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.DegPoly

open Polynomial

variable {M : Type*} [AddCommGroup M] {g : ℕ}

variable (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ)

variable {R : Type*} [Ring R]

/-- **Milne Lemma 10.12 / Prop. 10.13 (L37), (D2) first half.** `n ↦ deg (n a + b)` is a polynomial in `n ∈ ℤ`
of degree `≤ 2g` with rational coefficients. -/
theorem deg_poly_of_quad (c : R → M) (deg : R → ℕ) (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ a, I (fun _ => c a) = deg a * I (fun _ => c 1))
    (hquad : ∀ a b : R, ∃ e : M, ∀ n : ℤ, c (n * a + b) - (n ^ 2 • c a + n • e + c b) ∈ numKer I)
    (a b : R) : ∃ P : ℚ[X], P.natDegree ≤ 2 * g ∧
      ∀ n : ℤ, (deg (n * a + b) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨e, he⟩ := hquad a b
  obtain ⟨P, hPdeg, hP⟩ := exists_poly I (c a) e (c b)
  refine ⟨C ((I (fun _ => c 1) : ℚ)⁻¹) * P.map (Int.castRingHom ℚ), ?_, fun n => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hPdeg)
  · have h1 := hproj (n * a + b)
    rw [self_eq_of_sub_mem I (he n), hP n] at h1
    have hd : ((I (fun _ => c 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD
    rw [eval_mul, eval_C, eval_intCast_map, Int.cast_id, h1, map_mul, map_natCast, eq_intCast]
    field_simp

/-- **(D2) second half.** For symmetric `D` (quadratic relation with the `n²` coefficient, and `0^* D ≡ 0`):
`deg n = n ^ (2g)`. -/
theorem deg_natCast_of_quad (c : R → M) (deg : R → ℕ) (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ a, I (fun _ => c a) = deg a * I (fun _ => c 1))
    (hquad : ∀ a b : R, ∃ e : M, ∀ n : ℤ, c (n * a + b) - (n ^ 2 • c a + n • e + c b) ∈ numKer I)
    (hzero : c 0 ∈ numKer I) (n : ℕ) : deg (n : R) = n ^ (2 * g) := by
  obtain ⟨e, he⟩ := hquad 1 0
  have h1 := he 1
  simp only [Int.cast_one, one_mul, add_zero, one_pow, one_smul] at h1
  have he0 : e ∈ numKer I := by
    have : e = -(c 1 - (c 1 + e + c 0)) - c 0 := by abel
    rw [this]
    exact sub_mem (neg_mem h1) hzero
  have hn := he n
  simp only [Int.cast_natCast, mul_one, add_zero] at hn
  have hk : c (n : R) - ((n : ℤ) ^ 2 • c 1) ∈ numKer I := by
    have : c (n : R) - (n : ℤ) ^ 2 • c 1 =
        (c (n : R) - ((n : ℤ) ^ 2 • c 1 + (n : ℤ) • e + c 0)) + ((n : ℤ) • e + c 0) := by abel
    rw [this]
    exact add_mem hn (add_mem (zsmul_mem he0 _) hzero)
  have h2 := hproj (n : R)
  rw [self_eq_of_sub_mem I hk, I.map_smul_univ (fun _ => ((n : ℤ) ^ 2)) (fun _ => c 1)] at h2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := mul_right_cancel₀ hD h2
  have h4 : ((deg (n : R) : ℕ) : ℤ) = ((n ^ (2 * g) : ℕ) : ℤ) := by
    rw [← h3]
    push_cast
    rw [← pow_mul]
  exact_mod_cast h4

end RamanujanPetersson.DegPoly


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

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
/-- A local equation of a prime divisor through a factorial point. -/
lemma exists_uniformizer {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (y : PrimeSpectrum Γ(X, U)) [UniqueFactorizationMonoid (X.presheaf.stalk (hU.fromSpec y))]
    (z : X) (hz : z ⤳ hU.fromSpec y) (hz1 : coheight z = 1) :
    ∃ r : Γ(X, U), r ≠ 0 ∧ ∀ w : X, w ⤳ hU.fromSpec y → coheight w = 1 →
      Scheme.ord (X.germToFunctionField U r) w = if w = z then 1 else 0 := by
  obtain ⟨q, rfl⟩ := exists_fromSpec_eq hU (hz.mem_open U.isOpen (fromSpec_mem hU y))
  have hqy : q.asIdeal ≤ y.asIdeal := (fromSpec_specializes_iff hU q y).mp hz
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, fromSpec_mem hU y⟩
  have : y.asIdeal.IsPrime := y.isPrime
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y (fromSpec_mem hU y)
  have hg : ∀ t : Γ(X, U), algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) t =
      X.presheaf.germ U _ (fromSpec_mem hU y) t := fun _ => rfl
  have hdisj : ∀ q' : PrimeSpectrum Γ(X, U), q'.asIdeal ≤ y.asIdeal →
      Disjoint (y.asIdeal.primeCompl : Set Γ(X, U)) q'.asIdeal :=
    fun q' h => Set.disjoint_left.mpr fun a ha ha' => ha (h ha')
  -- the prime `Q = q O_x` and its properties, for any codimension-one generalization `q'`
  have hloc : ∀ q' : PrimeSpectrum Γ(X, U), q'.asIdeal ≤ y.asIdeal →
      coheight (hU.fromSpec q') = 1 →
      (q'.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)))).IsPrime ∧
      (q'.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)))).comap
        (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))) = q'.asIdeal ∧
      (q'.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)))).height = 1 := by
    intro q' hq' h1
    have hc := IsLocalization.under_map_of_isPrime_disjoint y.asIdeal.primeCompl
      (X.presheaf.stalk (hU.fromSpec y)) q'.isPrime (hdisj q' hq')
    refine ⟨IsLocalization.isPrime_of_isPrime_disjoint y.asIdeal.primeCompl _ _ q'.isPrime
      (hdisj q' hq'), hc, ?_⟩
    have h := height_comap_germ hU y
      (q'.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))))
    have hc' : (q'.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)))).comap
        (X.presheaf.germ U _ (fromSpec_mem hU y)).hom = q'.asIdeal := hc
    rw [hc', ← coheight_fromSpec hU q', h1] at h
    exact h.symm
  obtain ⟨hQp, hQc, hQh⟩ := hloc q hqy hz1
  obtain ⟨π, hπ⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hQh).principal
  change _ = Ideal.span {π} at hπ
  obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq y.asIdeal.primeCompl π
  have hsu := IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec y)) s
  have hspec := IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec y)) r s
  rw [hrs] at hspec
  have hπQ : π ∈ q.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))) :=
    hπ ▸ Ideal.mem_span_singleton_self π
  have hrq : r ∈ q.asIdeal := by
    rw [← hQc, Ideal.mem_comap, ← hspec]; exact Ideal.mul_mem_right _ _ hπQ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact Ideal.ne_bot_of_height_eq_one hQh (hπ.trans (Ideal.span_singleton_eq_bot.mpr rfl))
  have hr0 : r ≠ 0 := by rintro rfl; exact hπ0 (hrs.symm.trans (IsLocalization.mk'_zero _))
  refine ⟨r, hr0, fun w hw hw1 => ?_⟩
  split_ifs with hwz
  · subst hwz
    refine ord_germ_eq_one (fromSpec_mem hU q) hz1 hr0 (le_antisymm ?_ ?_)
    · rw [Ideal.span_singleton_le_iff_mem, maximalIdeal_stalk_fromSpec hU q]
      exact Ideal.mem_map_of_mem _ hrq
    · rw [maximalIdeal_stalk_fromSpec hU q, Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      have hcQ := Ideal.mem_map_of_mem (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))) hc
      rw [hπ, Ideal.mem_span_singleton'] at hcQ
      obtain ⟨d, hd⟩ := hcQ
      obtain ⟨r', s', rfl⟩ := IsLocalization.exists_mk'_eq y.asIdeal.primeCompl d
      rw [← hrs, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, hg, hg] at hd
      have hR := germ_injective_of_isIntegral X _ (fromSpec_mem hU y) hd
      have hss : ((s' * s : y.asIdeal.primeCompl) : Γ(X, U)) ∉ q.asIdeal :=
        fun h => (s' * s).2 (hqy h)
      have hu := (Scheme.mem_basicOpen X _ _ (fromSpec_mem hU q)).mp
        ((fromSpec_mem_basicOpen_iff hU _ q).mpr hss)
      have e := congrArg (X.presheaf.germ U (hU.fromSpec q) (fromSpec_mem hU q)) hR
      rw [map_mul, map_mul] at e
      refine ⟨X.presheaf.germ U (hU.fromSpec q) (fromSpec_mem hU q) r' * ↑hu.unit⁻¹, ?_⟩
      calc X.presheaf.germ U (hU.fromSpec q) (fromSpec_mem hU q) r' * ↑hu.unit⁻¹ *
            X.presheaf.germ U (hU.fromSpec q) (fromSpec_mem hU q) r
          = X.presheaf.germ U (hU.fromSpec q) (fromSpec_mem hU q) c *
            (X.presheaf.germ U (hU.fromSpec q) (fromSpec_mem hU q) ↑(s' * s) * ↑hu.unit⁻¹) := by
            rw [← mul_assoc, ← e]; ring
        _ = X.presheaf.germ U (hU.fromSpec q) (fromSpec_mem hU q) c := by
            rw [hu.mul_val_inv, mul_one]
  · obtain ⟨q', rfl⟩ := exists_fromSpec_eq hU (hw.mem_open U.isOpen (fromSpec_mem hU y))
    have hq'y : q'.asIdeal ≤ y.asIdeal := (fromSpec_specializes_iff hU q' y).mp hw
    refine ord_germ_eq_zero r ((fromSpec_mem_basicOpen_iff hU r q').mpr fun hrq' => hwz ?_)
    obtain ⟨hQp', hQc', hQh'⟩ := hloc q' hq'y hw1
    have hsQ' : algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) (s : Γ(X, U)) ∉
        q'.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))) :=
      fun h => hQp'.ne_top (Ideal.eq_top_of_isUnit_mem _ h hsu)
    have hπQ' : π ∈ q'.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))) := by
      have h := Ideal.mem_map_of_mem (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))) hrq'
      rw [← hspec] at h
      exact (hQp'.mem_or_mem h).resolve_right hsQ'
    have : (q.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)))).FiniteHeight :=
      Ideal.finiteHeight_iff_lt.mpr (Or.inr (lt_of_eq_of_lt hQh ENat.one_lt_top))
    have hle : q.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))) ≤
        q'.asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y))) := by
      rw [hπ, Ideal.span_singleton_le_iff_mem]; exact hπQ'
    have heq := Ideal.eq_of_le_of_height_le _ hle (le_of_eq (hQh'.trans hQh.symm))
    have : q' = q := PrimeSpectrum.ext (by rw [← hQc', ← heq, hQc])
    rw [this]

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

theorem degree_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsDominant f] : degree f = degDom f := by
  rw [degree]
  exact dif_pos ‹IsDominant f›

theorem degree_of_not_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] (hf : ¬ IsDominant f) : degree f = 0 := by
  rw [degree, dif_neg hf]

theorem degree_id (X : Scheme.{u}) [IsIntegral X] : degree (𝟙 X) = 1 := by
  rw [degree_of_isDominant, degDom]
  have h : (ffAlgebra (𝟙 X)) = Algebra.id _ := by
    apply Algebra.algebra_ext
    intro r
    simp [ffMap_id, RingHom.algebraMap_toAlgebra]
  rw [h]
  exact Module.finrank_self _

/-- Multiplicativity of the degree on dominant pairs. -/
theorem degree_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIntegral X]
    [IsIntegral Y] [IsIntegral Z] [IsDominant f] [IsDominant g] :
    degree (f ≫ g) = degree f * degree g := by
  rw [degree_of_isDominant, degree_of_isDominant, degree_of_isDominant, degDom, degDom, degDom,
    mul_comm]
  letI := ffAlgebra f; letI := ffAlgebra g; letI := ffAlgebra (f ≫ g)
  haveI := isScalarTower_ffAlgebra f g
  exact (Module.finrank_mul_finrank Z.functionField Y.functionField X.functionField).symm

end RamanujanPetersson.IsogDegA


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

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Determinants of pulled-back functions** are regular at `ℓ (η_C)`, with the expected pull-back. -/
theorem fpull_det (z : κ → (P ⟶ X)) (g : κ → κ → X.functionField)
    (hg : ∀ a l, ∃ w : X.presheaf.stalk ((ℓ ≫ z a) (genericPoint C)), algebraMap _ X.functionField w = g a l) :
    ∃ v : P.presheaf.stalk (ℓ (genericPoint C)),
      algebraMap _ P.functionField v = (Matrix.of fun a l => fpull (z a) (g a l)).det ∧
      (ℓ.stalkMap (genericPoint C)).hom v = (Matrix.of fun a l => fpull (ℓ ≫ z a) (g a l)).det := by
  choose v hv1 hv2 using fun a l => fpull_fpull ℓ (z a) (g a l) (hg a l)
  refine ⟨(Matrix.of v).det, ?_, ?_⟩
  · rw [RingHom.map_det]
    congr 1
    ext a l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact hv1 a l
  · rw [RingHom.map_det]
    congr 1
    ext a l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact hv2 a l

end Gen

section Av

end Av

end RamanujanPetersson.ThetaCube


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

theorem permPw_inv (g : ℕ) (σ : Equiv.Perm (Fin g)) :
    permPw A g σ.symm ≫ permPw A g σ = 𝟙 _ :=
  Pw_hom_ext A g _ _ fun j => by
    rw [Category.assoc, permPw_proj, permPw_proj, Equiv.symm_symm, Equiv.apply_symm_apply,
      Category.id_comp]

theorem shiftPw_inv (g : ℕ) (b : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A)) [GrpObj A] :
    shiftPw A g (fun j => (b j)⁻¹) ≫ shiftPw A g b = 𝟙 _ :=
  Pw_hom_ext A g _ _ fun j => by
    rw [Category.assoc, shiftPw_proj, ← Category.assoc, shiftPw_proj, Category.assoc,
      transl_comp_transl, _root_.inv_mul_cancel, transl_one, Category.comp_id, Category.id_comp]

end Lift

section Reparam

end Reparam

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

variable [IsLocallyNoetherian X]

theorem assSet_finite [CompactSpace X] : (assSet C).Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun V : X.affineOpens => ((V : X.Opens) : Set X)) (fun V => V.1.isOpen) (fun x _ => by
      have hx : x ∈ (⨆ i : X.affineOpens, (i : X.Opens)) := by
        rw [iSup_affineOpens_eq_top X]; trivial
      obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
      exact Set.mem_iUnion.2 ⟨V, hV⟩)
  refine (t.finite_toSet.biUnion (fun W _ => finite_isAssPt_chart C W)).subset ?_
  rintro x ⟨V, hxV, hass⟩
  obtain ⟨W, hWt, hxW⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter V.2 W.2 x ⟨hxV, hxW⟩
  have hxg : x ∈ X.basicOpen g := hfg ▸ hxf
  exact Set.mem_biUnion hWt ⟨hxW, (isAssPt_basicOpen C W g x hxg).2
    ((isAssPt_congr C (Subtype.ext hfg) x hxf hxg).1 ((isAssPt_basicOpen C V f x hxf).1 hass))⟩

end Ass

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

theorem pt_slice_zero {n : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A (n + 1))
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ A) : (w ≫ slice A c) ≫ proj A (n + 1) 0 = w := by
  rw [Category.assoc, slice_proj_zero, Category.comp_id]

theorem pt_slice_succ {n : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A (n + 1))
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ A) (j : Fin n) :
    (w ≫ slice A c) ≫ proj A (n + 1) j.succ = c ≫ proj A (n + 1) j.succ := by
  rw [Category.assoc, slice_proj_succ, ← Category.assoc, comp_toUnit, toUnit_unit,
    Category.id_comp]

theorem slice_self {n : ℕ} (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A (n + 1)) :
    (c ≫ proj A (n + 1) 0) ≫ slice A c = c :=
  Pw_hom_ext A (n + 1) _ _ fun i => by
    induction i using Fin.cases with
    | zero => exact pt_slice_zero A c _
    | succ j => exact pt_slice_succ A c _ j

end Slice

section B3

end B3

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen3 =====
section

/-!
# S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function

* `ideal_res_span`: a principal component of an ideal sheaf stays principal on a smaller affine.
* `ideal_prod_pow`: components of finite products of powers of ideal sheaves.
* `exists_chart_gens`: finitely many codimension-one prime ideal sheaves are principal on one
  affine chart around any point (factorial local rings).
* `ord_chart_gen`: such a generator has order one along its own prime divisor and order zero at
  the other codimension-one points of the chart.
* `effGen`: near every point, `effI D` is generated by one section whose order at every
  codimension-one point of the chart is the positive part of `D`.
* `exists_bridge`: near every point, the zero and pole ideal sheaves `effI (div f)` and
  `effI (-div f)` are generated by sections `u`, `v` of one affine chart with `u = f * v` in the
  function field.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology Order IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

variable {X : Scheme.{u}}

variable [IsIntegral X] [IsLocallyNoetherian X]

open Classical in
/-- A chart generator of a codimension-one prime has order one along it and order zero at the
other codimension-one points of the chart. -/
lemma ord_chart_gen {W : X.affineOpens} [Nonempty (W : X.Opens)] {z : X} (hz : coheight z = 1)
    {a : Γ(X, W)} (ha : (primeI z).ideal W = Ideal.span {a}) :
    a ≠ 0 ∧ ∀ w ∈ (W : X.Opens), coheight w = 1 →
      Scheme.ord (X.germToFunctionField W a) w = if w = z then 1 else 0 := by
  by_cases hzW : z ∈ (W : X.Opens)
  · obtain ⟨y, rfl⟩ := exists_fromSpec_eq W.2 hzW
    have hy : y.asIdeal = Ideal.span {a} := (ideal_primeI_fromSpec W.2 y).symm.trans ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      have h1 : ¬ IsMax (W.2.fromSpec y) := fun hmax => by
        rw [Order.coheight_eq_zero.mpr hmax] at hz; exact zero_ne_one hz
      obtain ⟨η, hη⟩ := not_isMax_iff.mp h1
      have hηW : η ∈ (W : X.Opens) :=
        (show η ⤳ W.2.fromSpec y from hη.le).mem_open W.1.isOpen hzW
      obtain ⟨y'', rfl⟩ := exists_fromSpec_eq W.2 hηW
      have hbot : y.asIdeal = ⊥ := by rw [hy]; exact Ideal.span_singleton_eq_bot.mpr rfl
      have : y'' = y := PrimeSpectrum.ext (le_antisymm
        ((fromSpec_specializes_iff W.2 y'' y).mp hη.le) (by rw [hbot]; exact bot_le))
      exact hη.ne (by rw [this])
    refine ⟨ha0, fun w hw hw1 => ?_⟩
    by_cases hwz : w = W.2.fromSpec y
    · subst hwz
      rw [if_pos rfl]
      refine ord_germ_eq_one hw hz ha0 ?_
      rw [maximalIdeal_stalk_fromSpec W.2 y, hy, Ideal.map_span, Set.image_singleton]
    · rw [if_neg hwz]
      obtain ⟨y', rfl⟩ := exists_fromSpec_eq W.2 hw
      refine ord_germ_eq_zero a ((fromSpec_mem_basicOpen_iff W.2 a y').mpr fun hay => ?_)
      have hsp : W.2.fromSpec y ⤳ W.2.fromSpec y' := (fromSpec_specializes_iff W.2 y y').mpr
        (by rw [hy]; exact (Ideal.span_singleton_le_iff_mem _).mpr hay)
      have hle : W.2.fromSpec y' ≤ W.2.fromSpec y := hsp
      have hlt : W.2.fromSpec y' < W.2.fromSpec y :=
        lt_of_le_not_ge hle fun hge => hwz (Specializes.antisymm hsp hge).eq.symm
      have := coheight_strictAnti hlt (by simp [hz])
      rw [hz, hw1] at this
      exact lt_irrefl _ this
  · have htop : Ideal.span {a} = ⊤ := by rw [← ha]; exact ideal_primeI_of_notMem W hzW
    have hunit : IsUnit a := Ideal.span_singleton_eq_top.mp htop
    refine ⟨hunit.ne_zero, fun w hw _ => ?_⟩
    rw [if_neg (fun h : w = z => hzW (h ▸ hw))]
    exact ord_germ_eq_zero a (by rw [X.basicOpen_of_isUnit hunit]; exact hw)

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

section Graph
variable {X S : Scheme.{u}} (π : X ⟶ S) (C : X.IdealSheafData) (O : X.Opens)

instance isProper_famL [IsProper π] (g : Γ(X, O)) : IsProper (famL π C O g) := by
  have : IsProper (AffineSpace.map PUnit.{u+1} π) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (AffineSpace.isPullback_map (n := PUnit.{u+1}) π).flip inferInstance
  unfold famL
  infer_instance

end Graph

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen9 =====
section

/-!
# S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)

* `support_effI_ne_top`: `effI D` of a Weil divisor has a proper support.
* `inumZ_cons_effI'`: slot-`0` expansion of `effI D` for any Weil divisor (positive parts).
* `inumZ_pencil`: `inumZ (effI (div f), E) = inumZ (effI (-div f), E)`.
* `iform_cons`: slot-`0` expansion of `iform`.
* `iform_cons_div`, `iform_update_div`: `iform` vanishes with a principal divisor in any slot.
* `iform_linEquiv`, `iform_linEquiv_all`: `iform` is invariant under linear equivalence.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Top

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

lemma support_effI_ne_top (D : AlgebraicCycle X ℤ) (hW : D ∈ weilDivisors X)
    (hfin : (Function.support D).Finite) : (effI D).support ≠ ⊤ := by
  rw [effI_eq_prod D hfin.toFinset fun z hz => hfin.mem_toFinset.mpr hz,
    ← _root_.mul_one (∏ z ∈ hfin.toFinset, primeI z ^ (D z).toNat),
    Scheme.IdealSheafData.one_eq_top]
  refine support_prod_mul_ne_top primeI (fun z => (D z).toNat) _
    (fun z hz => support_primeI_ne_top (hW z (hfin.mem_toFinset.mp hz))) ?_
  intro h
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hx : x ∈ ((⊤ : X.IdealSheafData).support : Set X) := by
    rw [h]; exact Set.mem_univ _
  simp [Scheme.IdealSheafData.support_top] at hx

end Top

section Iform

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectC_Rank =====
section

/-!
# S4-IntersectC, file Rank: ranks multiply in a finite flat tower over a field (L35 core)

* `finrank_eq_mul_of_flat`: `R` finite over a field `K`, `M` finite flat over `R` of rank `d` at every prime
  ⇒ `finrank K M = d * finrank K R` (semilocal freeness, `Module.free_of_flat_of_finrank_eq`).
* `finrank_comp_SpecMap`: the scheme form, for `g : W ⟶ Spec R` finite flat of rank `d` everywhere.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits TensorProduct

namespace RamanujanPetersson.IntersectC

/-- The scheme form: a finite flat `g : W ⟶ Spec R` of rank `d` everywhere, `R` finite over `K`. -/
theorem finrank_comp_SpecMap {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    [Module.Finite K R] {W : Scheme.{u}} (g : W ⟶ Spec (.of R)) [Flat g] [IsFinite g] (d : ℕ)
    (hd : ∀ x, g.finrank x = d) (s : Spec (.of K)) :
    (g ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))).finrank s = d * Module.finrank K R := by
  haveI : IsAffine W := isAffine_of_isAffineHom g
  let r : CommRingCat.of R ⟶ Γ(W, ⊤) := Spec.preimage (W.isoSpec.inv ≫ g)
  have hr : Spec.map r = W.isoSpec.inv ≫ g := Spec.map_preimage _
  letI : Algebra R Γ(W, ⊤) := r.hom.toAlgebra
  letI : Algebra K Γ(W, ⊤) := (r.hom.comp (algebraMap K R)).toAlgebra
  haveI : IsScalarTower K R Γ(W, ⊤) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hg' : g = W.isoSpec.hom ≫ Spec.map r := by rw [hr, Iso.hom_inv_id_assoc]
  haveI : IsFinite (Spec.map r) := by rw [hr]; infer_instance
  haveI : Flat (Spec.map r) := by rw [hr]; infer_instance
  have hfin : r.hom.Finite := (IsFinite.SpecMap_iff r).mp inferInstance
  have hflat : r.hom.Flat := Flat.SpecMap_iff.mp inferInstance
  haveI : Module.Finite R Γ(W, ⊤) := hfin
  haveI : Module.Flat R Γ(W, ⊤) := hflat
  haveI : Module.Finite K Γ(W, ⊤) := Module.Finite.trans R _
  have hrank : ∀ p : PrimeSpectrum R, Module.rankAtStalk Γ(W, ⊤) p = d := by
    intro p
    have h1 := Scheme.Hom.finrank_SpecMap_algebraMap R Γ(W, ⊤) p
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap R Γ(W, ⊤))) = W.isoSpec.inv ≫ g := hr
    rw [h2, Scheme.Hom.finrank_comp_left_of_isIso] at h1
    rw [← h1]
    exact hd _
  have key := finrank_eq_mul_of_flat K R Γ(W, ⊤) d hrank
  have hcomp : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      W.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(W, ⊤))) := by
    rw [hg', Category.assoc, ← Spec.map_comp]
    rfl
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap K Γ(W, ⊤)))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]; infer_instance
  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K Γ(W, ⊤)))) := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]; infer_instance
  rw [hcomp, Scheme.Hom.finrank_comp_left_of_isIso]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap K Γ(W, ⊤) s).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free, key]
  rfl

end RamanujanPetersson.IntersectC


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

variable (φ : A ⟶ A) [IsMonHom φ]

variable [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]

omit [GrpObj A] [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom] in
/-- **L24** (convention): a non-dominant `φ` has degree `0`. -/
theorem isogDeg_L24_zero (h : ¬ IsDominant φ.left) : degree φ.left = 0 :=
  degree_of_not_isDominant _ h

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

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) (φ : A ⟶ A)

theorem ptOf_Pmap (n : ℕ) (b : Fin n → (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    ptOf A n b ≫ Pmap A φ n = ptOf A n (fun i => b i ≫ φ) := by
  rw [← ptOf_comp_proj A n (ptOf A n b ≫ Pmap A φ n)]
  congr 1
  funext i
  rw [Category.assoc, Pmap_proj, ← Category.assoc, ptOf_proj]

end Pmap

section Variety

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

theorem kS_sharp (φ : A ⟶ A) [IsMonHom φ] : kS A ≫ sharp φ = kS A := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← fromSpecStalk_comp_hom, ← Category.assoc,
    stalkSpec_fromSpecStalk φ.left (left_pt_one φ), Category.assoc, Over.w]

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

/-- `Spec (TrivSqZeroExt k M)` over `k`. -/
noncomputable abbrev DM (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k M))))

/-- The morphism `Spec (k ⊕ N) → Spec (k ⊕ M)` of `f : M → N`. -/
noncomputable def homOfMap (f : M →ₗ[k] N) : DM k N ⟶ DM k M :=
  Over.homMk (Spec.map (mapC k f)) (by
    change Spec.map (mapC k f) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x <;> simp)

theorem toUnit_left_DS : (toUnit (DS k)).left = (DS k).hom :=
  (Category.comp_id _).symm.trans (Over.w (toUnit (DS k)))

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

theorem kS_rho_stalkMap (φ : A ⟶ A) [IsMonHom φ] :
    kS A ≫ rho φ ≫ φ.left.stalkMap (pt A 1) = kS A := kS_sharp φ

end Sep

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

/-- Homogeneity: closed points have codimension `≥ g` when some point has height `≥ g`. -/
theorem le_coheight_closed {g : ℕ} (hg : ∃ x : A.left, (g : ℕ∞) ≤ Order.height x) (y : A.left)
    (hy : IsClosed ({y} : Set A.left)) : (g : ℕ∞) ≤ Order.coheight y := by
  obtain ⟨x, hx⟩ := hg
  obtain ⟨p, -, hp⟩ := Order.exists_series_of_le_height x hx
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨y0, hy0, hy0c⟩ := (isClosed_closure (s := {p.head})).exists_closed_singleton
    ⟨p.head, subset_closure (Set.mem_singleton _)⟩
  obtain ⟨a, ha⟩ := exists_transl_eq A y0 y hy0c hy
  have := isIso_translL A a
  rw [← ha, coheight_iso, ← hp]
  exact Order.length_le_coheight (x := y0) (p := p)
    (show p.head ⤳ y0 from specializes_iff_mem_closure.mpr hy0)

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
variable {U C : Scheme.{u}} [IsIntegral U] [IsLocallyNoetherian U] [IsIntegral C] [IsLocallyNoetherian C]
  (ι : U ⟶ C) [IsOpenImmersion ι]

variable [IsDominant ι]

/-- **Open immersions keep orders of rational functions**: `ord_x (ι^* h) = ord_{ι x} h`. -/
lemma ord_ffMap_openImm (h : C.functionField) (x : U) :
    Scheme.ord ((ffMap ι).hom h) x = Scheme.ord h (ι x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C.presheaf.stalk (ι x)) h
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hB : algebraMap _ C.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  by_cases ha0 : a = 0
  · subst ha0
    simp only [map_zero, zero_div, Scheme.ord_zero, Pi.zero_apply]
  have hA : algebraMap _ C.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha0
  have k1 := Scheme.ord_mul (x := ι x) (div_ne_zero hA hB) hB
  rw [div_mul_cancel₀ _ hB] at k1
  have k2 := Scheme.ord_mul (x := x) (ffMap_ne_zero ι (div_ne_zero hA hB)) (ffMap_ne_zero ι hB)
  rw [← map_mul, div_mul_cancel₀ _ hB, ffMap_algebraMap ι x a, ffMap_algebraMap ι x b] at k2
  have ea : Scheme.ord (algebraMap _ U.functionField (ι.stalkMap x a)) x =
      Scheme.ord (algebraMap _ C.functionField a) (ι x) := ord_algebraMap_stalkMap ι x a
  have eb : Scheme.ord (algebraMap _ U.functionField (ι.stalkMap x b)) x =
      Scheme.ord (algebraMap _ C.functionField b) (ι x) := ord_algebraMap_stalkMap ι x b
  rw [ea, eb] at k2
  linarith

end

section

end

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

theorem isMonHom_polyEnd (π : A ⟶ A) [IsMonHom π] (F : ℤ[X]) : IsMonHom (polyEnd π F) := by
  unfold polyEnd Finsupp.prod
  refine Finset.prod_induction _ (fun f ↦ IsMonHom f) (fun a b ha hb ↦ ?_) isMonHom_one
    (fun n _ ↦ isMonHom_zpow _ _)
  have := ha; have := hb; infer_instance

instance (π : A ⟶ A) [IsMonHom π] (F : ℤ[X]) : IsMonHom (polyEnd π F) := isMonHom_polyEnd π F

end Poly

end RamanujanPetersson.IsogDegB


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

end Reg

section Comp

variable {C P X : Scheme.{u}} [IsIntegral C] [IsIntegral P] [IsIntegral X]

/-- Regularity and values along a composite. -/
lemma regAt_fpull (ℓ : C ⟶ P) (z : P ⟶ X) {G : X.functionField} (hG : RegAt ((ℓ ≫ z) (genericPoint C)) G) :
    RegAt (ℓ (genericPoint C)) (fpull z G) ∧ fpull ℓ (fpull z G) = fpull (ℓ ≫ z) G := by
  obtain ⟨v, h1, h2⟩ := fpull_fpull ℓ z G ((regAt_iff _ _).mp hG)
  refine ⟨(regAt_iff _ _).mpr ⟨v, h1⟩, ?_⟩
  rw [← h1, fpull_algebraMap, h2]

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

theorem fpull_comp_dom (f : C ⟶ P) (g : P ⟶ Y) [IsDominant f] [IsDominant g] (G : Y.functionField) :
    fpull (f ≫ g) G = fpull f (fpull g G) := by
  rw [fpull_eq_ffMap, fpull_eq_ffMap, fpull_eq_ffMap, ffMap_comp]
  rfl

end Dom

section GrA

end GrA

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacAlg_Norm =====
section

/-!
# Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)

For `D : DegreeData π g p`, `P_π = D.charPoly` (`P_π(n) = deg(n - π)`).
* `charPoly_monic`, `charPoly_natDegree`: `P_π` is monic of degree `2g`. Proof: for `a = 2^(2g)` the pencil
  `b ↦ deg(a - bX)` is a polynomial of degree `≤ 2g` which equals `Σ_k p_k a^k b^(2g-k)` at the `2g+1`
  divisors `b = 2^j` of `a`; at `b = 0` it gives `a^(2g) = p_(2g) a^(2g)`.
* `deg_eq_prod_roots`: over any algebraically closed field `K` of characteristic `0`,
  `deg F = ∏_{a ∈ roots P_π} F(a)` for every `F ∈ ℤ[X]` (Milne Lemma 10.22, without multivariable
  polynomial functions: induction on `deg F` with the pencil `s ↦ deg(F - F(s))`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial Finset

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ} (D : DegreeData π g p)

/-- `deg(b n - b X) = b^(2g) P_π(n)`. -/
theorem deg_mul_sub (b n : ℤ) :
    (D.deg (((b * n : ℤ) : ℤ[X]) - (b : ℤ[X]) * X) : ℚ) = (b : ℚ) ^ (2 * g) * D.charPoly.eval (n : ℚ) := by
  have : (((b * n : ℤ) : ℤ[X]) - (b : ℤ[X]) * X) = (b : ℤ[X]) * ((n : ℤ[X]) - X) := by push_cast; ring
  rw [this, D.deg_mul, D.deg_intCast, charPoly_eval, Nat.cast_mul, natAbs_pow_cast]

section Roots

end Roots

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Multiset =====
section

/-!
# Core B algebra, part 3: the multiset lemma with RH (A6, L7)

If `∏_{a ∈ A} (1 - a^m) = ∏_{b ∈ B} (1 - b^m)` for every `m ≥ 1`, the `a` are nonzero and every `b`
has `‖b‖ = r > 1`, then `A = B` (`multiset_eq_of_prod_one_sub_pow`; RH enters as `‖b‖ = r`).

Method (group rings, no analysis): put `onePoly Y = ∏_{y ∈ Y} (1 - [y])` in `ℤ[H]`.
1. `onePoly_eq_of_prod_eq`: the identity for all `m ≥ 1` gives `onePoly A = onePoly B` in `ℤ[ℂˣ]`
   (S3-ExpSum's exponential-polynomial uniqueness).
2. Push to `ℤ[Multiplicative ℝ]` along `z ↦ log ‖z‖` (a domain): `eq_replicate_of_onePoly_eq` shows
   `∏ (1 - [y]) = (1 - [c])^n` with `c > 0` forces `Y = {c, ..., c}` (lowest-term arguments
   `onePoly_coeff_inf`, `onePoly_coeff_of_lt`, then cancel one factor and induct).
3. So `‖a‖ = r` for all `a`, and the coefficients at `‖t‖ = r` are `-count t A = -count t B`.
Without RH this fails: `{2, 3, 5, 1/30}` and `{1/2, 1/3, 1/5, 30}`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open MonoidAlgebra

section Graded

end Graded

/-! ### Step 2: in `ℤ[Multiplicative ℝ]`, `∏ (1 - [y]) = (1 - [c])^n` forces `Y = {c, ..., c}` -/

section Real

end Real

/-! ### Steps 1 and 3: from `ℂ` to the group rings and back -/

section Complex

theorem eq_zero_of_evPow (f : MonoidAlgebra ℤ ℂˣ) (h : ∀ m : ℕ, 1 ≤ m → evPow m f = 0) :
    f = 0 := by
  classical
  let cf : ℂ → ℂ := fun z => if hz : z = 0 then 0 else (f.coeff (Units.mk0 z hz) : ℂ)
  have hcf : ∀ w : ℂˣ, cf w = (f.coeff w : ℂ) := fun w => by simp [cf, w.ne_zero]
  have key := RamanujanPetersson.ExpSum.expSum_coeff_eq_zero_of_ne_zero
    (f.coeff.support.map ⟨Units.val, Units.val_injective⟩) cf (fun m hm => by
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, hcf]
      rw [← evPow_apply]
      exact h m hm)
  rw [← MonoidAlgebra.coeff_eq_zero]
  ext w
  by_contra hw
  have e := key (w : ℂ) (Finset.mem_map_of_mem _ (Finsupp.mem_support_iff.2 hw)) w.ne_zero
  rw [hcf, Int.cast_eq_zero] at e
  exact hw e

end Complex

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

/-- **C1 over `ℚ_l`.** -/
theorem norm_resultant_eq_of_int_rat {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) {P Q : ℤ_[l][X]}
    (hP : P.Monic) (hQ : Q.Monic) (H : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
      ‖resultant P (F.map (Int.castRingHom ℤ_[l]))‖ = ‖resultant Q (F.map (Int.castRingHom ℤ_[l]))‖)
    (G : ℚ_[l][X]) :
    ‖resultant (P.map (algebraMap ℤ_[l] ℚ_[l])) G‖ = ‖resultant (Q.map (algebraMap ℤ_[l] ℚ_[l])) G‖ := by
  have hι : Function.Injective (algebraMap ℤ_[l] ℚ_[l]) := IsFractionRing.injective ℤ_[l] ℚ_[l]
  have hnorm : ∀ x : ℤ_[l], ‖algebraMap ℤ_[l] ℚ_[l] x‖ = ‖x‖ := fun x => by
    rw [PadicInt.algebraMap_apply, PadicInt.norm_def]
  -- equal degrees, from `F = l`
  have hdeg : P.natDegree = Q.natDegree := by
    have h := norm_resultant_eq_of_int hp hpl hP hQ H (C (l : ℤ_[l]))
    rw [resultant_C_right, resultant_C_right, hP.coeff_natDegree, hQ.coeff_natDegree, one_pow, one_mul,
      one_mul, norm_pow, norm_pow, PadicInt.norm_p] at h
    have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
    exact pow_right_injective₀ (inv_pos.mpr (zero_lt_one.trans hl1)) (inv_lt_one_of_one_lt₀ hl1).ne h
  -- clear denominators
  obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map (M := nonZeroDivisors ℤ_[l])
    (S := ℚ_[l]) G
  generalize IsLocalization.integerNormalization (nonZeroDivisors ℤ_[l]) G = G' at hb
  have hb0 : algebraMap ℤ_[l] ℚ_[l] b ≠ 0 :=
    (map_ne_zero_iff _ hι).mpr (nonZeroDivisors.coe_ne_zero b)
  have hG' : G'.map (algebraMap ℤ_[l] ℚ_[l]) = C (algebraMap ℤ_[l] ℚ_[l] b) * G := by
    rw [hb, ← algebraMap_smul ℚ_[l] (b : ℤ_[l]) G, smul_eq_C_mul]
  have key : ∀ S : ℤ_[l][X], ‖resultant S G'‖ =
      ‖algebraMap ℤ_[l] ℚ_[l] b‖ ^ S.natDegree * ‖resultant (S.map (algebraMap ℤ_[l] ℚ_[l])) G‖ := by
    intro S
    have e1 : resultant (S.map (algebraMap ℤ_[l] ℚ_[l])) (G'.map (algebraMap ℤ_[l] ℚ_[l])) =
        algebraMap ℤ_[l] ℚ_[l] (resultant S G') := by
      rw [natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι, resultant_map_map]
    have e2 : resultant (S.map (algebraMap ℤ_[l] ℚ_[l])) (G'.map (algebraMap ℤ_[l] ℚ_[l])) =
        (algebraMap ℤ_[l] ℚ_[l] b) ^ S.natDegree * resultant (S.map (algebraMap ℤ_[l] ℚ_[l])) G := by
      rw [hG', natDegree_C_mul hb0, resultant_C_mul_right, natDegree_map_eq_of_injective hι]
    rw [← hnorm, ← e1, e2, norm_mul, norm_pow]
  have h := norm_resultant_eq_of_int hp hpl hP hQ H G'
  rw [key, key, hdeg] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hb0)) h

namespace DegreeData

end DegreeData

end RamanujanPetersson.JacAlg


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

omit [Fact l.Prime] in
theorem h1inj_of_injective (hinj : Function.Injective (tateMap hdiv b1 hb1 1)) :
    ∀ d : Fin s → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i := by
  intro d hd i
  have h0 : tateMap hdiv b1 hb1 1 (fun i => (d i : ZMod (l ^ 1))) = tateMap hdiv b1 hb1 1 0 := by
    rw [tateMap_intCast, tateBasis_one, hd, map_zero]
  have := congrFun (hinj h0) i
  rw [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  simpa using this

end Gen

section Spec

end Spec

end RamanujanPetersson.CoreB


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

variable {ρ : Representation R G P} {σ : Representation R G Q}

lemma IsEquivariant.apply {f : P →ₗ[R] Q} (hf : IsEquivariant ρ σ f) (g : G) (x : P) :
    f (ρ g x) = σ g (f x) := LinearMap.congr_fun (hf g) x

lemma isEquivariant_id : IsEquivariant ρ ρ LinearMap.id := fun _ => by
  rw [LinearMap.id_comp, LinearMap.comp_id]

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

/-- Right multiplication on cocycle values (the right `Λ[Gf]`-module structure of `E`). -/
def eMul (b : MonoidAlgebra Λ Gf) : Z1 (regRep Λ π) Γ →ₗ[Λ] Z1 (regRep Λ π) Γ :=
  z1Map (regRep Λ π) (regRep Λ π) Γ (LinearMap.mulRight Λ b) (mulRight_regRep π b)

theorem eMul_apply (b : MonoidAlgebra Λ Gf) (c : Z1 (regRep Λ π) Γ) (g : Γ) :
    (eMul π Γ b c : Γ → MonoidAlgebra Λ Gf) g = (c : Γ → MonoidAlgebra Λ Gf) g * b := rfl

/-- `Gf` acting on `E = Z¹(Γ; Λ[Gf])` by right multiplication by `h⁻¹` on values. -/
def eRep : Representation Λ Gf (Z1 (regRep Λ π) Γ) where
  toFun h := eMul π Γ (single h⁻¹ 1)
  map_one' := by
    refine LinearMap.ext fun c => Subtype.ext (funext fun g => ?_)
    show (c : Γ → MonoidAlgebra Λ Gf) g * single 1⁻¹ 1 = (c : Γ → MonoidAlgebra Λ Gf) g
    rw [inv_one, ← one_def, mul_one]
  map_mul' x y := by
    refine LinearMap.ext fun c => Subtype.ext (funext fun g => ?_)
    show (c : Γ → MonoidAlgebra Λ Gf) g * single (x * y)⁻¹ 1 =
      (c : Γ → MonoidAlgebra Λ Gf) g * single y⁻¹ 1 * single x⁻¹ 1
    rw [mul_assoc, single_mul_single, mul_inv_rev, one_mul]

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

theorem evalZ1_apply (m : M) (c : Z1 (regRep Λ π) Γ) (g : Γ) :
    (evalZ1 π Γ τ m c : Γ → M) g = τ.asAlgebraHom ((c : Γ → MonoidAlgebra Λ Gf) g) m := rfl

/-- `c ⊗ m ↦ (g ↦ c(g) · m)` on `E ⊗[Λ] M`. -/
def phi0 : Z1 (regRep Λ π) Γ ⊗[Λ] M →ₗ[Λ] Z1 (τ.comp π) Γ :=
  TensorProduct.lift (LinearMap.mk₂ Λ (fun c m => evalZ1 π Γ τ m c)
    (fun c c' m => map_add _ c c') (fun r c m => map_smul _ r c)
    (fun c m m' => Subtype.ext (funext fun g =>
      map_add (τ.asAlgebraHom ((c : Γ → MonoidAlgebra Λ Gf) g)) m m'))
    (fun r c m => Subtype.ext (funext fun g =>
      map_smul (τ.asAlgebraHom ((c : Γ → MonoidAlgebra Λ Gf) g)) r m)))

theorem eMul_add (a b : MonoidAlgebra Λ Gf) (D : Z1 (regRep Λ π) Γ) :
    eMul π Γ (a + b) D = eMul π Γ a D + eMul π Γ b D :=
  Subtype.ext (funext fun g => mul_add ((D : Γ → MonoidAlgebra Λ Gf) g) a b)

theorem eMul_smul (r : Λ) (a : MonoidAlgebra Λ Gf) (D : Z1 (regRep Λ π) Γ) :
    eMul π Γ (r • a) D = r • eMul π Γ a D :=
  Subtype.ext (funext fun g => mul_smul_comm r ((D : Γ → MonoidAlgebra Λ Gf) g) a)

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N] (ρ : Representation k G M) (σ : Representation k G N) (Γ : Subgroup G) {S : Type}

variable (hρ : IsOpen (ρ.ker : Set G))

theorem cx0_apply (m : M) : cx0 ρ Γ S hρ m = (cob ρ hρ Γ m, fun _ => m) := rfl

end Generic

section Model

end Model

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

instance instFreeTri [Module.Free R V0] [Module.Free R V1] [Module.Free R V2] :
    ∀ i, Module.Free R (Tri V0 V1 V2 i)
  | 0 => inferInstanceAs (Module.Free R V0)
  | 1 => inferInstanceAs (Module.Free R V1)
  | 2 => inferInstanceAs (Module.Free R V2)
  | _ + 3 => inferInstanceAs (Module.Free R PUnit)

end Tri

section Local

end Local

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

end Conj

section Frob

end Frob

section Model

end Model

section TriMap

variable {R : Type} [CommRing R] {G : Type} [Group G] {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1]
  [AddCommGroup V2] [Module R V0] [Module R V1] [Module R V2]

/-- Termwise endomorphism of `Tri V0 V1 V2` (zero on the zero terms). -/
def triMap (f0 : V0 →ₗ[R] V0) (f1 : V1 →ₗ[R] V1) (f2 : V2 →ₗ[R] V2) :
    ∀ i, Tri V0 V1 V2 i →ₗ[R] Tri V0 V1 V2 i
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | _ + 3 => 0

end TriMap

end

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

theorem cx0_fst_apply' {ρ : Representation Λ G M} (hρ : IsOpen (ρ.ker : Set G)) (m : M) (g : Γ) :
    ((cx0 ρ Γ S hρ m).1 : Γ → M) g = ρ g m - m := rfl

theorem cx0_snd_apply' {ρ : Representation Λ G M} (hρ : IsOpen (ρ.ker : Set G)) (m : M) (s : S) :
    (cx0 ρ Γ S hρ m).2 s = m := rfl

/-- `P²` is a product of submodules: fix the `AddCommGroup` of `P² ⊗ M`. -/
instance instAddCommGroupTensorP2 : AddCommGroup (((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) ⊗[Λ] M) :=
  TensorProduct.addCommGroup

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type} (hρ : IsOpen (ρ.ker : Set G))

variable (S) in
/-- `H⁰(K(M)) = 0` for nonempty `S`: `d⁰` is injective. -/
theorem cx0_injective [Nonempty S] : Function.Injective (cx0 ρ Γ S hρ) := fun _ _ h =>
  congrArg (fun p : Z1 ρ Γ × (S → M) => p.2 (Classical.arbitrary S)) h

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

variable {Γ : Type*} [Mul Γ] [TopologicalSpace Γ] {N : ℕ} [NeZero N] {θ : Γ → ZMod N}
  {M : Type*} [AddCommGroup M] (hM : ∀ m : M, N • m = 0)

include hM in
/-- **T9.** If every locally constant homomorphism `Γ → ℤ/N` is a multiple of `θ` and `θ σ₀ = 1`, then every locally
constant homomorphism `χ : Γ → M` to an abelian group killed by `N` is `σ ↦ (θ σ).val • χ σ₀`. -/
theorem eq_val_nsmul_of_gen {σ₀ : Γ} (hθ : θ σ₀ = 1)
    (hgen : ∀ χ : Γ → ZMod N, IsLocallyConstant χ → (∀ σ τ, χ (σ * τ) = χ σ + χ τ) →
      ∃ k : ZMod N, ∀ σ, χ σ = k * θ σ)
    (χ : Γ → M) (hχc : IsLocallyConstant χ) (hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ) (σ : Γ) :
    χ σ = (θ σ).val • χ σ₀ := by
  classical
  rw [← sub_eq_zero]
  refine CharacterModule.eq_zero_of_character_apply fun c => ?_
  have hex : ∀ σ, ∃ k : ZMod N, toQCircle N k = c (χ σ) := fun σ =>
    exists_toQCircle_eq N (by rw [← map_nsmul, hM, map_zero])
  let g : AddCircle (1 : ℚ) → ZMod N := fun y => if h : ∃ k, toQCircle N k = y then h.choose else 0
  have hg : ∀ σ, toQCircle N (g (c (χ σ))) = c (χ σ) := fun σ => by
    simp only [g, dif_pos (hex σ)]
    exact (hex σ).choose_spec
  have hgc : IsLocallyConstant (fun σ => g (c (χ σ))) := hχc.comp (fun m => g (c m))
  have hgm : ∀ σ τ, g (c (χ (σ * τ))) = g (c (χ σ)) + g (c (χ τ)) := fun σ τ =>
    toQCircle_injective N (by rw [map_add, hg, hg, hg, hχ, map_add])
  obtain ⟨k, hk⟩ := hgen _ hgc hgm
  have e : ∀ τ, c (χ τ) = (θ τ).val • toQCircle N k := fun τ => by
    rw [← hg τ, hk τ, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  have e0 : c (χ σ₀) = toQCircle N k := by
    rw [← hg σ₀, hk σ₀, hθ, mul_one]
  rw [map_sub, map_nsmul, e σ, e0, sub_self]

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

theorem resK_lc (Δ K : Subgroup G) (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1) (e : Z1 (regRep Λ π) Δ) :
    IsLocallyConstant (resK π Δ K hK e) :=
  ((mem_Z1 _ _ _).1 e.2).1.comp_continuous (continuous_subtype_val.subtype_mk _)

theorem resK_add (Δ K : Subgroup G) (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1) (e : Z1 (regRep Λ π) Δ)
    (a b : K) : resK π Δ K hK e (a * b) = resK π Δ K hK e a + resK π Δ K hK e b := by
  have hc := ((mem_Z1 _ _ _).1 e.2).2 ⟨a, ((hK a).1 a.2).1⟩ ⟨b, ((hK b).1 b.2).1⟩
  have ha : ∀ x, regRep Λ π (a : G) x = x := fun x => by
    rw [regRep_apply, ((hK a).1 a.2).2, ← one_def, one_mul]
  exact hc.trans (congrArg (fun z => (e : Δ → MonoidAlgebra Λ Gf) ⟨a, ((hK a).1 a.2).1⟩ + z) (ha _))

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

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

theorem gB0_inv (g : Γ) : gB0 π Γ τ ∘ₗ ((regRep Λ π).comp Γ.subtype) g = gB0 π Γ τ := by
  refine LinearMap.ext fun a => LinearMap.ext fun m => ?_
  rw [LinearMap.comp_apply, regRepΓ_apply, gB0_apply, gB0_apply, map_mul, Module.End.mul_apply,
    Representation.asAlgebraHom_single_one]
  exact Coinvariants.mk_self_apply ((τ.comp π).comp Γ.subtype) g _

end CoinvG

end

end PerfectCx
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

end Nrm

section Lft

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [hΓ : Γ.Normal]

/-- Left multiplication by `π ψ` on `A_Γ`. -/
def lftΓ (ψ : G) : AΓ (Λ := Λ) π Γ →ₗ[Λ] AΓ (Λ := Λ) π Γ :=
  Coinvariants.lift _ (Coinvariants.mk _ ∘ₗ LinearMap.mulLeft Λ (single (π ψ) (1 : Λ))) fun g =>
    LinearMap.ext fun a => by
      have hg : ψ * (g : G) * ψ⁻¹ ∈ Γ := hΓ.conj_mem _ g.2 ψ
      have h := Coinvariants.mk_self_apply ((regRep Λ π).comp Γ.subtype) ⟨_, hg⟩ (single (π ψ) (1 : Λ) * a)
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← h]
      congr 1
      show single (π ψ) (1 : Λ) * (single (π g) 1 * a) = single (π (ψ * g * ψ⁻¹)) 1 * (single (π ψ) 1 * a)
      simp only [← mul_assoc, single_mul_single, one_mul, map_mul, map_inv, inv_mul_cancel_right]

end Lft

section Frob

namespace ResHyp

end ResHyp

end Frob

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

/-- The unit-derivative hypothesis makes `G` separable over `K`. -/
theorem ud_separable {G : A[X]} (u : Aˣ)
    (hu : ∀ y : AlgebraicClosure K, aeval y G = 0 →
      y * aeval y (derivative G) = algebraMap A (AlgebraicClosure K) (u : A)) :
    (G.map (algebraMap A K)).Separable := by
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).2 fun y => ?_
  by_cases hy : aeval y (G.map (algebraMap A K)) = 0
  · right
    rw [aeval_map_algebraMap] at hy
    rw [derivative_map, aeval_map_algebraMap]
    intro h0
    have h := hu y hy
    rw [h0, mul_zero] at h
    exact (u.isUnit.map (algebraMap A (AlgebraicClosure K))).ne_zero h.symm
  · exact Or.inl hy

end Unr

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

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]

/-- Additive form on `A`: `v_Q(c) = |I| · k` for a nonzero `c ∈ A`. -/
theorem exists_adicAdd_algebraMap_eq (c : A) (hc : c ≠ 0) :
    ∃ k : ℤ, adicAdd Q (algebraMap S L (algebraMap A S c)) =
      (((Nat.card (Q.asIdeal.inertia H) : ℤ) * k : ℤ) : WithTop ℤ) := by
  have hc' : algebraMap S L (algebraMap A S c) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective S L)]
    exact (FaithfulSMul.algebraMap_injective A S).ne_iff' (map_zero _) |>.2 hc
  refine ⟨-log ((Q.under A).intValuation c), ?_⟩
  rw [adicAdd_apply, negLogV_of_ne Q hc', HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_algebraMap_eq_pow H Q c, log_pow, nsmul_eq_mul]
  congr 1
  ring

end Core

end RamanujanPetersson.Swan

end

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

/-! ## Degree 1: surjectivity (the Shapiro lift) -/

variable {Γ H} (R : CosetReps Γ H)

variable (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ)

/-- The Shapiro lift of a cochain `a` on `Γ ∩ H` to a cochain on `Γ` with values in `f_* M`. -/
def liftZ1 (a : geoU Γ H → M) (γ : Γ) : coindV H.subtype σ :=
  coindOf Γ H σ hcov (liftVal σ R a γ) (liftVal_equiv σ R a γ)

theorem liftZ1_apply (a : geoU Γ H → M) (γ y : Γ) :
    ((liftZ1 σ R hcov a γ : coindV H.subtype σ) : G → M) y = liftVal σ R a γ y :=
  coindOf_apply Γ H σ hcov _ (liftVal_equiv σ R a γ) y

theorem liftZ1_cocycle {a : geoU Γ H → M} (ha : a ∈ Z1 σ (geoU Γ H)) (γ₁ γ₂ : Γ) :
    liftZ1 σ R hcov a (γ₁ * γ₂) = liftZ1 σ R hcov a γ₁ + pushRep H σ γ₁ (liftZ1 σ R hcov a γ₂) := by
  refine coind_ext_Γ Γ H σ hcov fun y => ?_
  change _ = ((liftZ1 σ R hcov a γ₁ : coindV H.subtype σ) : G → M) y +
    ((liftZ1 σ R hcov a γ₂ : coindV H.subtype σ) : G → M) ((y * γ₁ : Γ) : G)
  rw [liftZ1_apply, liftZ1_apply, liftZ1_apply]
  simp only [liftVal]
  rw [← mul_assoc, R.eta_mul (R.r y * γ₁) γ₂, R.r_r_mul, ((mem_Z1 _ _ a).mp ha).2, map_add,
    R.eta_mul y γ₁, Subgroup.coe_mul, map_mul]
  rfl

theorem liftZ1_isLocallyConstant [IsTopologicalGroup G] (hHo : IsOpen (H : Set G)) {a : geoU Γ H → M}
    (ha : a ∈ Z1 σ (geoU Γ H)) : IsLocallyConstant (liftZ1 σ R hcov a) := by
  obtain ⟨O, hOo, h1O, hO⟩ : ∃ O : Set G, IsOpen O ∧ (1 : G) ∈ O ∧
      ∀ w : geoU Γ H, ((w : H) : G) ∈ O → a w = 0 := by
    have hW : IsOpen (a ⁻¹' {0}) := ((mem_Z1 _ _ a).mp ha).1 {0}
    obtain ⟨O1, hO1, hO1eq⟩ := isOpen_induced_iff.mp hW
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp hO1
    refine ⟨O, hO, ?_, fun w hw => ?_⟩
    · have h1 : (1 : geoU Γ H) ∈ a ⁻¹' {0} := by
        simp [Z1_one σ (geoU Γ H) ha]
      rw [← hO1eq] at h1
      have h2 : ((1 : geoU Γ H) : H) ∈ O1 := h1
      rw [← hOeq] at h2
      exact h2
    · have h2 : (w : H) ∈ O1 := by rw [← hOeq]; exact hw
      have h3 : w ∈ a ⁻¹' {0} := by rw [← hO1eq]; exact h2
      exact h3
  rw [IsLocallyConstant.iff_exists_open]
  intro γ₀
  refine ⟨⋂ z ∈ Set.range R.r,
      (fun γ : Γ => (z : G) * ((γ₀ : G)⁻¹ * γ) * (z : G)⁻¹) ⁻¹' (O ∩ H), ?_, ?_, fun γ hγ => ?_⟩
  · exact R.fin.isOpen_biInter fun z _ => (hOo.inter hHo).preimage (by fun_prop)
  · simp only [Set.mem_iInter, Set.mem_preimage]
    intro z _
    rw [inv_mul_cancel, mul_one, mul_inv_cancel]
    exact Set.mem_inter h1O H.one_mem
  · refine coind_ext_Γ Γ H σ hcov fun y => ?_
    rw [liftZ1_apply, liftZ1_apply]
    have hv := Set.mem_iInter₂.mp hγ _ ⟨R.r y * γ₀, rfl⟩
    have hη0 := R.mem (R.r y * γ₀)
    have hzv : (R.r (R.r y * γ₀) : G) * ((γ₀ : G)⁻¹ * γ) * (R.r (R.r y * γ₀) : G)⁻¹ ∈ Γ :=
      Γ.mul_mem (Γ.mul_mem (R.r (R.r y * γ₀)).2 (Γ.mul_mem (Γ.inv_mem γ₀.2) γ.2))
        (Γ.inv_mem (R.r (R.r y * γ₀)).2)
    let w : geoU Γ H := ⟨⟨_, hv.2⟩, Subgroup.mem_subgroupOf.mpr hzv⟩
    have hw : a w = 0 := hO w hv.1
    have hrz : R.r (R.r y * γ) = R.r (R.r y * γ₀) := R.coset _ _ (by
      have e : ((R.r y * γ : Γ) : G) * ((R.r y * γ₀ : Γ) : G)⁻¹ =
          (((R.r y * γ₀ : Γ) : G) * (R.r (R.r y * γ₀) : G)⁻¹) *
          ((R.r (R.r y * γ₀) : G) * ((γ₀ : G)⁻¹ * γ) * (R.r (R.r y * γ₀) : G)⁻¹) *
          (((R.r y * γ₀ : Γ) : G) * (R.r (R.r y * γ₀) : G)⁻¹)⁻¹ := by
        push_cast; group
      rw [e]; exact H.mul_mem (H.mul_mem hη0 hv.2) (H.inv_mem hη0))
    have heta : R.eta (R.r y * γ) = R.eta (R.r y * γ₀) * w := by
      refine Subtype.ext (Subtype.ext ?_)
      change ((R.r y * γ : Γ) : G) * (R.r (R.r y * γ) : G)⁻¹ =
        (((R.r y * γ₀ : Γ) : G) * (R.r (R.r y * γ₀) : G)⁻¹) *
        ((R.r (R.r y * γ₀) : G) * ((γ₀ : G)⁻¹ * γ) * (R.r (R.r y * γ₀) : G)⁻¹)
      rw [hrz]; push_cast; group
    simp only [liftVal, heta, ((mem_Z1 _ _ a).mp ha).2, hw, map_zero, add_zero]

theorem resEv_liftZ1 (a : geoU Γ H → M) (h : geoU Γ H) : resEv Γ H σ (liftZ1 σ R hcov a) h = a h := by
  have hr1 : R.r (geoToΓ Γ H h) = 1 :=
    (R.coset 1 _ (by simpa using (h : H).2)).trans R.one
  have e1 : R.eta 1 = 1 := by
    refine Subtype.ext (Subtype.ext ?_)
    change ((1 : Γ) : G) * (R.r 1 : G)⁻¹ = 1
    rw [R.one]; simp
  have e2 : R.eta (R.r 1 * geoToΓ Γ H h) = h := by
    refine Subtype.ext (Subtype.ext ?_)
    change ((R.r 1 * geoToΓ Γ H h : Γ) : G) * (R.r (R.r 1 * geoToΓ Γ H h) : G)⁻¹ = ((h : H) : G)
    rw [R.one, one_mul, hr1]; simp
  rw [resEv_apply, show (1 : G) = ((1 : Γ) : G) from rfl, liftZ1_apply]
  simp only [liftVal, e1, e2, OneMemClass.coe_one, map_one]
  rfl

end

end CurveCoh
end RamanujanPetersson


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

theorem degD_finset_sum {ι' : Type*} (d : Data Fq L ιL) (s : Finset ι') (f : ι' → ιL →₀ ℤ) :
    d.degD (∑ i ∈ s, f i) = ∑ i ∈ s, d.degD (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, d.degD_add, ih]

end Cotrace

end RamanujanPetersson.GOS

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

instance infChart_isFractionRing : IsFractionRing (infChart Fq L) L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc Fq) L

end InfChart

section SwanInf

end SwanInf

end GalCover

end RamanujanPetersson

end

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

theorem galExt_apply (σ : IntermediateField.extendScalars h ≃ₐ[E] IntermediateField.extendScalars h) (x : M) :
    ((galExt h σ x : M) : Ω) = (σ (eExt h x) : Ω) := rfl

theorem galExt_injective : Function.Injective (galExt h) := by
  intro σ τ hστ
  ext x
  exact congrArg (fun ρ : M ≃ₐ[K] M => ((ρ ((eExt h).symm x) : M) : Ω)) hστ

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

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

theorem pi1geo_pow (q : ℕ) {d : ℕ} (hd : 0 < d) : pi1geo A K (q ^ d) = pi1geo A K q := by
  ext σ
  rw [mem_pi1geo, mem_pi1geo]
  simp only [isConst_pow_iff q hd]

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

variable [Fintype Gf]

/-- **`H_ω ⊓ π₁^geo = π₁^geo ⊓ ker π`** (`hHΓ` of BlockIso / BlockCone2). -/
theorem mem_blkH_geo_iff {q m : ℕ} (hq2 : 2 ≤ q) (hm : 0 < m)
    (hg : ∀ x : maxUnram A K, IsConst q x → g⁻¹ x = x ^ (q ^ m))
    [NeZero ((q ^ m) ^ Fintype.card Gf - 1)] (hζ : IsPrimitiveRoot ζ ((q ^ m) ^ Fintype.card Gf - 1))
    {x : Pi1 A K} (hx : x ∈ pi1geo A K q) : x ∈ blkH π g ζ hζ ↔ π x = 1 := by
  have hr : 0 < Fintype.card Gf := Fintype.card_pos
  have hζc : IsConst q ζ := isConst_zeta (Gf := Gf) hq2 hm hζ
  have hxζ : x ζ = ζ := (mem_pi1geo A K q x).1 hx ζ hζc
  constructor
  · intro hmem
    obtain ⟨k, hk1, hk2⟩ := (mem_blkH π g ζ hζ).1 hmem
    have h1 : (g ^ k) ζ = ζ := hk2.symm.trans hxζ
    have h2 := gpow_fix_natAbs g ζ k h1
    rw [ginv_pow_apply g ζ hg hζc] at h2
    have h3 : Fintype.card Gf ∣ k.natAbs :=
      dvd_of_pow_fix (le_trans hq2 (Nat.le_self_pow hm.ne' q)) hr hζ h2
    obtain ⟨t, ht⟩ := h3
    have hp : π g ^ k.natAbs = 1 := by rw [ht, pow_mul, pow_card_eq_one, one_pow]
    rw [hk1]
    rcases Int.natAbs_eq k with h | h
    · rw [h, zpow_natCast, hp]
    · rw [h, zpow_neg, zpow_natCast, hp, inv_one]
  · intro h1
    exact (mem_blkH π g ζ hζ).2 ⟨0, by rw [h1, zpow_zero], by rw [zpow_zero, AlgEquiv.one_apply, hxζ]⟩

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

/-- `b_s(h x g) = h (b_s(x) + c(g)(x))` for a relative cocycle `(c, b)`, `h ∈ Γ ∩ H`, `g ∈ I s`. -/
theorem Z1c_coind_bdry {p : (Γ → coindV H.subtype σ) × (S → coindV H.subtype σ)}
    (hp : p ∈ Z1c (pushRep H σ) Γ I) (s : S) (h : geoU Γ H) (x g y : Γ) (hg : (g : G) ∈ I s)
    (hy : (y : G) = ((h : H) : G) * x * g) :
    ((p.2 s : coindV H.subtype σ) : G → M) y =
      σ (h : H) (((p.2 s : coindV H.subtype σ) : G → M) x + ((p.1 g : coindV H.subtype σ) : G → M) x) := by
  rw [Z1c_coind_cone Γ H σ I hp s g hg, hy, mul_assoc, coind_mul_apply]
  congr 1
  abel

/-! ## The map -/

theorem resEvc_mem_Z1c (hJ : InertiaLift Γ H I J π xT)
    {p : (Γ → coindV H.subtype σ) × (S → coindV H.subtype σ)} (hp : p ∈ Z1c (pushRep H σ) Γ I) :
    resEvc Γ H σ π xT p ∈ Z1c σ (geoU Γ H) J := by
  have hz : p.1 ∈ Z1 (pushRep H σ) Γ := ((mem_Z1c _ _ _ p).mp hp).1
  refine (mem_Z1c _ _ _ _).mpr ⟨resEv_mem_Z1 Γ H σ hz, fun t h hh => ?_⟩
  have hgI := (hJ t h).mp hh
  have hgΓ : (xT t : G)⁻¹ * ((h : H) : G) * xT t ∈ Γ :=
    Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (xT t).2) (Subgroup.mem_subgroupOf.mp h.2)) (xT t).2
  obtain ⟨g, hgdef⟩ : ∃ g : Γ, (g : G) = (xT t : G)⁻¹ * ((h : H) : G) * xT t := ⟨⟨_, hgΓ⟩, rfl⟩
  have hgI' : (g : G) ∈ I (π t) := hgdef ▸ hgI
  have hhx : ((h : H) : G) * xT t = (xT t : G) * g := by rw [hgdef]; group
  have hyy : geoToΓ Γ H h * xT t = xT t * g := Subtype.ext hhx
  have e1 := Z1_coind_apply Γ H σ hz (geoToΓ Γ H h) (xT t) 1
  rw [hyy, one_mul, geoToΓ_coe, coind_apply_of_mem, Z1_coind_apply Γ H σ hz (xT t) g 1, one_mul] at e1
  have e3 := Z1c_coind_cone Γ H σ I hp (π t) g hgI' (xT t)
  rw [← hhx, coind_mul_apply] at e3
  have e4 : ((p.1 (geoToΓ Γ H h) : coindV H.subtype σ) : G → M) 1 =
      ((p.1 (xT t) : coindV H.subtype σ) : G → M) 1 + ((p.1 g : coindV H.subtype σ) : G → M) (xT t) -
        σ (h : H) (((p.1 (xT t) : coindV H.subtype σ) : G → M) 1) := eq_sub_of_add_eq e1.symm
  show ((p.1 (geoToΓ Γ H h) : coindV H.subtype σ) : G → M) 1 =
    σ (h : H) (((p.2 (π t) : coindV H.subtype σ) : G → M) (xT t) -
      ((p.1 (xT t) : coindV H.subtype σ) : G → M) 1) -
    (((p.2 (π t) : coindV H.subtype σ) : G → M) (xT t) - ((p.1 (xT t) : coindV H.subtype σ) : G → M) 1)
  rw [map_sub, e4, e3]
  abel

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

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {K}

/-- The finiteness hypothesis `hfin` of the point counts, from a finite image of `u`. -/
theorem hfin_gen {A B Ω : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Field Ω]
    (u : A →+* Ω) (hfinu : (Set.range u).Finite) :
    ∀ w' : B →+* Ω, w'.comp (algebraMap A B) = u → Finite (B ⧸ RingHom.ker w') := fun w' hw' =>
  finite_quot_ker w' (by rw [hw']; exact hfinu)

section RFix

end RFix

section Hyp

end Hyp

end PtE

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

variable {R : Type} [CommRing R] {V0 V1 V2 W0 W1 W2 : Type} [AddCommGroup V0] [AddCommGroup V1]
  [AddCommGroup V2] [AddCommGroup W0] [AddCommGroup W1] [AddCommGroup W2] [Module R V0] [Module R V1]
  [Module R V2] [Module R W0] [Module R W1] [Module R W2]

/-- Termwise map `Tri V0 V1 V2 → Tri W0 W1 W2` (zero on the zero terms). -/
def tri2Map (f0 : V0 →ₗ[R] W0) (f1 : V1 →ₗ[R] W1) (f2 : V2 →ₗ[R] W2) :
    ∀ i, Tri V0 V1 V2 i →ₗ[R] Tri W0 W1 W2 i
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | _ + 3 => 0

end Tri2

section Cone

end Cone

section Free

end Free

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H2Tot =====
section

/-!
# S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius

Given a `ResHyp` `H` (E4S), `H.cokResEquiv : H²K(PC) = coker d¹ ≃ A_Γ = Λ[Gf]_Γ` carries
* the block projection `h2PB ω` to `eBΓ ω` (`eB ω` on `A_Γ`): `cok_h2PB` (via `h2PB_Psi`, checked on `resQ`);
* the twisted Frobenius `h2Op γ ψ^m` to `rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m`: `cokE_h2R`, `h2Op_eq`, `frobH2K_pow`,
  `cokE_frob_pow` (under the hypotheses of `cokResEquiv_frob`; `cokE` = `cokResEquiv` on `H2K`);
* headline `trace_h2_tot`: `Tr(h2PB ω ∘ h2Op γ ψ^m | H²K(PC)) = Tr(eBΓ ω ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section Tot

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S] {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)] (H : ResHyp Λ π Γ I)

variable (Λ π Γ) in
/-- `eB ω` on `A_Γ = Λ[Gf]_Γ`. -/
def eBΓ (ω : Blk (Γ.map π)) : AΓ (Λ := Λ) π Γ →ₗ[Λ] AΓ (Λ := Λ) π Γ :=
  Coinvariants.lift _ (Coinvariants.mk _ ∘ₗ eB (Γ.map π) ω) fun g => LinearMap.ext fun a => by
    show Coinvariants.mk _ (eB (Γ.map π) ω (regRep Λ π (g : G) a)) = Coinvariants.mk _ (eB (Γ.map π) ω a)
    rw [eB_regRep π Γ ω g.2 a]
    exact Coinvariants.mk_self_apply ((regRep Λ π).comp Γ.subtype) g (eB (Γ.map π) ω a)

section Op

end Op

end Tot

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

variable (Λ) in
/-- `r ↦ r [a]`. -/
def jΓ (a : Gf) : Λ →ₗ[Λ] AΓ (Λ := Λ) π Γ :=
  LinearMap.toSpanSingleton Λ _ (Coinvariants.mk _ (single a 1))

/-- `[x] = [a]` in `A_Γ` when `x` and `a` lie in the same block. -/
theorem mk_single_eq {a x : Gf} (h : blk (Γ.map π) x = blk (Γ.map π) a) (r : Λ) :
    (Coinvariants.mk ((regRep Λ π).comp Γ.subtype) (single x r) : AΓ (Λ := Λ) π Γ) =
      Coinvariants.mk _ (single a r) := by
  obtain ⟨g, hg, hgx⟩ := Subgroup.mem_map.1 ((blk_eq_iff (Γ.map π)).1 h.symm)
  have e : single x r = ((regRep Λ π).comp Γ.subtype) ⟨g, hg⟩ (single a r) := by
    show single x r = single (π g) 1 * single a r
    rw [single_mul_single, one_mul, hgx, inv_mul_cancel_right]
  rw [e]
  exact Coinvariants.mk_self_apply _ _ _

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

/-- `Tr φ = Tr(φ | Q) + Tr(φ | P ⧸ Q)` for `Q` stable under `φ`, `P` free finite and `P ⧸ Q` free finite over a local
ring. -/
theorem trace_eq_restrict_add_quot [IsLocalRing R] [Module.Free R P] [Module.Finite R P] [Module.Finite R (P ⧸ Q)]
    (φ : P →ₗ[R] P) (hQ : ∀ x ∈ Q, φ x ∈ Q) :
    trace R P φ = trace R Q (φ.restrict hQ) + trace R (P ⧸ Q) (Q.mapQ Q φ fun x hx => hQ x hx) := by
  obtain ⟨s, hs⟩ := exists_sec Q
  obtain ⟨_, _⟩ := sub_free_finite Q
  exact trace_split (retr_subtype Q hs) hs (subtype_retr_add Q hs) (LinearMap.ext fun q => rfl)
    (LinearMap.ext fun x => rfl)

end Quot

section Euler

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

/-- `Z¹_c` transported along `e`: `(c, m) ↦ (c ∘ e⁻¹, m)`. -/
def z1cTr (h : Intw ρ₁ ρ₂ e) (hI : IntwI I₁ I₂ e) : Z1c ρ₁ Δ₁ I₁ ≃ₗ[k] Z1c ρ₂ Δ₂ I₂ where
  toFun p := ⟨((p : (Δ₁ → M) × (S → M)).1 ∘ e.symm, (p : (Δ₁ → M) × (S → M)).2), z1c_comp h.symm hI.symm p.2⟩
  invFun p := ⟨((p : (Δ₂ → M) × (S → M)).1 ∘ e, (p : (Δ₂ → M) × (S → M)).2), z1c_comp h hI p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (Prod.ext (comp_comp_symm (e := e) _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (comp_symm_comp (e := e) _) rfl)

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) [Γ.Normal] (σ : Representation k H M) {S T : Type} (I : S → Subgroup G) (π : T → S) (xT : T → Γ)

/-- Cocycle level: the cone Shapiro map intertwines the two cone Frobenius operators (exact equality). -/
theorem resEvc_twistc {p : (Γ → coindV H.subtype σ) × (S → coindV H.subtype σ)}
    (hp : p ∈ Z1c (pushRep H σ) Γ I) (ψ : H) (τ : S → S) (h : S → Γ) (τ' : T → T) (h' : T → geoU Γ H)
    (hM : FrobMatch Γ H I π xT ψ τ h τ' h') :
    resEvc Γ H σ π xT (twistc (pushRep H σ) Γ (ψ : G) τ h p) =
      twistc σ (geoU Γ H) ψ τ' h' (resEvc Γ H σ π xT p) := by
  have hz : p.1 ∈ Z1 (pushRep H σ) Γ := ((mem_Z1c _ _ _ p).mp hp).1
  refine Prod.ext (funext fun u => ?_) (funext fun t => ?_)
  · change ((p.1 (conjΓ Γ (ψ : G) (geoToΓ Γ H u)) : coindV H.subtype σ) : G → M) (1 * (ψ : G)) =
      σ ψ ((((p.1 (geoToΓ Γ H (conjΓ (geoU Γ H) ψ u))) : coindV H.subtype σ) : G → M) 1)
    rw [one_mul, coind_apply_of_mem]
    rfl
  · obtain ⟨hπ, hmem⟩ := hM t
    change ((p.2 (τ (π t)) : coindV H.subtype σ) : G → M) ((xT t : G) * (ψ : G) * (h (π t) : G)) -
        ((p.1 (h (π t)) : coindV H.subtype σ) : G → M) ((xT t : G) * (ψ : G)) -
        ((p.1 (conjΓ Γ (ψ : G) (xT t)) : coindV H.subtype σ) : G → M) (1 * (ψ : G)) =
      σ ψ (σ (h' t : H) (((p.2 (π (τ' t)) : coindV H.subtype σ) : G → M) (xT (τ' t)) -
          ((p.1 (xT (τ' t)) : coindV H.subtype σ) : G → M) 1) -
        ((p.1 (geoToΓ Γ H (h' t)) : coindV H.subtype σ) : G → M) 1)
    rw [hπ, one_mul]
    simp only [map_sub]
    have r1 : σ ψ (σ (h' t : H) (((p.2 (τ (π t)) : coindV H.subtype σ) : G → M) (xT (τ' t)))) =
        ((p.2 (τ (π t)) : coindV H.subtype σ) : G → M) ((ψ : G) * ((h' t : H) : G) * xT (τ' t)) := by
      rw [mul_assoc, coind_mul_apply, coind_mul_apply]
    have r2 : σ ψ (σ (h' t : H) (((p.1 (xT (τ' t)) : coindV H.subtype σ) : G → M) 1)) =
        ((p.1 (xT (τ' t)) : coindV H.subtype σ) : G → M) ((ψ : G) * ((h' t : H) : G)) := by
      rw [coind_mul_apply, coind_apply_of_mem]
    have r3 : σ ψ (((p.1 (geoToΓ Γ H (h' t)) : coindV H.subtype σ) : G → M) 1) =
        ((p.1 (geoToΓ Γ H (h' t)) : coindV H.subtype σ) : G → M) (ψ : G) :=
      (coind_apply_of_mem _ ψ).symm
    rw [r1, r2, r3]
    have hgΓ : (((h' t : H) : G) * (xT (τ' t) : G))⁻¹ *
        ((ψ : G)⁻¹ * (xT t : G) * (ψ : G) * (h (π t) : G)) ∈ Γ :=
      Γ.mul_mem (Γ.inv_mem (Γ.mul_mem (Subgroup.mem_subgroupOf.mp (h' t).2) (xT (τ' t)).2))
        (Γ.mul_mem (conjΓ Γ (ψ : G) (xT t)).2 (h (π t)).2)
    obtain ⟨g, hgdef⟩ : ∃ g : Γ, (g : G) = (((h' t : H) : G) * (xT (τ' t) : G))⁻¹ *
        ((ψ : G)⁻¹ * (xT t : G) * (ψ : G) * (h (π t) : G)) := ⟨⟨_, hgΓ⟩, rfl⟩
    have hg : (g : G) ∈ I (τ (π t)) := by rw [hgdef]; exact hmem
    -- (A) `c(ψ⁻¹ x_t ψ · h_s)(ψ) = c(ψ⁻¹ x_t ψ)(ψ) + c(h_s)(x_t ψ)`
    have eA := Z1_coind_apply Γ H σ hz (conjΓ Γ (ψ : G) (xT t)) (h (π t)) (ψ : G)
    have e1 : (ψ : G) * ((conjΓ Γ (ψ : G) (xT t) : Γ) : G) = (xT t : G) * ψ := by
      rw [conjΓ_val]; group
    rw [e1] at eA
    -- (B) `c(h'_t x_{τ' t})(ψ) = c(h'_t)(ψ) + c(x_{τ' t})(ψ h'_t)`
    have eB := Z1_coind_apply Γ H σ hz (geoToΓ Γ H (h' t)) (xT (τ' t)) (ψ : G)
    rw [geoToΓ_coe] at eB
    -- (C) `c(h'_t x_{τ' t} g)(ψ) = c(h'_t x_{τ' t})(ψ) + c(g)(ψ h'_t x_{τ' t})`
    have eC := Z1_coind_apply Γ H σ hz (geoToΓ Γ H (h' t) * xT (τ' t)) g (ψ : G)
    have hyy : geoToΓ Γ H (h' t) * xT (τ' t) * g = conjΓ Γ (ψ : G) (xT t) * h (π t) :=
      Subtype.ext (by simp only [Subgroup.coe_mul, geoToΓ_coe, conjΓ_val, hgdef]; group)
    have e2 : (ψ : G) * ((geoToΓ Γ H (h' t) * xT (τ' t) : Γ) : G) =
        (ψ : G) * ((h' t : H) : G) * xT (τ' t) := by
      rw [Subgroup.coe_mul, geoToΓ_coe, mul_assoc]
    rw [hyy, e2] at eC
    -- (D) the cone relation at `g ∈ I (τ s)`
    have eD := Z1c_coind_cone Γ H σ I hp (τ (π t)) g hg ((ψ : G) * ((h' t : H) : G) * xT (τ' t))
    have e3 : (ψ : G) * ((h' t : H) : G) * xT (τ' t) * g = (xT t : G) * ψ * h (π t) := by
      rw [hgdef]; group
    rw [e3] at eD
    have hQ := eq_sub_of_add_eq eA.symm
    rw [hQ, eC, eB, eD]
    abel

end Shap

/-! ## Ambient transport commutes with Frobenius -/

section Amb

open CupDuality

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

include hcov in
theorem sumMap_indH (g : G) : sumMap σ R (pushRep H σ g (indH σ hσ)) = 1 := by
  classical
  obtain ⟨h, γ, hg⟩ := hcov g⁻¹
  have hg' : g = (γ : G)⁻¹ * (h : G)⁻¹ := by rw [← mul_inv_rev, ← hg, inv_inv]
  have key : ∀ c ∈ R.fin.toFinset,
      ((pushRep H σ g (indH σ hσ) : coindV H.subtype σ) : G → k) c = if c = R.r γ then 1 else 0 := by
    intro c hc
    have hc' : c ∈ Set.range R.r := R.fin.mem_toFinset.mp hc
    have e : (c : G) * g ∈ H ↔ c = R.r γ := by
      rw [hg', ← mul_assoc, H.mul_mem_cancel_right (H.inv_mem h.2), cr_mem_iff R c γ hc']
    show ((indH σ hσ : coindV H.subtype σ) : G → k) ((c : G) * g) = _
    rw [indH_apply]
    simp only [e]
  rw [sumMap_apply, Finset.sum_congr rfl key, Finset.sum_ite_eq',
    if_pos (R.fin.mem_toFinset.mpr ⟨γ, rfl⟩)]

include hcov in
theorem coind_decomp (F : coindV H.subtype σ) :
    F = ∑ c ∈ R.fin.toFinset, (F : G → k) c • pushRep H σ ((c : G)⁻¹) (indH σ hσ) := by
  classical
  refine coind_ext_Γ Γ H σ hcov fun y => ?_
  rw [Submodule.coe_sum, Finset.sum_apply]
  have key : ∀ c ∈ R.fin.toFinset,
      (((F : G → k) c • pushRep H σ ((c : G)⁻¹) (indH σ hσ) : coindV H.subtype σ) : G → k) y =
        if c = R.r y then (F : G → k) c else 0 := by
    intro c hc
    have hc' : c ∈ Set.range R.r := R.fin.mem_toFinset.mp hc
    have e : (y : G) * (c : G)⁻¹ ∈ H ↔ c = R.r y := by
      rw [← cr_mem_iff R c y hc', ← H.inv_mem_iff, mul_inv_rev, inv_inv]
    show (F : G → k) c * ((indH σ hσ : coindV H.subtype σ) : G → k) ((y : G) * (c : G)⁻¹) = _
    rw [indH_apply]
    simp only [e, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq', if_pos (R.fin.mem_toFinset.mpr ⟨y, rfl⟩)]
  have h1 : (F : G → k) ((y : G) * (R.r y : G)⁻¹ * R.r y) = (F : G → k) (R.r y) :=
    coind_triv_mul σ hσ F ⟨_, R.mem y⟩ _
  rwa [inv_mul_cancel_right] at h1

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

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] (t : Λ)
  (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' t = 0)
  {V V' : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Module Λ' V']
  [IsScalarTower Λ Λ' V']

theorem redEquiv_one_tmul (f : V →ₗ[Λ] V') (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 → ∃ y, x = t • y) (x : V) : redEquiv t hsurj ht f hf hk (1 ⊗ₜ x) = f x :=
  LinearMap.liftBaseChange_one_tmul _ _ _

end BC

section RedA

end RedA

section RedZ1

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {Gf : Type} [Group Gf] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf)

variable (Λ Λ') in
/-- Reduction of cocycles `Z¹(Δ; Λ[Gf]) → Z¹(Δ; Λ'[Gf])` (values reduced coefficientwise). -/
def redZ1 (Δ : Subgroup G) : Z1 (regRep Λ π) Δ →ₗ[Λ] Z1 (regRep Λ' π) Δ where
  toFun c := ⟨fun g => redA Λ Λ' Gf ((c : Δ → MonoidAlgebra Λ Gf) g), (mem_Z1 (regRep Λ' π) Δ _).2
    ⟨((mem_Z1 (regRep Λ π) Δ _).1 c.2).1.comp _, fun g g' => by
      simp only [((mem_Z1 (regRep Λ π) Δ _).1 c.2).2 g g', map_add, redA_regRep]⟩⟩
  map_add' c d := Subtype.ext (funext fun g => by
    show redA Λ Λ' Gf ((c : Δ → MonoidAlgebra Λ Gf) g + (d : Δ → MonoidAlgebra Λ Gf) g) =
      redA Λ Λ' Gf ((c : Δ → MonoidAlgebra Λ Gf) g) + redA Λ Λ' Gf ((d : Δ → MonoidAlgebra Λ Gf) g)
    exact map_add _ _ _)
  map_smul' r c := Subtype.ext (funext fun g => by
    show redA Λ Λ' Gf (r • (c : Δ → MonoidAlgebra Λ Gf) g) = r • redA Λ Λ' Gf ((c : Δ → MonoidAlgebra Λ Gf) g)
    exact map_smul _ _ _)

end RedZ1

end

end PerfectCx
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

theorem redA_rRep (x : Gf) (a : MonoidAlgebra Λ Gf) :
    redA Λ Λ' Gf (rRep Λ Gf x a) = rRep Λ' Gf x (redA Λ Λ' Gf a) := redA_mul_single' _ _

theorem redZ1_eRep (Δ : Subgroup G) (x : Gf) (c : Z1 (regRep Λ π) Δ) :
    redZ1 Λ Λ' π Δ (eRep (Λ := Λ) π Δ x c) = eRep (Λ := Λ') π Δ x (redZ1 Λ Λ' π Δ c) :=
  Subtype.ext (funext fun _ => redA_mul_single' _ _)

theorem redZ1_conj (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ') (c : Z1 (regRep Λ π) Δ') :
    redZ1 Λ Λ' π Δ (conjMap (regRep Λ π) x hx c) = conjMap (regRep Λ' π) x hx (redZ1 Λ Λ' π Δ' c) :=
  Subtype.ext (funext fun _ => redA_regRep π x _)

variable (Λ Λ') in
/-- Reduction on `P¹ = E_Γ × A^S`. -/
def red1 : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf) →ₗ[Λ] Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf) :=
  (redZ1 Λ Λ' π Γ).prodMap (LinearMap.piMap fun _ => redA Λ Λ' Gf)

section Frob

end Frob

section Red

variable [Finite Λ] [Fintype Gf] {ϖ : Λ} (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' ϖ = 0) (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = ϖ * s)

/-- `Λ' ⊗ P⁰_Λ ≃ P⁰_Λ'`. -/
def pcRed0 : Λ' ⊗[Λ] MonoidAlgebra Λ Gf ≃ₗ[Λ'] MonoidAlgebra Λ' Gf :=
  redEquiv ϖ hsurj ht (redA Λ Λ' Gf) (redA_surjective hsurj) (redA_ker hk)

end Red

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv2 =====
section

/-!
# S4-Lefschetz, L6e (2): transport of Dedekind models and valuations along field isomorphisms

* `subalgEquiv`: a field isomorphism `φ : L1 ≃+* L2` restricts to subalgebras `S1 ⊆ L1`, `S2 ⊆ L2` with
  `x ∈ S1 ↔ φ x ∈ S2`.
* `valuation_comap_equiv`: valuations of Dedekind domains are transported along a ring isomorphism compatible with a
  field isomorphism of the fraction fields.
* `isIntegral_iff_mem_Rinf`: in a constant field extension `F'/F`, `x ∈ F'` is integral over `Rinf(F)` iff it is
  integral over `O_∞(L)` (the analogue of `Kummer.isIntegral_iff_mem_Rfin`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain
open scoped Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section SubalgEquiv

variable {R1 R2 L1 L2 : Type*} [CommRing R1] [CommRing R2] [Field L1] [Field L2] [Algebra R1 L1] [Algebra R2 L2]

theorem coe_subalgEquiv (S1 : Subalgebra R1 L1) (S2 : Subalgebra R2 L2) (φ : L1 ≃+* L2)
    (h : ∀ x, x ∈ S1 ↔ φ x ∈ S2) (x : S1) : ((subalgEquiv S1 S2 φ h x : S2) : L2) = φ x := rfl

end SubalgEquiv

section ValTransport

end ValTransport

section RinfConst

open PicDescent Places

end RinfConst

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_TowH =====
section

/-!
# S4-GOS-B, part TowH: the tower identity for a subgroup

For `IsGaloisGroup G Fq(X) L` and `H ≤ G`, with `L^H = fixF Fq L G H`:
**`Σ_{h ∈ H} Φ(h) = |H| χ_c(L^H)`** (`sum_Phi_subgroup`), where `Φ = Phi Fq (RatFunc Fq) L G` is the global
character of `G` (`Phi_subgroup`: the character of `H` on `L / L^H` is its restriction).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Oinf)

section TowH

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]

instance isScalarTower_Fq_poly_intF (E : IntermediateField (RatFunc Fq) L) : IsScalarTower Fq Fq[X] E :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (IsScalarTower.algebraMap_apply Fq Fq[X] L c)

variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G (RatFunc Fq) L]
variable (H : Subgroup G)

/-- The fixed field `L^H`. -/
abbrev fixF : IntermediateField (RatFunc Fq) L := FixedPoints.intermediateField H

end TowH

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_Den =====
section

/-!
# S4-EtPi1Geo, part (2): clearing denominators at `∞`

* `exists_isIntegralElem_mul` (generic): if every `a : A` has a denominator `s ∈ M` over `φ : R →+* A`
  (`φ s * a ∈ φ(R)`), then every `y` integral over `A` has `s ∈ M` with `φ s * y` integral over `R`.
* `exists_den_Oinf`: every `z ∈ O_∞ ⊂ 𝔽_q(T)` is `n(1/T) / s(1/T)` with `s(0) ≠ 0` (`evI` = evaluation at `1/T`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial

section Den

end Den

section Oinf

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)]

/-- **`O_∞` is `𝔽_q[u]` localized away from `u`**, in the form needed: `z = n(1/T)/s(1/T)`, `s(0) ≠ 0`. -/
theorem exists_den_Oinf (z : RatFunc Fq) (hz : z ∈ Places.Oinf Fq) :
    ∃ s n : Fq[X], s.coeff 0 ≠ 0 ∧ z * evI Fq s = evI Fq n := by
  by_cases h0 : z = 0
  · exact ⟨1, 0, by simp, by rw [h0, zero_mul, map_zero]⟩
  have hdeg := (Places.mem_Oinf_iff' Fq h0).1 hz
  rw [RatFunc.intDegree] at hdeg
  have hle : z.num.natDegree ≤ z.denom.natDegree := by omega
  letI : Invertible (RatFunc.X : RatFunc Fq) := invertibleOfNonzero RatFunc.X_ne_zero
  refine ⟨reflect z.denom.natDegree z.denom, reflect z.denom.natDegree z.num, ?_, ?_⟩
  · rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    have h1 : z.denom.leadingCoeff = 1 := (RatFunc.monic_denom z).leadingCoeff
    rw [Polynomial.leadingCoeff] at h1
    rw [h1]
    exact one_ne_zero
  · have h1 := eval₂_reflect_mul_pow (algebraMap Fq (RatFunc Fq)) RatFunc.X _ z.denom le_rfl
    have h2 := eval₂_reflect_mul_pow (algebraMap Fq (RatFunc Fq)) RatFunc.X _ z.num hle
    rw [invOf_eq_inv] at h1 h2
    have hX : (RatFunc.X : RatFunc Fq) ^ z.denom.natDegree ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    apply mul_right_cancel₀ hX
    rw [evI_apply, evI_apply, mul_assoc, h1, h2, eval₂_X_eq, eval₂_X_eq]
    have hd : algebraMap Fq[X] (RatFunc Fq) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z)
    exact ((div_eq_iff hd).1 (RatFunc.num_div_denom z)).symm

end Oinf

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_GOS_B_Mob =====
section

/-!
# S4-GOS-B, part Mob: a class function on cyclic subgroups is determined by its subgroup sums

If `f : G → R` (`R` without `ℕ`-torsion) is invariant under `τ ↦ τ ^ c` for `c` prime to the order of `τ`, and
`Σ_{c < ord τ} f(τ ^ c) = 0` for every `τ` in a power-closed set `S` of elements of finite order, then
`f = 0` on `S` (`eq_zero_of_sum_pow`). This is the Möbius step: the character of the perfect complex and the
global character `Φ` have the same sums over every cyclic `p`-subgroup and are both rational, so they agree.
-/

set_option autoImplicit false

namespace RamanujanPetersson.GOS

section Mob

variable {G R : Type*} [Group G] [AddCommGroup R] [NoZeroSMulDivisors ℕ R]

/-- **Möbius step on cyclic subgroups.** -/
theorem eq_zero_of_sum_pow (S : Set G) (hS : ∀ τ ∈ S, ∀ c : ℕ, τ ^ c ∈ S) (hfin : ∀ τ ∈ S, IsOfFinOrder τ)
    (f : G → R) (hsum : ∀ τ ∈ S, ∑ c ∈ Finset.range (orderOf τ), f (τ ^ c) = 0)
    (hinv : ∀ τ ∈ S, ∀ c : ℕ, Nat.Coprime c (orderOf τ) → f (τ ^ c) = f τ) :
    ∀ τ ∈ S, f τ = 0 := by
  intro τ
  induction hm : orderOf τ using Nat.strong_induction_on generalizing τ with
  | _ m ih =>
  intro hτ
  have hpos : 0 < m := hm ▸ (hfin τ hτ).orderOf_pos
  have hterm : ∀ c ∈ Finset.range m, f (τ ^ c) = if Nat.Coprime m c then f τ else 0 := by
    intro c _
    split_ifs with hcop
    · exact hinv τ hτ c (by rw [hm]; exact hcop.symm)
    · have hlt : orderOf (τ ^ c) < m := by
        rw [← hm]
        exact orderOf_pow_lt (hfin τ hτ) (by rw [hm]; exact fun h => hcop h.symm)
      exact ih _ hlt (τ ^ c) rfl (hS τ hτ c)
  have hs := hsum τ hτ
  rw [hm, Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    ← Nat.totient] at hs
  rcases smul_eq_zero.1 hs with h | h
  · exact absurd h (Nat.totient_pos.2 hpos).ne'
  · exact h

end Mob

end RamanujanPetersson.GOS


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

variable {Λ Λ' : Type*} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ']

theorem red_equivariant {G : Type*} [Group G] [Fintype G] (X : Type*) [MulAction G X] :
    IsEquivariant (permRep Λ G X) (permRepM Λ G X Λ') (red X) := fun _ => LinearMap.ext fun _ => rfl

end Red

section PMap

end PMap

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_B1b =====
section

/-!
# S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements

* `exists_sub_mapDomain`: if `φ x = x b^{j(x)}` then `φ_* x - x ∈ R (single b 1 - 1)` in `R = End(Y)[C]`;
* `tauC_eq_tauC_map`: `τ_c(e) = τ_c(φ_* e)` for an idempotent `e` (conjugate idempotents, `exists_unit_conj_of_idem`);
* **`trace_eq_zero_of_proj`**: `Tr(ρ g) = 0` when `g⁻¹ ∉ range φ` (abelian `C`, Higman element `E`);
* `isHigman_res`: restriction of a Higman element to a subgroup (`E_C = ∑_{q ∈ G/C} ρ q⁻¹ ∘ E ∘ ρ q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings MonoidAlgebra

section Alg

variable {Λ : Type*} [CommRing Λ] {Y : Type*} [AddCommGroup Y] [Module Λ Y] [Module.Free Λ Y]
  [Module.Finite Λ Y] {C : Type*} [Group C] [Fintype C]

/-- **Traces of elements outside the `l'`-part vanish on projective modules** (abelian group, abstract form). -/
theorem trace_eq_zero_of_proj {l a N : ℕ} (hl : l.Prime) (hC : ∀ a b : C, a * b = b * a)
    {ρ : Representation Λ C Y} {E : Y →ₗ[Λ] Y} (hE : IsHigman ρ E) (hΛ : ((l ^ N : ℕ) : Λ) = 0)
    (φ : C →* C) {b : C} (hb : b ^ (l ^ a) = 1) (hφ : ∀ x : C, ∃ j : ℕ, φ x = x * b ^ j) (g : C)
    (hg : g⁻¹ ∉ Set.range φ) : LinearMap.trace Λ Y (ρ g) = 0 := by
  rw [trace_eq_card_tauC hC hE, tauC_eq_tauC_map hl hC hΛ φ hb hφ (eRep_idem hC hE),
    tauC_map_eq_zero φ _ hg, mul_zero]

end Alg

section Res

end Res

end RamanujanPetersson.GOS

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

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

variable (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include l hl m hΛ in
/-- **`H^q_c(A^1_K, L_psi(a)) = 0` for `q ≠ 2`.** -/
theorem lpsiConst_hc (a : K) (q : ℕ) (hq : q ≠ 2) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a + X * C 0))) q) :=
  ⟨fun _ _ => (hcIso Λ (A1.cpt K) (lpsiConstIso Fq K Λ ψ a) q).injective
    ((A1.hc_unit_eq_zero K Λ l hl m hΛ q hq _).trans (A1.hc_unit_eq_zero K Λ l hl m hΛ q hq _).symm)⟩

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
theorem ambTr_mem_B1c (p : (Γ' → M) × (S' → M)) :
    ambTr k M e σ p ∈ B1c ρ Γ I ↔ p ∈ B1c (ρ.comp φ) Γ' I' := by
  rw [mem_B1c, mem_B1c, ambTr_mem_Z1c ρ φ e he σ I I' hI]
  refine and_congr Iff.rfl (exists_congr fun m => and_congr ⟨fun h g => ?_, fun h g => ?_⟩
    ⟨fun h s' => ?_, fun h s => h _⟩)
  · have h1 := h (e g)
    rwa [ambTr_fst, ContinuousMulEquiv.symm_apply_apply, he] at h1
  · rw [ambTr_fst, h, MonoidHom.comp_apply, ← he, ContinuousMulEquiv.apply_symm_apply]
  · have h1 := h (σ s')
    rwa [ambTr_snd, Equiv.symm_apply_apply] at h1

include he hI in
/-- Relative cocycles are transported. -/
def z1cTr : Z1c (ρ.comp φ) Γ' I' ≃ₗ[k] Z1c ρ Γ I :=
  (ambTr k M e σ).ofSubmodules _ _ (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext q
    rw [Submodule.mem_comap, ← ambTr_mem_Z1c ρ φ e he σ I I' hI]
    simp)

theorem coe_z1cTr (p : Z1c (ρ.comp φ) Γ' I') : (z1cTr ρ φ e he σ I I' hI p : (Γ → M) × (S → M)) =
    ambTr k M e σ p := rfl

end Tr

end RamanujanPetersson.EtPi1Geo

end


end


