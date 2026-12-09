-- Prove2me | Definitions.hex_db.hex_ba.Def_RPLib_FX_Lisse2D_015
-- name    : RPLib_FX_Lisse2D_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:46:43.219512+00:00
-- url     : https://prove2.me/theorems/dbba3556-a2fd-54e4-8bfc-b4412f54f879
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 015
-- statement:
--   File 015 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
--   * `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_PPRes`: S4-EtCompact (b3d): the residue ring of `𝔓` over a closed point is the image of `A`
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
--   * `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
--   * `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
--   * `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
--   * `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
--   * `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
--   * `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
--   * `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
--   * `S4.Def_RP_JacLaw_Pres`: S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
--   * `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
--   * `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
--   * `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
--   * `S4.Def_RP_CoreB_Dim`: Core B, O1: the heights on the Jacobian are bounded
--   * `S4.Def_RP_JacAlg_Defs`: Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
--   * `S4.Def_RP_ThetaCube_SmDed`: S4-ThetaCube, file SmDed (D-B0, part 1): a Dedekind domain of finite type over an algebraically closed field is smooth
--   * `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
--   * `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
--   * `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
--   * `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
--   * `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
--   * `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
--   * `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
--   * `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
--   * `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
--   * `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
--   * `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_JacAlg_Zeta`: Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)
--   * `S4.Def_RP_JacAlg_Div`: Core B algebra, part 5: divisibility (unit S4-JacAlg, lemma L2 = route A1)
--   * `S4.Def_RP_EtLeray_ExtV`: S4-EtLeray, part 17: vanishing below the row (`Ext` form)
--   * `S4.Def_RP_CdOne_KumOrb`: S4-PD (3)(iii)(K), part O: Galois orbits of primes and valuations mod `n`
--   * `S4.Def_RP_CdOne_Trans`: S4-PD (3)(iii), part T: transport of `HypL` to `π₁^geo`
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
--   * `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
--   * `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
--   * `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_Swan_GlobF`: S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions
--   * `S4.Def_RP_Cone_ResMax`: S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels
--   * `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
--   * `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_CurveCoh_Lim`: S4-CurveCoh, part 6: functoriality in the coefficients and the `λ`-adic limit
--   * `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
--   * `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
--   * `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
--   * `S4.Def_RP_GOS_B_Cot`: S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)
--   * `S4.Def_RP_GOS_A_Gen`: S4-GOS-A, part 2: the conductor of `A[ϖ]` in a totally ramified extension
--   * `S4.Def_RP_GOS_A_Min`: S4-GOS-A, part 3: the minimal polynomial of an element with trivial stabilizer
--   * `S4.Def_RP_GOS_C_MASCH`: S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_PtFix`: S4-Lefschetz, L5c1: generic point-count bookkeeping
--   * `S4.Def_RP_Lefschetz_BlockCov`: S4-Lefschetz, L3f2a: block data in the `Rfin` chart
--   * `S4.Def_RP_Lefschetz_BlockTr`: S4-Lefschetz, L3b: traces over a block decomposition
--   * `S4.Def_RP_Lefschetz_BlockAlg`: S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
--   * `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
--   * `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
--   * `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
--   * `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
--   * `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
--   * `S4.Def_RP_GOS_C_B1a`: S4-GOS-C, part B1a: idempotents of `End(Y)[C]` and traces on projective modules (abelian `C`)
--   * `S4.Def_RP_GOS_C_B1b`: S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements
--   * `S4.Def_RP_EtOrth_GosAvg`: S4-EtOrth, part 13a (COUNT, generic): invariants versus coinvariants, `dim H²_c`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_30.hex_e2.Def_RPLib_FX_Lisse2D_012
import Definitions.hex_54.hex_34.Def_RPLib_FX_Lisse2D_013

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 015

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
* `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
* `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
* `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_PPRes`: S4-EtCompact (b3d): the residue ring of `𝔓` over a closed point is the image of `A`
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
* `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
* `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
* `S4.Def_RP_CoreA_Val`: S4-CoreA part V1: norms of `x ^ n - 1` in an ultrametric normed field
* `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
* `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
* `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_IsogDegA_Fib1`: S4-IsogDegA, file Fib1: generic fibre count, part 1 (finite dimensionality, fibres, upper bound)
* `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
* `S4.Def_RP_JacLaw_Pres`: S4-JacLaw, file O4b: the Δ-ratio presentation of `B ⧸ (s)`
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
* `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
* `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
* `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
* `S4.Def_RP_CoreB_Dim`: Core B, O1: the heights on the Jacobian are bounded
* `S4.Def_RP_JacAlg_Defs`: Core B algebra, part 1: the `DegreeData` interface (unit S4-JacAlg, lemma L1)
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `S4.Def_RP_ThetaCube_SmDed`: S4-ThetaCube, file SmDed (D-B0, part 1): a Dedekind domain of finite type over an algebraically closed field is smooth
* `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
* `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
* `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
* `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
* `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
* `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
* `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
* `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
* `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
* `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
* `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_JacAlg_Zeta`: Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)
* `S4.Def_RP_JacAlg_Div`: Core B algebra, part 5: divisibility (unit S4-JacAlg, lemma L2 = route A1)
* `S4.Def_RP_EtLeray_ExtV`: S4-EtLeray, part 17: vanishing below the row (`Ext` form)
* `S4.Def_RP_CdOne_KumOrb`: S4-PD (3)(iii)(K), part O: Galois orbits of primes and valuations mod `n`
* `S4.Def_RP_CdOne_Trans`: S4-PD (3)(iii), part T: transport of `HypL` to `π₁^geo`
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
* `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
* `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
* `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_Swan_GlobF`: S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions
* `S4.Def_RP_Cone_ResMax`: S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels
* `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
* `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_CurveCoh_Lim`: S4-CurveCoh, part 6: functoriality in the coefficients and the `λ`-adic limit
* `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
* `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
* `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
* `S4.Def_RP_GOS_B_Cot`: S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)
* `S4.Def_RP_GOS_A_Gen`: S4-GOS-A, part 2: the conductor of `A[ϖ]` in a totally ramified extension
* `S4.Def_RP_GOS_A_Min`: S4-GOS-A, part 3: the minimal polynomial of an element with trivial stabilizer
* `S4.Def_RP_GOS_C_MASCH`: S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order
* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_PtFix`: S4-Lefschetz, L5c1: generic point-count bookkeeping
* `S4.Def_RP_Lefschetz_BlockCov`: S4-Lefschetz, L3f2a: block data in the `Rfin` chart
* `S4.Def_RP_Lefschetz_BlockTr`: S4-Lefschetz, L3b: traces over a block decomposition
* `S4.Def_RP_Lefschetz_BlockAlg`: S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
* `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
* `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
* `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
* `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
* `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
* `S4.Def_RP_GOS_C_B1a`: S4-GOS-C, part B1a: idempotents of `End(Y)[C]` and traces on projective modules (abelian `C`)
* `S4.Def_RP_GOS_C_B1b`: S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements
* `S4.Def_RP_EtOrth_GosAvg`: S4-EtOrth, part 13a (COUNT, generic): invariants versus coinvariants, `dim H²_c`
-/

set_option autoImplicit false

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

/-- A cocycle that is a coboundary on `g` is a coboundary on the conjugate `η g η⁻¹`, with the conjugated
trivialisation `ρ η b - c η`. -/
theorem Z1_conj {c : Γ → M} (hc : c ∈ Z1 ρ Γ) (η g : Γ) (b : M) (hg : c g = ρ g b - b) :
    c (η * g * η⁻¹) = ρ (η * g * η⁻¹ : Γ) (ρ η b - c η) - (ρ η b - c η) := by
  rw [hc.2 (η * g) η⁻¹, hc.2 η g, hg, Z1_inv ρ Γ hc η]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, Module.End.mul_apply, map_sub, map_neg,
    Representation.inv_self_apply]
  abel

/-! ## The cone: compactly supported `H¹` -/

variable {S : Type} (I : S → Subgroup G)

theorem mem_Z1c (p : (Γ → M) × (S → M)) : p ∈ Z1c ρ Γ I ↔
    p.1 ∈ Z1 ρ Γ ∧ ∀ (s : S) (g : Γ), (g : G) ∈ I s → p.1 g = ρ g (p.2 s) - p.2 s := Iff.rfl

/-- Relative coboundaries `(d m, (m)_s)`. -/
def B1c : Submodule k ((Γ → M) × (S → M)) where
  carrier := {p | p ∈ Z1c ρ Γ I ∧ ∃ m : M, (∀ g : Γ, p.1 g = ρ g m - m) ∧ ∀ s, p.2 s = m}
  add_mem' := by
    rintro p q ⟨hp, m, hm, hm'⟩ ⟨hq, n, hn, hn'⟩
    refine ⟨(Z1c ρ Γ I).add_mem hp hq, m + n, fun g => ?_, fun s => ?_⟩
    · simp only [Prod.fst_add, Pi.add_apply, hm, hn, map_add]
      abel
    · simp [hm', hn']
  zero_mem' := ⟨(Z1c ρ Γ I).zero_mem, 0, fun g => by simp, fun s => by simp⟩
  smul_mem' := by
    rintro a p ⟨hp, m, hm, hm'⟩
    exact ⟨(Z1c ρ Γ I).smul_mem a hp, a • m, fun g => by simp [hm, smul_sub], fun s => by simp [hm']⟩

theorem mem_bdryInv (b : S → M) :
    b ∈ bdryInv ρ Γ I ↔ ∀ (s : S) (g : Γ), (g : G) ∈ I s → ρ g (b s) = b s := Iff.rfl

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-- `H⁰ → ⊕_s M^{I_s}`, the diagonal. -/
def h0ToBdry : H0 ρ Γ →ₗ[k] bdryInv ρ Γ I where
  toFun m := ⟨fun _ => m, fun _ g _ => (mem_H0 ρ Γ _).1 m.2 g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zero_bdry_mem (b : bdryInv ρ Γ I) : ((0 : Γ → M), (b : S → M)) ∈ Z1c ρ Γ I :=
  ⟨(Z1 ρ Γ).zero_mem, fun s g hg => by simp [(mem_bdryInv ρ Γ I _).1 b.2 s g hg]⟩

/-- Forget the boundary data. -/
def z1cToZ1 : Z1c ρ Γ I →ₗ[k] Z1 ρ Γ where
  toFun p := ⟨p.1.1, p.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem h0ToBdry_injective [Nonempty S] : Function.Injective (h0ToBdry ρ Γ I) := by
  intro m m' h
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  exact Subtype.ext (congrFun (congrArg Subtype.val h) s)

/-! ## Frobenius operators -/

section Frob

variable [IsTopologicalGroup G] [hΓ : Γ.Normal]

theorem twist_apply (ψ : G) (c : Γ → M) (g : Γ) : twist ρ Γ ψ c g = ρ ψ (c (conjΓ Γ ψ g)) := rfl

theorem twist_mem_Z1 (ψ : G) {c : Γ → M} (hc : c ∈ Z1 ρ Γ) : twist ρ Γ ψ c ∈ Z1 ρ Γ := by
  refine ⟨(hc.1.comp_continuous (continuous_conjΓ Γ ψ)).comp (ρ ψ), fun g h => ?_⟩
  rw [twist_apply, twist_apply, twist_apply, conjΓ_mul, hc.2, map_add, rho_conj]

variable {S : Type} (I : S → Subgroup G)

/-- The cone operator: `(c, b) ↦ (T_ψ c, s ↦ ρ(ψ) (ρ(h_s) b_{τ s} - c(h_s)))`. -/
def twistc (ψ : G) (τ : S → S) (h : S → Γ) : ((Γ → M) × (S → M)) →ₗ[k] ((Γ → M) × (S → M)) where
  toFun p := (twist ρ Γ ψ p.1, fun s => ρ ψ (ρ (h s) (p.2 (τ s)) - p.1 (h s)))
  map_add' p q := by
    refine Prod.ext (map_add _ _ _) (funext fun s => ?_)
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, map_sub]
    abel
  map_smul' a p := by
    refine Prod.ext (map_smul _ _ _) (funext fun s => ?_)
    simp [smul_sub]

theorem frobBdry_mem (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h)
    {b : S → M} (hb : b ∈ bdryInv ρ Γ I) :
    (fun s => ρ ψ (ρ (h s) (b (τ s)))) ∈ bdryInv ρ Γ I := by
  intro s g hg
  have h1 := hb (τ s) _ (bdryCompat_mem Γ I hI s g hg)
  show ρ g (ρ ψ (ρ (h s) (b (τ s)))) = ρ ψ (ρ (h s) (b (τ s)))
  rw [← rho_conj ρ Γ ψ g]
  congr 1
  calc ρ (conjΓ Γ ψ g) (ρ (h s) (b (τ s)))
      = ρ (h s) (ρ (((h s)⁻¹ * conjΓ Γ ψ g * h s : Γ) : G) (b (τ s))) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, Module.End.mul_apply,
          Representation.self_inv_apply]
    _ = ρ (h s) (b (τ s)) := by rw [h1]

/-! ### Frobenius commutes with the exact sequence -/

end Frob

/-! ## Sanity: constant coefficients -/

section Constant

variable (I : S → Subgroup G)

/-- For constant coefficients every boundary vector is invariant. -/
theorem bdryInv_eq_top_of_trivial (h : ∀ g : Γ, ρ g = 1) : bdryInv ρ Γ I = ⊤ :=
  eq_top_iff.2 fun b _ => fun s g _ => by
    show ρ g (b s) = b s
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

theorem H1mk_triv_injective : Function.Injective (H1.mk (triv K E N) Γ) := by
  rw [← LinearMap.ker_eq_bot, H1.mk, Submodule.ker_mkQ, B1_triv_eq_bot, Submodule.comap_bot,
    Submodule.ker_subtype]

end Triv

section Classes

end Classes

section Frob

end Frob

end

end Kummer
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

/-! ## Constant coefficients -/

section Constant

variable (s0 : S)

/-- `b ↦ (b_s - b_{s₀})_{s ≠ s₀}`. -/
def bdryDiff : bdryInv ρ Γ I →ₗ[k] ({s // s ≠ s0} → M) where
  toFun b s := (b : S → M) s - (b : S → M) s0
  map_add' b b' := by
    funext s
    simp only [Submodule.coe_add, Pi.add_apply]
    abel
  map_smul' a b := by
    funext s
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_sub, RingHom.id_apply]

end Constant

end

end CurveCoh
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

theorem card_mul_rI {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {H K : Submodule R V}
    (h : H ≤ K) : Nat.card H * rI H K = Nat.card K :=
  card_mul_relIndex (H := H.toAddSubgroup) (K := K.toAddSubgroup) h

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

/-- The degree of a divisor. -/
def degD (D : ι →₀ ℤ) : ℤ := D.sum fun i n => n * (d.deg i : ℤ)

theorem degD_add (D E : ι →₀ ℤ) : d.degD (D + E) = d.degD D + d.degD E := by
  unfold degD; rw [Finsupp.sum_add_index'] <;> intros <;> ring

/-! #### Balls, adeles and Riemann-Roch spaces -/

theorem v_smul (i : ι) {c : Fq} (hc : c ≠ 0) (f : F) : d.v i (c • f) = d.v i f := by
  rw [Algebra.smul_def, map_mul, d.v_algebraMap i c hc, one_mul]

/-- The diagonal embedding `F → ι → F`. -/
def const (_ : Data Fq F ι) : F →ₗ[Fq] (ι → F) := LinearMap.pi fun _ => LinearMap.id

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

end Data

end RamanujanPetersson.RR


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

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {ι : Type*} [Fintype ι]

theorem natDegree_polyCoord_le (c : Module.Basis ι Fq L) (P : L[X]) (j : ι) :
    (polyCoord c P j).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_polyCoord, coeff_eq_zero_of_natDegree_lt hi, map_zero, Finsupp.zero_apply]

theorem sum_polyCoord (c : Module.Basis ι Fq L) (P : L[X]) :
    ∑ j, (polyCoord c P j).map (algebraMap Fq L) * C (c j) = P := by
  ext i
  simp only [finsetSum_coeff, coeff_mul_C, coeff_map, coeff_polyCoord]
  simp_rw [← Algebra.smul_def]
  exact c.sum_repr (P.coeff i)

theorem ratMap_algebraMap (p : Fq[X]) :
    ratMap Fq L (algebraMap Fq[X] (RatFunc Fq) p) = algebraMap L[X] (RatFunc L) (p.map (algebraMap Fq L)) := by
  have h := ratMap_div (L := L) p 1
  rwa [map_one, div_one, Polynomial.map_one, map_one, div_one] at h

end Coord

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

theorem tensorMap_tmul (l : L) (a : A) :
    tensorMap Fq L F F' A (l ⊗ₜ a) = algebraMap A F a • algebraMap L F' l := by
  rw [tensorMap, Algebra.TensorProduct.lift_tmul, Algebra.smul_def, mul_comm]
  rfl

end TensorIso

section Instances

end Instances

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

/-- HEADLINE (C1, existence): a simple root modulo `𝔓` of a monic `f` lifts to a root in `B`. -/
theorem exists_root_lift [IsSepClosed Ω] (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]
    {f : A[X]} (hf : f.Monic) (c : integralClosure A Ω) (hc : aeval c f ∈ 𝔓)
    (hc' : aeval c (derivative f) ∉ 𝔓) :
    ∃ a : integralClosure A Ω, aeval a f = 0 ∧ a - c ∈ 𝔓 := by
  classical
  let ι : Ω →ₐ[A] AlgebraicClosure Ω := IsScalarTower.toAlgHom A Ω (AlgebraicClosure Ω)
  have hιinj : Function.Injective ι := (ι : Ω →+* AlgebraicClosure Ω).injective
  let φ : integralClosure A Ω →ₐ[A] integralClosure A (AlgebraicClosure Ω) :=
    (ι.comp (integralClosure A Ω).val).codRestrict (integralClosure A (AlgebraicClosure Ω))
      (fun b => mem_ic ((ic_isIntegral b).map ι))
  have hφ : ∀ b, ((φ b : integralClosure A (AlgebraicClosure Ω)) : AlgebraicClosure Ω) =
      ι (b : Ω) := fun _ => rfl
  letI : Algebra (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    φ.toRingHom.toAlgebra
  haveI : IsScalarTower A (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    IsScalarTower.of_algebraMap_eq (fun a => (φ.commutes a).symm)
  haveI : Algebra.IsIntegral (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    ⟨fun x => (integralClosure.isIntegral x).tower_top⟩
  have hker : RingHom.ker (algebraMap (integralClosure A Ω)
      (integralClosure A (AlgebraicClosure Ω))) ≤ 𝔓 := by
    intro x hx
    have hx' : φ x = 0 := hx
    have h1 : ι (x : Ω) = 0 := by rw [← hφ, hx']; rfl
    have hx0 : x = 0 := Subtype.ext ((map_eq_zero_iff ι hιinj).mp h1)
    rw [hx0]
    exact 𝔓.zero_mem
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔓 hker
  -- roots of `f` in the algebraic closure
  set p : (AlgebraicClosure Ω)[X] := f.map (algebraMap A (AlgebraicClosure Ω)) with hp
  have hpm : p.Monic := hf.map _
  have hprod : (p.roots.map fun a => X - Polynomial.C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm IsAlgClosed.card_roots_eq_natDegree
  have hroot : ∀ r ∈ p.roots, aeval r f = 0 := fun r hr => by
    have h := (mem_roots hpm.ne_zero).mp hr
    rwa [IsRoot, hp, eval_map_algebraMap] at h
  have hint : ∀ r ∈ p.roots, r ∈ integralClosure A (AlgebraicClosure Ω) := fun r hr =>
    mem_ic (isIntegral_of_root hf (hroot r hr))
  have heval : aeval (ι c) f = (p.roots.map fun r => ι c - r).prod := by
    rw [← eval_map_algebraMap, ← hp]
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl (fun r _ => ?_))
    simp
  let s : Multiset (integralClosure A (AlgebraicClosure Ω)) :=
    p.roots.attach.map (fun r => ⟨ι c - r.1, Subalgebra.sub_mem _ (φ c).2 (hint r.1 r.2)⟩)
  have hs : s.prod = φ (aeval c f) := by
    apply Subtype.ext
    rw [hφ, coe_aeval, ← aeval_algHom_apply, heval]
    rw [show ((s.prod : integralClosure A (AlgebraicClosure Ω)) : AlgebraicClosure Ω) =
        (s.map (integralClosure A (AlgebraicClosure Ω)).val).prod from
        map_multiset_prod (integralClosure A (AlgebraicClosure Ω)).val s]
    rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.attach_map_val' p.roots (fun r => ι c - r))
  have hsQ : s.prod ∈ Q := by
    rw [hs]
    have : aeval c f ∈ Q.comap (algebraMap (integralClosure A Ω)
        (integralClosure A (AlgebraicClosure Ω))) := hQc ▸ hc
    exact this
  obtain ⟨y, hy, hyQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem s).mp hsQ
  obtain ⟨⟨r, hr⟩, -, rfl⟩ := Multiset.mem_map.mp hy
  let rr : integralClosure A (AlgebraicClosure Ω) := ⟨r, hint r hr⟩
  have hcr : φ c - rr ∈ Q := hyQ
  -- the derivative at `rr` is outside `Q`
  have hdc : φ (aeval c (derivative f)) ∉ Q := fun h => hc' (by
    have : aeval c (derivative f) ∈ Q.comap (algebraMap (integralClosure A Ω)
        (integralClosure A (AlgebraicClosure Ω))) := h
    rwa [hQc] at this)
  have hdr : aeval rr (derivative f) ∉ Q := by
    intro h
    apply hdc
    rw [← aeval_algHom_apply]
    have hdiv := Polynomial.sub_dvd_eval_sub (φ c) rr
      ((derivative f).map (algebraMap A (integralClosure A (AlgebraicClosure Ω))))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hdiv
    have h2 : aeval (φ c) (derivative f) - aeval rr (derivative f) ∈ Q :=
      Q.mem_of_dvd hdiv hcr
    have h3 := Q.add_mem h2 h
    rwa [sub_add_cancel] at h3
  have hdr' : aeval r (derivative f) ≠ 0 := by
    intro h0
    apply hdr
    have : aeval rr (derivative f) = 0 := by
      apply Subtype.ext
      rw [coe_aeval]
      exact h0
    rw [this]
    exact Q.zero_mem
  -- `r` is a simple root, hence comes from `Ω`
  have hmem : r ∈ (algebraMap Ω (AlgebraicClosure Ω)).range := by
    refine mem_range_of_simple_root (g := f.map (algebraMap A Ω)) ?_ ?_
    · rw [aeval_map_algebraMap]; exact hroot r hr
    · rw [derivative_map, aeval_map_algebraMap]; exact hdr'
  obtain ⟨a0, ha0⟩ := hmem
  have hιa0 : ι a0 = r := ha0
  have ha0f : aeval a0 f = 0 := by
    apply hιinj
    rw [map_zero, ← aeval_algHom_apply, hιa0]
    exact hroot r hr
  refine ⟨⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_aeval]
    exact ha0f
  · have hrr : φ ⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩ = rr :=
      Subtype.ext hιa0
    have : (⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩ - c :
        integralClosure A Ω) ∈ Q.comap (algebraMap (integralClosure A Ω)
          (integralClosure A (AlgebraicClosure Ω))) := by
      show φ (_ - c) ∈ Q
      rw [map_sub, hrr, ← neg_sub]
      exact Q.neg_mem_iff.mpr hcr
    rwa [hQc] at this

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

end Fix

section SpFix

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

/-- The identification `η̄ ≅ genS A` of `GPtIso` (inverse direction). -/
def etaS : (geomPtAt (GenBr.genPt A)).point ⟶ (genS A).point :=
  (ptIso (overIsoGeomPtAt (GenBr.genPt A) (genS A) _ (pt_map_gen A) (sep_gen A))).inv

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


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

include A in
/-- **The separating element.** -/
theorem exists_sep (P : Ideal B) [P.IsMaximal] (H : Subgroup G) (hH : IsOpen (H : Set G))
    (hD : ∀ g : G, g • P = P → g ∈ H) :
    ∃ x : B, x ∈ P ∧ (∀ h : H, (h : G) • x = x) ∧ ∀ g : G, g ∉ H → g • x ∉ P := by
  classical
  have : SMulCommClass H A B := ⟨fun h a b => smul_comm (h : G) a b⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
  have : ContinuousSMul H B := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    have e : (MulAction.stabilizer H x : Set H) = Subtype.val ⁻¹' (MulAction.stabilizer G x : Set G) := rfl
    rw [e]
    exact (stabilizer_isOpen G x).preimage continuous_subtype_val
  let C := FixedPoints.subalgebra A B H
  have : Algebra.IsInvariant C B H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral_of_profinite (G := H)
  have hPC : (P.under C).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  let Q : G ⧸ H → Ideal C := fun q => (q.out⁻¹ • P).under C
  have hQ : ∀ g : G, Q (g : G ⧸ H) = (g⁻¹ • P).under C := by
    intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    change ((g : G ⧸ H).out⁻¹ • P).under C = _
    rw [hh]
    exact under_smul_mul P H g h
  let s : Set (Ideal C) := Q '' {q | q ≠ ((1 : G) : G ⧸ H)}
  have hs : s.Finite := Set.toFinite _
  have hprime : ∀ I ∈ s, I ≠ ⊤ → I ≠ ⊤ → I.IsPrime := by
    rintro _ ⟨q, -, rfl⟩ - -
    exact Ideal.comap_isPrime _ _
  have hnot : ¬ ((P.under C : Set C) ⊆ ⋃ I ∈ s, I) := by
    rw [Ideal.subset_union_prime_finite hs ⊤ ⊤ hprime]
    rintro ⟨_, ⟨q, hq, rfl⟩, hle⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hQ g] at hle
    have heq : P.under C = (g⁻¹ • P).under C :=
      hPC.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) hle
    obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := C) (G := H) P
      (g⁻¹ • P) heq
    have hh' : g⁻¹ • P = (h : G) • P := hh
    have h1 : ((h : G)⁻¹ * g⁻¹) • P = P := by
      rw [mul_smul, hh', ← mul_smul, inv_mul_cancel, one_smul]
    have h3 := H.mul_mem h.2 (hD _ h1)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h3
    apply hq
    refine QuotientGroup.eq.2 ?_
    rw [mul_one]
    exact h3
  obtain ⟨x, hxP, hxs⟩ := Set.not_subset.1 hnot
  refine ⟨(x : B), hxP, fun h => fix_mem H x h, fun g hg hgx => hxs ?_⟩
  refine Set.mem_iUnion₂.2 ⟨Q (g : G ⧸ H), ⟨(g : G ⧸ H), ?_, rfl⟩, ?_⟩
  · intro h1
    have h2 := QuotientGroup.eq.1 h1
    rw [mul_one, inv_mem_iff] at h2
    exact hg h2
  · rw [hQ g]
    change (x : B) ∈ g⁻¹ • P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    exact hgx

end RamanujanPetersson.EtCompact.DecSep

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

theorem map_invH (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ' W) (θ : Γ ≃* Γ') (e : V ≃ₗ[Λ] W)
    (he : ∀ σ v, e (ρ σ v) = ρ' (θ σ) (e v)) (H : Subgroup Γ) :
    (invH ρ H).map (e : V →ₗ[Λ] W) = invH ρ' (H.map (θ : Γ →* Γ')) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩ τ ⟨σ, hσ, rfl⟩
    change ρ' (θ σ) (e v) = e v
    rw [← he, hv σ hσ]
  · intro hw
    refine ⟨e.symm w, fun σ hσ => e.injective ?_, e.apply_symm_apply w⟩
    rw [he, e.apply_symm_apply]
    exact hw (θ σ) ⟨σ, hσ, rfl⟩

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_PPRes =====
section

/-!
# S4-EtCompact (b3d): the residue ring of `𝔓` over a closed point is the image of `A`

**`PP_res`**: for `k = k̄`, `t` a closed point of `Spec A` and `𝔓 = PP A t` the chosen prime of
`integralClosure A Ω` over `t`, every `b` is congruent mod `𝔓` to an element of `A`: `B/𝔓` is a domain integral
over `A/(𝔓 ∩ A) ≅ Ω_t`, which is algebraically closed (`isAlgClosed_Om`). This is the hypothesis `hres` of
`InGal.toPi1_mem_inertia` (decomposition group = inertia group).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- **Every element of `B` is congruent mod `𝔓` to an element of `A`.** -/
theorem PP_res (b : integralClosure A (genS A).Ω) :
    ∃ a : A, b - algebraMap A (integralClosure A (genS A).Ω) a ∈ PP A t := by
  haveI := isAlgClosed_Om k A t ht
  have hp : (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) = RingHom.ker (chi t).hom :=
    (PP_ker A t).symm
  haveI hmax : ((PP A t).comap (algebraMap A (integralClosure A (genS A).Ω))).IsMaximal := by
    rw [hp]
    exact RingHom.ker_isMaximal_of_surjective _ (chi_surjective k A t ht)
  letI : Field (A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω))) := Ideal.Quotient.field _
  let e : A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)) ≃+* Om t :=
    (Ideal.quotEquivOfEq hp).trans (RingHom.quotientKerEquivOfSurjective (chi_surjective k A t ht))
  haveI : IsAlgClosed (A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω))) :=
    IsAlgClosed.of_ringEquiv (Om t) _ e.symm
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)))
    (K := integralClosure A (genS A).Ω ⧸ PP A t)).2 (Ideal.Quotient.mk (PP A t) b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq]
  have hm : algebraMap (A ⧸ (PP A t).comap (algebraMap A (integralClosure A (genS A).Ω)))
      (integralClosure A (genS A).Ω ⧸ PP A t)
      (Ideal.Quotient.mk ((PP A t).comap (algebraMap A (integralClosure A (genS A).Ω))) a) =
      Ideal.Quotient.mk (PP A t) (algebraMap A (integralClosure A (genS A).Ω) a) := rfl
  exact ha.symm.trans hm

end RamanujanPetersson.EtCompact.GenPt

end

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

variable (Λ : Type u) [CommRing Λ] {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- `resTrIso` is natural in the sheaf. -/
theorem resTrIso_natural {F F' : EtSh Λ X} (φ : F ⟶ F') :
    ((geomPtAt y).stalkF Λ).map ((res g Λ).map φ) ≫ (resTrIso g y Λ F').hom =
      (resTrIso g y Λ F).hom ≫ ((geomPtAt (g y)).stalkF Λ).map φ := by
  have r := resFib_natural g (geomPtAt y) Λ φ
  have e := (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.naturality φ
  rw [resTrIso_hom, resTrIso_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F') r).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => resFib g (geomPtAt y) Λ F ≫ f) e).trans (Category.assoc _ _ _).symm)))

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_EtCompact_GGerm =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 1: germs of global sections

For a geometric point `t` of `Y` and a global section `z` of `F` (a section over `etId Y`),
**`gg t F z`** is its germ at `t` (over `etId Y` at the unique fibre element `t.top`).
* `toEtId_ext` (maps to `etId Y` are unique), `germ_restrict` (the germ of a restriction of `z` is `gg z`);
* `map_gg` (sheaf maps), `sheafFiber_gg` (morphisms of points), `resFib_gg` (stalks of a restriction),
  `resTrIso_gg`, `resTrIso_inv_gg`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GGerm

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ]

section Gen

end Gen

section Res

end Res

section Tr

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- **`resTrIso` on global germs.** -/
theorem resTrIso_gg (F : EtSh Λ X) (r : (etComp g).obj (etId U) ⟶ etId X) (z : F.obj.obj (op (etId X))) :
    (resTrIso g y Λ F).hom.hom (gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z)) =
      gg (geomPtAt (g y)) F z := by
  rw [resTrIso_hom]
  exact (congrArg ((ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv.app F).hom
    (resFib_gg g (geomPtAt y) F r z)).trans (sheafFiber_gg _ F z)

end Tr

end RamanujanPetersson.EtCompact.GGerm

end

end

-- ===== S4.Def_RP_PicDescent_D3 =====
section

/-!
# S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`

Setting of D1 section `Rings` plus an algebra `A → A'` compatible with `F → F'`.
* `algebraMap_A_A'`: `algebraMap A A' = toA'`; `eAB : A ⊗[Fq] L ≃ₐ[A] A'`.
* `moduleFree`, `moduleFinite`, `finrank_A_A'` (`= [L : Fq]`), `formallyUnramified`, `isTorsionFree`.
* `galAct`: `Gal(L/Fq)` acts on `A'` by `galA'`; `smulCommClass`, `isInvariant` (fixed ring `A`),
  `exists_pullH_of_under_eq`: `Gal(L/Fq)` is transitive on the places of `A'` over a place of `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Pointwise
open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section Pair

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L] {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F'] {ι : Type*} [Fintype ι] {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F] {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F'] (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F')) [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']

include hA hA' in
theorem isTorsionFree [IsDomain A] [IsDomain A'] : Module.IsTorsionFree A A' :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_A_A'_injective hA hA')

end Pair

end RamanujanPetersson.PicDescent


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

/-- `Π (1 - a X) = Π (1 - b X)` with no zero roots forces `A = B`. -/
theorem multiset_eq_of_prod_one_sub_eq (A B : Multiset K) (hA : (0 : K) ∉ A) (hB : (0 : K) ∉ B)
    (h : (A.map fun a => 1 - Polynomial.C a * X).prod = (B.map fun a => 1 - Polynomial.C a * X).prod) :
    A = B := by
  have h1 := congrArg Polynomial.roots h
  rw [roots_prod_one_sub A hA, roots_prod_one_sub B hB] at h1
  have h2 := congrArg (Multiset.map (·⁻¹)) h1
  simpa [Multiset.map_map, Function.comp_def] using h2

theorem fe_comp (c : Multiset K) (q : K) (h0 : (0 : K) ∉ c) (hfe : c.map (fun x => q / x) = c) :
    (c.map fun r => X - Polynomial.C r).prod.comp (Polynomial.C q * X) =
      Polynomial.C ((c.map fun r => X - Polynomial.C r).prod.coeff 0) *
        (c.map fun r => 1 - Polynomial.C r * X).prod := by
  rw [comp_prod_X_sub_C c q h0, hfe, coeff_zero_eq_eval_zero, eval_multiset_prod]
  simp [Multiset.map_map, Function.comp_def]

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

theorem norm_natCast_eq_pow_padicValNat {l : ℕ} (hl : l.Prime) (hl1 : ‖(l : K)‖ < 1) {N : ℕ} (hN : N ≠ 0) :
    ‖(N : K)‖ = ‖(l : K)‖ ^ padicValNat l N := by
  have := Fact.mk hl
  obtain ⟨a, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN l hl.ne_one
  have hn0 : n' ≠ 0 := by rintro rfl; exact hn' (dvd_zero l)
  rw [padicValNat.mul (pow_ne_zero _ hl.ne_zero) hn0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hn', add_zero, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
    norm_natCast_eq_one_of_not_dvd hl hl1 hn', mul_one]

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

theorem range_subset_add (j : ℕ) (x : A) (hx : ∃ a, l ^ k0 • a = x) : ∃ b, l ^ (k0 + j) • b = x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨m, hm⟩ := htors (l ^ k0 • b)
    obtain ⟨c, hc⟩ := range_subset_succ hk0 m (l ^ k0 • b) hm ⟨b, rfl⟩
    refine ⟨c, ?_⟩
    rw [← hb, show k0 + (j + 1) = j + (k0 + 1) by ring, pow_add, mul_smul, hc, ← mul_smul, ← pow_add,
      show j + k0 = k0 + j by ring]

end Stable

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

theorem kerToTors_injective (n l : ℕ) : Function.Injective (kerToTors (A := A) n l) := by
  intro a b h
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h')

section Mat

end Mat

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

/-- The norm is fixed by `τ` when `τ ^ k = 1`. -/
theorem pnorm_fixed (τ : E ≃ₐ[K] E) {k : ℕ} (hk : τ ^ k = 1) {u : E} (hu : u ≠ 0) :
    τ (pnorm τ u k) = pnorm τ u k := by
  have h1 := pnorm_succ τ u k
  have h2 : pnorm τ u (k + 1) = u * pnorm τ u k := by
    unfold pnorm
    rw [Finset.prod_range_succ, hk, AlgEquiv.one_apply, mul_comm]
  exact mul_left_cancel₀ hu (h1.symm.trans h2)

theorem hilbert90_aux (τ : E ≃ₐ[K] E) {k : ℕ} (hk : orderOf τ = k) (hk0 : 0 < k) {u : E}
    (hu : pnorm τ u k = 1) : ∃ b : E, b ≠ 0 ∧ u * τ b = b := by
  have hinj : Function.Injective fun i : Fin k => ((τ ^ (i : ℕ) : E ≃ₐ[K] E) : E →* E) := by
    intro i j hij
    have h1 : τ ^ (i : ℕ) = τ ^ (j : ℕ) := AlgEquiv.ext fun x => DFunLike.congr_fun hij x
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hk]; exact i.isLt)
      (by rw [Set.mem_Iio, hk]; exact j.isLt) h1)
  have hli := (linearIndependent_monoidHom E E).comp _ hinj
  have hex : ∃ θ : E, (∑ i : Fin k, pnorm τ u i * (τ ^ (i : ℕ)) θ) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 := Fintype.linearIndependent_iff.1 hli (fun i => pnorm τ u i) (funext fun θ => by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcon θ)
    have := h0 ⟨0, hk0⟩
    simp [pnorm] at this
  obtain ⟨θ, hθ⟩ := hex
  rw [Fin.sum_univ_eq_sum_range (fun i => pnorm τ u i * (τ ^ i) θ)] at hθ
  have hτk : τ ^ k = 1 := by rw [← hk]; exact pow_orderOf_eq_one τ
  set f : ℕ → E := fun i => pnorm τ u i * (τ ^ i) θ with hf
  refine ⟨∑ i ∈ Finset.range k, f i, hθ, ?_⟩
  have hshift : ∀ i, u * τ (f i) = f (i + 1) := by
    intro i
    simp only [hf, map_mul, pnorm_succ, pow_succ', AlgEquiv.mul_apply]
    ring
  have hfk : f k = f 0 := by
    simp only [hf, hu, hτk, pnorm_zero, pow_zero, AlgEquiv.one_apply]
  rw [map_sum, Finset.mul_sum]
  simp only [hshift]
  have h1 := Finset.sum_range_succ' f k
  have h2 := Finset.sum_range_succ f k
  rw [hfk] at h2
  exact add_right_cancel (h1.symm.trans h2)

end Hilbert90

section FiniteNorm

end FiniteNorm

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D5 =====
section

/-!
# S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension

For `h : RR.IsConstExt Fq F L F' c` with `constField Fq F = ⊥`, `π = frobL Fq L` the ARITHMETIC Frobenius `x ↦ x ^ q`
of `L / Fq` (review R4), acting on `F' = L ⊗ F` by `frobF h = π ⊗ id`, on divisors by `actD h π` and on classes by
`actPic h π`:
* `conormPic h : Pic Fq F →+ Pic L F'`, `degPic_conormPic` (degree preserved), `actPic_conormPic` (image is fixed);
* `conormPic_injective` (Hilbert 90 for `L / Fq`, `hilbert90_cyclic`);
* `exists_conormPic_eq`: every `π`-fixed class comes from `F` (Hilbert 90 for `F' / F` plus surjectivity of the norm
  `L^× → Fq^×`, i.e. `Br(Fq) = 0`, `exists_pnorm_frob_eq`);
* **`picEquiv h hk : Pic Fq F ≃+ fixedPic h`** (`Pic(F) = Pic(F')^π`) and
  **`pic0Equiv h hk : Pic0 Fq F ≃+ (fixedPic h ⊓ Pic0 L F')`** (`Pic⁰(F) = Pic⁰(F')^π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Toolkit

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Telescoping: `N_n(σ g / g) = σ^n g / g`. -/
theorem pnorm_div_self (σ : E ≃ₐ[K] E) {g : E} (hg : g ≠ 0) (n : ℕ) :
    pnorm σ (σ g / g) n = (σ ^ n) g / g := by
  induction n with
  | zero => rw [pnorm_zero, pow_zero, AlgEquiv.one_apply, div_self hg]
  | succ n ih =>
    have h1 : σ g ≠ 0 := (_root_.map_ne_zero σ).2 hg
    rw [pnorm_succ, ih, map_div₀, pow_succ', AlgEquiv.mul_apply, div_mul_div_comm,
      mul_comm (σ g) (σ ((σ ^ n) g)), mul_div_mul_right _ _ h1]

end Toolkit

section Frob

end Frob

section Descent

/-! ### Places and divisors -/

/-! ### The Frobenius on `F'` -/

/-! ### `Pic` -/

end Descent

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

/-- Every `N`-th root of `α ^ N` (`α ∈ K_U`) lies in `K_U` (`μ_N ⊆ K_U`). -/
theorem mem_maxUnram_of_pow_eq {A K : Type} [CommRing A] [Field K] [Algebra A K] {N : ℕ} [NeZero N]
    {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N) (α : (maxUnram A K)ˣ) {γ : AlgebraicClosure K}
    (hγ : γ ^ N = ((α : maxUnram A K) : AlgebraicClosure K) ^ N) : γ ∈ maxUnram A K := by
  have hα0 := coe_unit_ne_zero α
  have hζ' : IsPrimitiveRoot ((maxUnram A K).val ζ) N :=
    (IsPrimitiveRoot.map_iff_of_injective (f := (maxUnram A K).val) Subtype.val_injective).2 hζ
  have h1 : (γ / ((α : maxUnram A K) : AlgebraicClosure K)) ^ N = 1 := by
    rw [div_pow, hγ, div_self (pow_ne_zero _ hα0)]
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one h1
  have hγ' : γ = (maxUnram A K).val ζ ^ i * ((α : maxUnram A K) : AlgebraicClosure K) := by
    rw [hi, div_mul_cancel₀ _ hα0]
  rw [hγ']
  exact mul_mem (pow_mem ζ.2 i) (α : maxUnram A K).2

end Generic

section Curve

section PsiMap

end PsiMap

end Curve

end

end Kummer
end RamanujanPetersson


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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)

theorem frobH0_triv (ψ : G) : frobH0 (Representation.trivial k G k) Γ ψ = 1 :=
  LinearMap.ext fun _ => rfl

/-- Constant coefficients: `⊕_s M^{I_s} = (S → k)`. -/
noncomputable def bdryTrivEquiv : bdryInv (Representation.trivial k G k) Γ I ≃ₗ[k] (S → k) :=
  (LinearEquiv.ofEq _ _ (bdryInv_eq_top_of_trivial _ Γ I (fun _ => rfl))).trans (LinearEquiv.ofTop ⊤ rfl)

end Pair

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacComplete_PlaceF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)

* `placeVal P : Valuation F ℤᵐ⁰` (the valuation of a place), `ord_eq_neg_log`;
* `placeVal_algebraMap` (trivial on `K^×`), `exists_placeVal_unif` (normalized);
* `placeVal_inl_x_le` / `one_lt_placeVal_inr_x`: finite places see `x` as integral, infinite ones as a pole;
* **`placeVal_injective`** and **`exists_placeVal_eq`**: the places of `F` are exactly the normalized discrete
  valuations of `F` trivial on `K^×` (independent of the coordinate `x`);
* **`placeEquiv σ`** for `σ : F ≃ₐ[K] F'` (two function-field structures): a bijection of places with
  `ord_placeEquiv : (placeEquiv σ P).ord (σ f) = P.ord f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Oinf)

section PlaceF

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

section Range

variable (w : Valuation F ℤᵐ⁰) (hK : ∀ c : K, c ≠ 0 → w (algebraMap K F c) = 1)
include hK

theorem val_aeval_le_one {y : F} (hy : w y ≤ 1) (p : K[X]) : w (aeval y p) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (val_const_le w hK _) (pow_le_one' hy _)

theorem val_aeval_of_one_lt {y : F} (hy : 1 < w y) {p : K[X]} (hp : p ≠ 0) :
    w (aeval y p) = w y ^ p.natDegree := by
  have hlead : w (p.coeff p.natDegree • y ^ p.natDegree) = w y ^ p.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow, coeff_natDegree, hK _ (leadingCoeff_ne_zero.2 hp), one_mul]
  have hy0 : w y ^ p.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))
  rw [aeval_eq_sum_range, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, hlead]
  rw [hlead]
  refine w.map_sum_lt hy0 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  calc w (algebraMap K F (p.coeff i)) * w y ^ i ≤ w y ^ i := by
        first
          | exact mul_le_of_le_one_left' (val_const_le w hK _)
          | exact mul_le_of_le_one_left zero_le' (val_const_le w hK _)
    _ < w y ^ p.natDegree := pow_lt_pow_right₀ hy hi

end Range

section Equiv

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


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

/-- The `K`-algebra map `K(X) → F`, `X ↦ h`. -/
noncomputable def ratHom (hh : Transcendental K h) : RatFunc K →ₐ[K] F :=
  RatFunc.liftAlgHom (aeval h) (le_comap_aeval K hh)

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

theorem fiber_aeval {χ : R →ₐ[k] k} (ψ : fiber k B χ) (β : B) (g : R[X]) :
    ψ.1 (aeval β g) = eval₂ (χ : R →+* k) (ψ.1 β) g := by
  rw [aeval_def]
  refine (Polynomial.hom_eval₂ g (algebraMap R B) (ψ.1 : B →+* k) β).trans ?_
  congr 1
  ext r
  exact fiber_apply_algebraMap ψ r

end Fibre

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_JacLaw_Span =====
section

/-!
# S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)

For an infinite field `k` and any commutative `k`-algebra `B`, the symmetric tensors
`SymRing k B g ⊆ ⨂^g B` are the `k`-span of the norms `N(w) = ∏_l w_l = w ⊗ ... ⊗ w`.
Proof: a functional `ℓ` killing every `w ⊗ ... ⊗ w` gives, for `w = Σ_j x_j b_j`, a polynomial identity in
the `x_j`; over an infinite field all its coefficients vanish, i.e. `ℓ` kills every orbit sum of basis
tensors; a symmetric tensor is a combination of orbit sums.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym

section Span

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

theorem mset_eq_of_sum_single_eq {ι : Type*} [DecidableEq ι] (f h : Fin g → ι)
    (hfh : (∑ i, Finsupp.single (f i) 1 : ι →₀ ℕ) = ∑ i, Finsupp.single (h i) 1) : mset f = mset h := by
  apply Sym.coe_injective
  rw [mset_coe, mset_coe]
  ext a
  rw [← sum_single_apply, ← sum_single_apply, hfh]

end Span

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

theorem linIndep_mk_of_presDet (hP : ∀ z ∈ L, z ∈ Ideal.span {s} → ∃ y ∈ L', z = s * y)
    (h : presDet s hsL α β he ≠ 0) :
    LinearIndependent k (fun i => Ideal.Quotient.mkₐ k (Ideal.span {s}) (e i)) := by
  have hli := (presDet_ne_zero_iff s hsL α β he).mp h
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  have hz : (∑ i, g i • e i) ∈ Ideal.span {s} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, map_sum]
    simpa only [map_smul] using hg
  have hzL : (∑ i, g i • e i) ∈ L := Submodule.sum_mem _ fun i _ => L.smul_mem _ (he i)
  obtain ⟨y, hy, hyz⟩ := hP _ hzL hz
  set c := α.repr ⟨y, hy⟩
  have hyc : y = ∑ b, c b • (α b : B) := by
    have h2 := congrArg Subtype.val (α.sum_repr ⟨y, hy⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2.symm
  have key := hli (Sum.elim (fun b => -c b) g) (by
    apply Subtype.ext
    rw [coe_presFam_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, ZeroMemClass.coe_zero]
    rw [hyz, hyc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [mul_smul_comm, neg_smul, neg_add_cancel])
  intro i
  simpa using key (Sum.inr i)

theorem presDet_ne_zero_of_linIndep [IsDomain B] (hs : s ≠ 0)
    (h : LinearIndependent k (fun i => Ideal.Quotient.mkₐ k (Ideal.span {s}) (e i))) :
    presDet s hsL α β he ≠ 0 := by
  rw [presDet_ne_zero_iff, Fintype.linearIndependent_iff]
  rw [Fintype.linearIndependent_iff] at h
  intro G hG
  have hB := congrArg Subtype.val hG
  rw [coe_presFam_sum, ZeroMemClass.coe_zero] at hB
  have hmk := congrArg (Ideal.Quotient.mkₐ k (Ideal.span {s})) hB
  have hs0 : Ideal.Quotient.mkₐ k (Ideal.span {s}) s = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self s
  simp only [map_add, map_sum, map_smul, map_mul, hs0, zero_mul, smul_zero, Finset.sum_const_zero, zero_add,
    map_zero] at hmk
  have hr := h _ hmk
  simp only [hr, zero_smul, Finset.sum_const_zero, add_zero] at hB
  have hl : ∑ b, G (Sum.inl b) • α b = 0 := by
    apply Subtype.ext
    have : s * ∑ b, G (Sum.inl b) • (α b : B) = 0 := by
      rw [Finset.mul_sum]; simpa only [mul_smul_comm] using hB
    simpa using (mul_eq_zero.mp this).resolve_left hs
  have hl' := (Fintype.linearIndependent_iff.mp α.linearIndependent) _ hl
  rintro (b | i)
  · exact hl' b
  · exact hr i

variable (w : B) (hw : ∀ i, w * e i ∈ L)

theorem det_pres_charpoly [Module.Finite k (B ⧸ Ideal.span {s})] (h : presDet s hsL α β he ≠ 0) (bC : Basis (Fin N) k (B ⧸ Ideal.span {s}))
    (hbC : ∀ i, bC i = Ideal.Quotient.mkₐ k (Ideal.span {s}) (e i)) :
    (fromCols ((β.toMatrix fun b => (⟨s * α b, hsL _ (α b).2⟩ : L)).map C)
      ((β.toMatrix fun i => (⟨e i, he i⟩ : L)).map C * scalar (Fin N) (X : k[X]) -
        (β.toMatrix fun i => (⟨w * e i, hw i⟩ : L)).map C)).det =
      C (presDet s hsL α β he) *
        LinearMap.charpoly (Algebra.lmul k (B ⧸ Ideal.span {s}) (Ideal.Quotient.mkₐ k (Ideal.span {s}) w)) := by
  have : FiniteDimensional k L := Module.Finite.of_basis β
  have hli := (presDet_ne_zero_iff s hsL α β he).mp h
  set u := presFam s hsL α he
  let bu : Basis (Fin a ⊕ Fin N) k L :=
    Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis β).symm).ge
  have hbu : ⇑bu = u := Basis.coe_mk _ _
  set Aα := β.toMatrix fun b => (⟨s * α b, hsL _ (α b).2⟩ : L)
  set Zm := β.toMatrix fun i => (⟨e i, he i⟩ : L)
  set Wv : Fin N → L := fun i => ⟨w * e i, hw i⟩
  set G := bu.toMatrix Wv
  have hfc : β.toMatrix u = fromCols Aα Zm := by
    ext r (b | i) <;> simp [Basis.toMatrix_apply, u, presFam, Aα, Zm]
  have hW : β.toMatrix Wv = Aα * G.toRows₁ + Zm * G.toRows₂ := by
    rw [← fromCols_mul_fromRows, fromRows_toRows, ← hfc, ← hbu, β.toMatrix_mul_toMatrix]
  -- the matrix of multiplication by `w` on `B ⧸ (s)`
  have hs0 : Ideal.Quotient.mkₐ k (Ideal.span {s}) s = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self s
  have hmat : LinearMap.toMatrix bC bC
      (Algebra.lmul k (B ⧸ Ideal.span {s}) (Ideal.Quotient.mkₐ k (Ideal.span {s}) w)) = G.toRows₂ := by
    ext j i
    rw [LinearMap.toMatrix_apply]
    have hsum := congrArg Subtype.val (bu.sum_repr (Wv i))
    rw [hbu] at hsum
    have hsum' : w * e i = ∑ b, G (Sum.inl b) i • (s * (α b : B)) + ∑ j, G (Sum.inr j) i • e j := by
      rw [← coe_presFam_sum s hsL α he (fun r => G r i)]
      simpa [G, Basis.toMatrix_apply, Wv] using hsum.symm
    have hq : Ideal.Quotient.mkₐ k (Ideal.span {s}) w * bC i = ∑ j, G.toRows₂ j i • bC j := by
      rw [hbC, ← map_mul, hsum']
      simp only [map_add, map_sum, map_smul, map_mul, hs0, zero_mul, smul_zero, Finset.sum_const_zero,
        zero_add, hbC, toRows₂_apply]
    change bC.repr (Ideal.Quotient.mkₐ k (Ideal.span {s}) w * bC i) j = _
    rw [hq, bC.repr_sum_self]
  have hcp : LinearMap.charpoly
      (Algebra.lmul k (B ⧸ Ideal.span {s}) (Ideal.Quotient.mkₐ k (Ideal.span {s}) w)) = G.toRows₂.charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ bC, hmat]
  have hV : Zm.map C * scalar (Fin N) (X : k[X]) - (β.toMatrix Wv).map C =
      Aα.map C * -(G.toRows₁.map C) + Zm.map C * charmatrix G.toRows₂ := by
    rw [hW, Matrix.map_add _ (map_add C), Matrix.map_mul, Matrix.map_mul, charmatrix, RingHom.mapMatrix_apply, Matrix.mul_sub,
      Matrix.mul_neg]
    abel
  rw [hV, det_fromCols_eq _ _ _ _ _ rfl, hcp, Matrix.charpoly, ← fromCols_map, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← hfc, ← Basis.det_apply]
  rfl

end Pres

end RamanujanPetersson.JacLaw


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

theorem pair_incL (a b : S →ₐ[K] K) : (pair a b).comp includeLeft = a :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

theorem pair_incR (a b : S →ₐ[K] K) : (pair a b).comp includeRight = b :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

/-- `t ↦ t(a, ·)`. -/
noncomputable def slL (a : S →ₐ[K] K) : S ⊗[K] S →ₐ[K] S :=
  Algebra.TensorProduct.lift ((Algebra.ofId K S).comp a) (AlgHom.id K S) fun _ _ => Commute.all _ _

/-- `t ↦ t(·, b)`. -/
noncomputable def slR (b : S →ₐ[K] K) : S ⊗[K] S →ₐ[K] S :=
  Algebra.TensorProduct.lift (AlgHom.id K S) ((Algebra.ofId K S).comp b) fun _ _ => Commute.all _ _

end Pair

section Num

variable {K : Type u} [Field K] {T : Type u} [CommRing T] [Algebra K T]

theorem numA_base {ω : T} (e : Localization.Away ω) (z : T →ₐ[K] K) (h : z (numA e) ≠ 0) : z ω ≠ 0 := by
  rw [numA, map_mul] at h
  exact left_ne_zero_of_mul h

theorem numA_pt {ω : T} (e : Localization.Away ω) (x : Localization.Away ω →ₐ[K] K) :
    (x.comp (awayι ω)) (numA e) ≠ 0 ↔ x e ≠ 0 := by
  have h := (IsLocalization.surj (Submonoid.powers ω) e).choose_spec
  have h1 : x (algebraMap T _ ω) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ω) ω).map x).ne_zero
  have h2 : x (algebraMap T _ (IsLocalization.surj (Submonoid.powers ω) e).choose.2) ≠ 0 :=
    ((IsLocalization.map_units (M := Submonoid.powers ω) (S := Localization.Away ω)
      (IsLocalization.surj (Submonoid.powers ω) e).choose.2).map x).ne_zero
  rw [AlgHom.comp_apply, awayι_apply, numA, map_mul (algebraMap T _), ← h, map_mul, map_mul]
  simp only [ne_eq, mul_eq_zero, h1, h2, false_or, or_false]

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

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable [IrreducibleSpace X]

lemma DomRat.mul_val (a b : DomRat k X) :
    haveI := b.2.1; (a * b).1 = b.1.comp a.1 := rfl

lemma DomRat.one_val : (1 : DomRat k X).1 = Scheme.RationalMap.id X := rfl

variable (k X) in
/-- Birational `k`-self-maps of `X`, as the units of `DomRat k X`. -/
abbrev Bir : Type u := (DomRat k X)ˣ

end Germ

section PartialIso

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

lemma pi_isDominant (f : X.PartialIso X) : IsDominant f.toPartialMap.hom := by
  have := AlgebraicGeometry.Opens.isDominant_ι f.dense_target
  change IsDominant (f.iso.hom ≫ f.target.ι)
  infer_instance

lemma pi_isOver (f : X.PartialIso X) (hf : f.IsOver (X ↘ Spec (.of k)) (X ↘ Spec (.of k))) :
    f.toPartialMap.IsOver (Spec (.of k)) :=
  ⟨by
    change (f.iso.hom ≫ f.target.ι) ≫ X ↘ Spec (.of k) = f.source.ι ≫ X ↘ Spec (.of k)
    rw [Category.assoc]
    exact hf⟩

variable [IsAlgClosed k] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [IrreducibleSpace X]

lemma comp_isOver (f g : X.PartialMap X) [IsDominant f.hom] [IsDominant g.hom]
    [f.IsOver (Spec (.of k))] [g.IsOver (Spec (.of k))] : (f.comp g).IsOver (Spec (.of k)) := by
  rw [← Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated,
    ← Scheme.RationalMap.toRationalMap_comp]
  infer_instance

/-- A partial `k`-isomorphism as a dominant rational `k`-map. -/
noncomputable def toDom (f : X.PartialIso X)
    (hf : f.IsOver (X ↘ Spec (.of k)) (X ↘ Spec (.of k))) : DomRat k X :=
  ⟨f.toRationalMap, haveI := pi_isDominant f; inferInstance, haveI := pi_isOver f hf; inferInstance⟩

end PartialIso

section Chunk

lemma isClosed_mk' {T : Type*} [TopologicalSpace T] (U : TopologicalSpace.Opens T) (x : T) (hx : x ∈ U)
    (hc : IsClosed ({x} : Set T)) : IsClosed ({⟨x, hx⟩} : Set U) := by
  have e : ({⟨x, hx⟩} : Set U) = Subtype.val ⁻¹' {x} := by
    ext y; simp [Subtype.ext_iff]
  rw [e]; exact hc.preimage continuous_subtype_val

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] in
lemma isClosed_hom_apply (f : X.PartialMap X) [f.IsOver (Spec (.of k))] (x : X) (hx : x ∈ f.domain)
    (hc : IsClosed {x}) : IsClosed {f.hom ⟨x, hx⟩} := by
  have := lft_opens (k := k) f.domain
  exact isClosed_singleton_apply (f.domain.toScheme ↘ Spec (.of k)) (X ↘ Spec (.of k)) f.hom
    (HomIsOver.comp_over (f := f.hom) (S := Spec (.of k))) ⟨x, hx⟩ (isClosed_mk' f.domain x hx hc)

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

/-- The representative of `σ` on its maximal domain of definition. -/
noncomputable def rep (σ : Bir k X) : X.PartialMap X := σ.1.1.toPartialMap

omit [IsAlgClosed k] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
lemma rep_toRationalMap (σ : Bir k X) : (rep σ).toRationalMap = σ.1.1 :=
  Scheme.RationalMap.toRationalMap_toPartialMap _

omit [IsAlgClosed k] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
instance rep_isDominant (σ : Bir k X) : IsDominant (rep σ).hom := by
  have := σ.1.2.1
  rw [← rep_toRationalMap σ, Scheme.PartialMap.isDominant_toRationalMap_iff] at this
  exact this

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

lemma inv_mul_eq_inv (a b : Bir k X) : a⁻¹ * b = (b⁻¹ * a)⁻¹ := by rw [mul_inv_rev, inv_inv]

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

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

/-- The maximal representative of `σ` is defined at `x`, with value `y`. -/
def Takes (σ : Bir k X) (x y : X) : Prop := ∃ h : x ∈ (rep σ).domain, (rep σ).hom ⟨x, h⟩ = y

lemma Takes.unique {σ : Bir k X} {x w w' : X} (h1 : Takes σ x w) (h2 : Takes σ x w') : w = w' := by
  obtain ⟨h, rfl⟩ := h1
  obtain ⟨h', rfl⟩ := h2
  rfl

lemma Takes.of_eq {σ σ' : Bir k X} {x w : X} (e : σ = σ') (h : Takes σ x w) : Takes σ' x w := by
  subst e; exact h

lemma Takes.val_eq {σ : Bir k X} {x w w' : X} (h : Takes σ x w) (e : w = w') : Takes σ x w' := by
  subst e; exact h

lemma Takes.src_eq {σ : Bir k X} {v v' w : X} (h : Takes σ v w) (e : v = v') : Takes σ v' w := by
  subst e; exact h

lemma takes_self (σ : Bir k X) (x : X) (h : x ∈ (rep σ).domain) : Takes σ x ((rep σ).hom ⟨x, h⟩) := ⟨h, rfl⟩

namespace StrictChunk

end StrictChunk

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

theorem wt_inv_mem_chartRing (hx : Transcendental k x) {A' D : Finset k} (hD : D ⊆ A') (c0 : k) :
    (wt x c0 D)⁻¹ ∈ chartRing x A' :=
  polyA_le_chartRing x A' (wt_inv_mem hx hD c0)

end Chart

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

/-- Elements of `B_{d}` are integral over `k[u_d]`. -/
theorem hint_chartRing_single (d : k) (b : chartRing x {d}) :
    ∃ p : (Polynomial k)[X], p.Monic ∧
      p.eval₂ (Polynomial.aeval (R := k) (ucB x (Finset.mem_singleton_self d))).toRingHom b = 0 := by
  classical
  let u : polyA x {d} := ⟨uc x d, uc_mem_polyA x (Finset.mem_singleton_self d)⟩
  have hπ : Function.Surjective (Polynomial.aeval (R := k) u).toRingHom := by
    intro y
    have hy : (y : F) ∈ Algebra.adjoin k {uc x d} := by
      rw [← polyA_singleton]
      exact y.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp hy
    exact ⟨p, Subtype.ext ((Polynomial.aeval_subalgebra_coe p _ u).trans hp)⟩
  obtain ⟨q, hqm, hq⟩ := (mem_chartRing (x := x) (A := {d})).mp b.2
  obtain ⟨p, hpq, -, hpm⟩ := lifts_and_degree_eq_and_monic (mem_lifts_of_surjective hπ q) hqm
  refine ⟨p, hpm, Subtype.val_injective ?_⟩
  have e : (chartRing x {d}).val.toRingHom.comp
      (Polynomial.aeval (R := k) (ucB x (Finset.mem_singleton_self d))).toRingHom =
      (algebraMap (polyA x {d}) F).comp (Polynomial.aeval (R := k) u).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
      rfl
  change (chartRing x {d}).val.toRingHom (p.eval₂ _ b) = (chartRing x {d}).val.toRingHom 0
  rw [Polynomial.hom_eval₂, e, ← Polynomial.eval₂_map, hpq, map_zero]
  exact hq

end ExistAlg

end RamanujanPetersson.JacSym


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

lemma exists_height_le {X : Scheme.{u}} {K : Type u} [Field K] [CompactSpace X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] : ∃ N : ℕ, ∀ x : X, height x ≤ N := by
  have hV : ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) := fun x => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU⟩
  choose V hxV using hV
  choose n hn using fun x => exists_coheight_le_of_isAffineOpen f (V x).2
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => ((V x : X.Opens) : Set X))
    (fun x => (V x : X.Opens).isOpen.mem_nhds (hxV x))
  have hcoh : ∀ x : X, coheight x ≤ (t.sup n : ℕ) := fun x => by
    have hx : x ∈ ⋃ y ∈ t, ((V y : X.Opens) : Set X) := by rw [ht]; trivial
    simp only [Set.mem_iUnion] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact (hn y x hxy).trans (by exact_mod_cast Finset.le_sup (f := n) hy)
  refine ⟨t.sup n, fun x => ?_⟩
  have h1 : krullDim X ≤ (t.sup n : ℕ) := by
    rw [krullDim_eq_iSup_coheight]
    exact iSup_le fun a => by exact_mod_cast hcoh a
  have h2 := (height_le_krullDim x).trans h1
  exact_mod_cast h2

end RamanujanPetersson.CoreB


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

theorem deg_neg_one : D.deg (-1) = 1 := by
  have h := D.deg_mul (-1) (-1)
  rw [neg_one_mul, neg_neg, D.deg_one] at h
  exact Nat.eq_one_of_mul_eq_one_right h.symm

theorem deg_neg (F : ℤ[X]) : D.deg (-F) = D.deg F := by
  rw [← neg_one_mul, D.deg_mul, D.deg_neg_one, one_mul]

/-- The polynomial of (D2) for the pencil `n • F + G`. -/
noncomputable def polyOf (F G : ℤ[X]) : ℚ[X] := Classical.choose (D.deg_poly F G)

theorem polyOf_natDegree_le (F G : ℤ[X]) : (D.polyOf F G).natDegree ≤ 2 * g :=
  (Classical.choose_spec (D.deg_poly F G)).1

theorem polyOf_eval (F G : ℤ[X]) (n : ℤ) :
    (D.polyOf F G).eval (n : ℚ) = (D.deg (n • F + G) : ℚ) :=
  ((Classical.choose_spec (D.deg_poly F G)).2 n).symm

/-- `P_π` (Milne 10.9): the polynomial with `P_π(n) = deg(n - π)` for every `n : ℤ`. -/
noncomputable def charPoly : ℚ[X] := D.polyOf 1 (-X)

theorem charPoly_eval (n : ℤ) : D.charPoly.eval (n : ℚ) = (D.deg ((n : ℤ[X]) - X) : ℚ) := by
  rw [charPoly, polyOf_eval, zsmul_one, sub_eq_add_neg]

theorem charPoly_natDegree_le : D.charPoly.natDegree ≤ 2 * g := D.polyOf_natDegree_le _ _

include D in
/-- (D2) + (D3): `#A[n] = n ^ (2g)` for `p ∤ n` (first half of A1). -/
theorem card_ker_natCast (n : ℕ) (hn : ¬ (p : ℤ) ∣ n) :
    Nat.card (LinearMap.ker (aeval π (n : ℤ[X]))) = n ^ (2 * g) := by
  rw [← D.deg_eq_card_ker _ (by simpa using hn), D.deg_natCast]

/-- `deg F ≠ 0` iff `Ker F(π)` is finite. -/
theorem deg_ne_zero_iff (F : ℤ[X]) :
    D.deg F ≠ 0 ↔ (LinearMap.ker (aeval π F) : Set A).Finite := by
  rw [Ne, D.deg_eq_zero_iff, Set.not_infinite]

/-- `deg π ≠ 0` when `π` is injective on `A` (so the roots of `P_π` are nonzero). -/
theorem deg_X_ne_zero (hπ : Function.Injective π) : D.deg X ≠ 0 := by
  rw [D.deg_ne_zero_iff, aeval_X]
  have : (LinearMap.ker π : Set A) = {0} := by
    rw [LinearMap.ker_eq_bot.mpr hπ]; simp
  rw [this]; exact Set.finite_singleton 0

end DegreeData

end RamanujanPetersson.JacAlg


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

theorem gen_int_fin {z : L} (hz : IsIntegral K[X] z) : IsIntegral K'[X] (ψ z) :=
  IsIntegral.map_of_comp_eq (mapRingHom ρ) ψ (gen_comp_poly ψ ρ hc hx) hz

end Gen

section Lev

end Lev

end RamanujanPetersson.JacFrob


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

/-- O-d: for `z` sent into `W`, the generic ring map `Γ(Y, W) ⟶ K(X)` lands in `𝒪_z`. -/
lemma mem_range_of_mem [IsIntegral X] (f : X.PartialMap Y) (hη : genericPoint X ∈ f.domain)
    {W : Y.Opens} (hW : IsAffineOpen W) (θ : Γ(Y, W) ⟶ X.presheaf.stalk (genericPoint X))
    (hθ : f.fromSpecStalkOfMem hη = Spec.map θ ≫ hW.fromSpec) {z : X} (hz : z ∈ f.domain)
    (hzW : f.hom ⟨z, hz⟩ ∈ W) (a : Γ(Y, W)) :
    θ a ∈ Set.range (algebraMap (X.presheaf.stalk z) X.functionField) := by
  have hgz : genericPoint X ⤳ z := (genericPoint_spec X).specializes trivial
  obtain ⟨θz, hθz⟩ := exists_specMap_fromSpecStalkOfMem f hW hz hzW
  have h1 := fromSpecStalkOfMem_specializes f hgz hη hz
  rw [hθz, hθ, ← Category.assoc, ← Spec.map_comp] at h1
  have h2 : θz ≫ X.presheaf.stalkSpecializes hgz = θ := specMap_comp_fromSpec_inj hW h1
  exact ⟨θz a, by rw [← h2]; rfl⟩

end

section

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_ThetaCube_SmDed =====
section

/-!
# S4-ThetaCube, file SmDed (D-B0, part 1): a Dedekind domain of finite type over an algebraically closed field is smooth

Let `B` be a Dedekind domain (not a field) of finite type over an algebraically closed field `K`.
* `exists_unif`: at a nonzero prime `q`, some `x : B` generates the maximal ideal of `B_q`.
* `aeval_injective`: such an `x` is transcendental over `K`.
* `isSmoothAt_of_isMaximal`: `K[X] → B`, `X ↦ x`, is flat (torsion free over a PID), finitely presented and
  unramified at `q` (Mathlib `isUnramifiedAt_iff_map_eq`), hence etale at `q`
  (Mathlib `IsEtaleAt.of_isUnramifiedAt_of_flat`); so `B` is smooth over `K` at `q`.
* `smooth_of_dedekind`: `Algebra.Smooth K B` (the smooth locus is open and contains every closed point).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RamanujanPetersson.ThetaCube

open Polynomial IsLocalRing

section SmoothDedekind

variable {K : Type*} [Field K] [IsAlgClosed K] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra K B]
  [Algebra.FiniteType K B]

/-- **Smoothness at closed points.** -/
theorem isSmoothAt_of_isMaximal (hB : ¬ IsField B) (q : Ideal B) [hqm : q.IsMaximal] :
    Algebra.IsSmoothAt K q := by
  have hq : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hqm hB
  obtain ⟨x, hx⟩ := exists_unif q hq
  have hxq : x ∈ q := mem_of_unif q hx
  have hx0 : x ≠ 0 := ne_zero_of_unif q hq hx
  letI : Algebra K[X] B := (aeval x).toRingHom.toAlgebra
  haveI : IsScalarTower K K[X] B := IsScalarTower.of_algebraMap_eq fun c => (aeval_C x c).symm
  haveI : Algebra.FiniteType K[X] B := Algebra.FiniteType.of_restrictScalars_finiteType K K[X] B
  haveI : Algebra.FinitePresentation K[X] B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Module.Flat K[X] B := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot,
      Module.isTorsionFree_iff_faithfulSMul, faithfulSMul_iff_algebraMap_injective]
    exact aeval_injective q hxq hx0
  have hxX : algebraMap K[X] B X = x := aeval_X x
  letI : Algebra (Localization.AtPrime (q.under K[X])) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver (q.under K[X]) q
  haveI : Algebra.IsUnramifiedAt K[X] q := by
    rw [Algebra.isUnramifiedAt_iff_map_eq K[X] (q.under K[X]) q]
    refine ⟨?_, le_antisymm ?_ ?_⟩
    · apply isSeparable_of_surjective
      intro y
      obtain ⟨b, rfl⟩ := Ideal.algebraMap_residueField_surjective q y
      obtain ⟨c, hc⟩ := exists_sub_mem (K := K) q b
      refine ⟨algebraMap K[X] (q.under K[X]).ResidueField (C c), ?_⟩
      rw [← IsScalarTower.algebraMap_apply K[X] (q.under K[X]).ResidueField q.ResidueField,
        IsScalarTower.algebraMap_apply K[X] B q.ResidueField,
        show algebraMap K[X] B (C c) = algebraMap K B c from aeval_C x c,
        ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField, ← neg_sub]
      exact q.neg_mem hc
    · calc Ideal.map (algebraMap K[X] (Localization.AtPrime q)) (q.under K[X])
          = Ideal.map (algebraMap B (Localization.AtPrime q))
              (Ideal.map (algebraMap K[X] B) (q.under K[X])) := by
            rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
        _ ≤ Ideal.map (algebraMap B (Localization.AtPrime q)) q :=
            Ideal.map_mono (Ideal.map_comap_le (f := algebraMap K[X] B) (K := q))
        _ = maximalIdeal (Localization.AtPrime q) := Localization.AtPrime.map_eq_maximalIdeal
    · rw [hx, Ideal.span_le, Set.singleton_subset_iff]
      have hX : (X : K[X]) ∈ Ideal.comap (algebraMap K[X] B) q := by
        rw [Ideal.mem_comap, hxX]
        exact hxq
      have h1 : algebraMap B (Localization.AtPrime q) x = algebraMap K[X] (Localization.AtPrime q) X := by
        rw [IsScalarTower.algebraMap_apply K[X] B (Localization.AtPrime q), hxX]
      rw [SetLike.mem_coe, h1]
      exact Ideal.mem_map_of_mem _ hX
  haveI : Algebra.IsEtaleAt K[X] q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q
  haveI : IsScalarTower K K[X] (Localization.AtPrime q) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K B (Localization.AtPrime q),
      IsScalarTower.algebraMap_apply K[X] B (Localization.AtPrime q), ← IsScalarTower.algebraMap_apply K K[X] B]
  exact Algebra.FormallySmooth.comp K K[X] (Localization.AtPrime q)

end SmoothDedekind

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_IntersectA_Top =====
section

/-!
# S4-IntersectA, file Top: general position by a dimension count (topology only)

`X` a Noetherian scheme (points ordered by specialization, `x ≤ y ↔ y ⤳ x`, so `Order.height x` is the
dimension of `closure {x}`). If `height x ≤ g` everywhere and, for each `i < g`, the closed sets `H i a`
(`a : α`) can be chosen to avoid any finite set of points, then some choice makes `⋂ i < g, H i (a i)`
a finite set of closed points. This is the dimension half of L31 (S4_COREB_ROUTE.md section 3).
-/

set_option autoImplicit false

universe u

open Topology TopologicalSpace AlgebraicGeometry

namespace RamanujanPetersson.IntersectA

variable {X : Scheme.{u}} [NoetherianSpace X]

/-- Cutting by a closed set `H` that misses the finitely many generic points strictly lowers them. -/
theorem step (S : Finset X) (H : Set X) (hH : IsClosed H) (hS : ∀ η ∈ S, η ∉ H) :
    ∃ S' : Finset X, (⋃ η ∈ S, closure {η}) ∩ H ⊆ ⋃ ξ ∈ S', closure {ξ} ∧
      ∀ ξ ∈ S', ∃ η ∈ S, ξ < η := by
  have hF : IsClosed ((⋃ η ∈ S, closure {η}) ∩ H) :=
    (isClosed_biUnion_finset fun η _ => isClosed_closure).inter hH
  obtain ⟨S', hS'F, hS'eq⟩ := exists_finset_closure _ hF
  refine ⟨S', hS'eq.le, fun ξ hξ => ?_⟩
  obtain ⟨hξ1, hξH⟩ := hS'F ξ hξ
  simp only [Set.mem_iUnion, exists_prop] at hξ1
  obtain ⟨η, hη, hξη⟩ := hξ1
  refine ⟨η, hη, lt_iff_le_not_ge.2 ⟨specializes_iff_mem_closure.mpr hξη, fun h => ?_⟩⟩
  exact hS η hη (Specializes.mem_closed h hH hξH)

end RamanujanPetersson.IntersectA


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

lemma lineEquiv_apply (S : Scheme.{u}) [IsAffine S] (p : Γ(S, ⊤)[X]) :
    lineEquiv S p = p.eval₂ ((prL S).appTop).hom (AffineSpace.coord S PUnit.unit) := by
  change MvPolynomial.eval₂Hom _ _ ((MvPolynomial.uniqueAlgEquiv _ _).symm p) = _
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_uniqueAlgEquiv_symm]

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

lemma mCO_ιCO (J : X.IdealSheafData) (hCJ : C ≤ J) (hJO : (J.support : Set X) ⊆ O) :
    mCO C O J hCJ hJO ≫ ιCO C O = J.subschemeι := by
  rw [mCO, ιCO, ← Category.assoc, IsOpenImmersion.lift_fac,
    Scheme.IdealSheafData.inclusion_subschemeι]

end Pencil

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen5 =====
section

/-!
# S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)

* `mem_of_mul_mem_of_ass`, `nzd_algebraMap`: non-zero-divisors from associated primes and
  under localisation.
* `nzd_germ_subscheme`, `nzd_germ_CO`: a local equation avoiding the associated points of `C`
  is a non-zero-divisor in the stalks of `C` and of `C ∩ O`.
* `pencil_chart2`: charts of the pencil at a point of the fibre with the unit `u - v` and the
  associated-prime condition on the fibre equation.
* `hy_pencil`, `hm_pencil`: the two hypotheses of `flat_famL`.
* `len_pencil`: `len (effI (div f) ⊔ C) = len (effI (-div f) ⊔ C)` for `C` avoiding the common
  points of zeros and poles and with no associated point on them.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section NZD

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (C : X.IdealSheafData)

/-- A section avoiding the associated primes of `C` is a non-zero-divisor in the stalks of `C`. -/
lemma nzd_germ_subscheme (W : X.affineOpens) {h : Γ(X, W)}
    (hh : ∀ p ∈ associatedPrimes Γ(X, W) (Γ(X, W) ⧸ C.ideal W), h ∉ p)
    (z : C.subscheme) (hz : z ∈ C.subschemeι ⁻¹ᵁ (W : X.Opens)) :
    ∀ b : C.subscheme.presheaf.stalk z,
      C.subscheme.presheaf.germ _ z hz (C.subschemeι.app W h) * b = 0 → b = 0 := by
  have hV : IsAffineOpen (C.subschemeι ⁻¹ᵁ (W : X.Opens)) := W.2.preimage C.subschemeι
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian W
  let φ := (C.subschemeObjIso W).commRingCatIsoToRingEquiv
  have hφ : ∀ a : Γ(X, W), C.subschemeι.app W a = φ.symm (Ideal.Quotient.mk _ a) := fun a => by
    rw [Scheme.IdealSheafData.subschemeι_app]; rfl
  have ht : ∀ r : Γ(C.subscheme, C.subschemeι ⁻¹ᵁ (W : X.Opens)),
      C.subschemeι.app W h * r = 0 → r = 0 := by
    intro r hr
    obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (φ r)
    have hr2 : r = φ.symm (Ideal.Quotient.mk _ r') := by rw [hr', RingEquiv.symm_apply_apply]
    rw [hr2, hφ, ← map_mul, ← map_mul, map_eq_zero_iff _ φ.symm.injective,
      Ideal.Quotient.eq_zero_iff_mem] at hr
    rw [hr2, Ideal.Quotient.eq_zero_iff_mem.2 (mem_of_mul_mem_of_ass _ hh hr), map_zero]
  letI := TopCat.Presheaf.algebra_section_stalk C.subscheme.presheaf ⟨z, hz⟩
  have hloc := hV.isLocalization_stalk ⟨z, hz⟩
  exact nzd_algebraMap (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl ht

end NZD

section Chart

end Chart

section Len

end Len

end RamanujanPetersson.IntersectB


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

lemma mem_support_effI (D : AlgebraicCycle X ℤ) (hfin : (Function.support D).Finite) {x : X}
    (hx : x ∈ ((effI D).support : Set X)) : ∃ z, 0 < D z ∧ x ∈ closure {z} := by
  rw [effI_eq_prod D hfin.toFinset fun z hz => hfin.mem_toFinset.mpr hz] at hx
  obtain ⟨z, -, hz⟩ := mem_support_prod _ _ hx
  by_cases h : (D z).toNat = 0
  · rw [h, pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top] at hz
    simp at hz
  · rw [(primeI z).support_pow _ h, coe_support_primeI] at hz
    exact ⟨z, lt_of_not_ge fun h' => h (Int.toNat_eq_zero.mpr h'), hz⟩

end Height

section Pencil

end Pencil

end RamanujanPetersson.IntersectB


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

/-- `ψ ↦ ker ψ`. -/
def kerMap (χ : R →ₐ[k] k) (ψ : fiber k B χ) : primesOver' B (RingHom.ker χ) :=
  ⟨RingHom.ker ψ.1, RingHom.ker_isPrime _, by
    ext r
    simp [RingHom.mem_ker, fiber_apply_algebraMap]⟩

end AlgMax

section Headline

end Headline

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_SpecFib =====
section

/-!
# S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)

For `f : X ⟶ Y`, an affine open `V ⊆ Y` with `f ⁻¹ᵁ V` affine and `y ∈ V`, the scheme fibre
`f ⁻¹' {y}` is in bijection with the primes of `Γ(X, f ⁻¹ᵁ V)` lying over the prime of `y`.
Also the O1 count restated for `K = L` (an endomorphism's function field), where the two algebra
structures `R → K` must be passed by hand.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace RamanujanPetersson.IsogDegA

section SpecFib

variable {X Y : Scheme.{u}}

variable (f : X ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen (f ⁻¹ᵁ V))
  [Algebra Γ(Y, V) Γ(X, f ⁻¹ᵁ V)] (halg : algebraMap Γ(Y, V) Γ(X, f ⁻¹ᵁ V) = (f.app V).hom)
  (y : Y) (hy : y ∈ V)

/-- Points of the fibre ↦ primes over the prime of `y`. -/
noncomputable def fiberPrimes (x : f ⁻¹' {y}) :
    primesOver' Γ(X, f ⁻¹ᵁ V) (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
  ⟨(hU.primeIdealOf ⟨x.1, mem_preimage_of_eq f y hy x.1 x.2⟩).asIdeal,
    (hU.primeIdealOf _).isPrime,
    comap_primeIdealOf_eq f hV hU halg y hy x.1 x.2 _⟩

end SpecFib

section SelfField

end SelfField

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

/-- The `k`-point of `Spec k[ε]`. -/
noncomputable def ι0 : 𝟙_ (Over (Spec (.of k))) ⟶ DS k :=
  Over.homMk (Spec.map (fstC k)) (by
    have h : CommRingCat.ofHom (algebraMap k (DualNumber k)) ≫ fstC k = 𝟙 _ := by
      ext x; simp
    change Spec.map (fstC k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = 𝟙 _
    rw [← Spec.map_comp, h, Spec.map_id])

theorem DS_eq_closedPoint (x : PrimeSpectrum (DualNumber k)) : x = closedPoint (DualNumber k) := by
  have hε : (DualNumber.eps : DualNumber k) ∈ x.asIdeal := by
    rcases x.isPrime.mem_or_mem (show DualNumber.eps * DualNumber.eps ∈ x.asIdeal by
      rw [DualNumber.eps_mul_eps]; exact x.asIdeal.zero_mem) with h | h <;> exact h
  have hle : maximalIdeal (DualNumber k) ≤ x.asIdeal := by
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_le, Set.singleton_subset_iff]
    exact hε
  exact PrimeSpectrum.ext ((maximalIdeal.isMaximal _).eq_of_le x.isPrime.ne_top hle).symm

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

theorem fromSpecStalk_comp_hom : A.left.fromSpecStalk (pt A 1) ≫ A.hom = Spec.map (kS A) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq, kS]
  simp only [Spec.map_comp, Category.assoc]

end Tangent

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_SepFF =====
section

/-!
# S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)

`φ♯ : 𝒪_{A,φ e} → 𝒪_{A,e}` is formally unramified (file Sep). Composing with the localization
`𝒪_{A,e} → K(A)` and restricting scalars to `φ^* K(A)` makes `K(A) / φ^* K(A)` formally unramified,
hence separable. So `deg φ = [K(A) : φ^* K(A)]_s = #Ker φ(k)` (IsogDegA, L24 + L26).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

/-- The stalk-to-function-field maps intertwine `f.stalkMap x` and the function-field map. -/
theorem stalkSpec_ffMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X] [IrreducibleSpace Y]
    [IsDominant f] (x : X) :
    Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ (f x))) ≫
        ffMap f =
      f.stalkMap x ≫ X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x)) := by
  rw [ffMap, ← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp,
    ← Scheme.Hom.stalkSpecializes_stalkMap]

section Abstract

end Abstract

section Variety

end Variety

end RamanujanPetersson.IsogDegB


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

@[simp] theorem ptOfR_tprod (a : Fin g → (B →ₐ[k] R)) (b : Fin g → B) :
    ptOfR a (PiTensorProduct.tprod k b) = ∏ i, a i (b i) := by
  rw [ptOfR, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod, ptMLR_apply]

end PlusRing

end RamanujanPetersson.ThetaSquare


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

theorem ffMap_Spec_algebraMap {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S] (f : R ⟶ S)
    [IsDominant (Spec.map f)] (r : R) :
    (ffMap (Spec.map f)).hom (algebraMap R (Spec R).functionField r) =
      algebraMap S (Spec S).functionField (f r) := by
  have h2 := stalkMap_toStalk_apply f (genericPoint (Spec S)) r
  have h1 := StructureSheaf.toStalk_stalkSpecializes_apply (R := R)
    (specializes_of_eq (map_genericPoint (Spec.map f))) r
  simp only [ffMap, CommRingCat.comp_apply]
  erw [h1]
  exact h2

theorem isIso_ffMap_openImm {U C : Scheme.{u}} (ι : U ⟶ C) [IsOpenImmersion ι] [IrreducibleSpace U]
    [IrreducibleSpace C] [IsDominant ι] : IsIso (ffMap ι) := by
  have h : ∀ {a b : C} (e : a = b), IsIso (C.presheaf.stalkSpecializes (specializes_of_eq e)) := by
    rintro a b rfl
    have e1 : C.presheaf.stalkSpecializes (specializes_of_eq (rfl : a = a)) = 𝟙 _ :=
      TopCat.Presheaf.stalkSpecializes_refl _ _
    rw [e1]
    infer_instance
  haveI := h (map_genericPoint ι)
  unfold ffMap
  infer_instance

end FFSpec

section FFX1

end FFX1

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

/-- The comparison polynomial `V(b) = Σ_k p_k a^k b^(2g-k)` (`= b^(2g) P(a/b)` for `b ≠ 0`). -/
noncomputable def homPoly (a : ℚ) : ℚ[X] :=
  ∑ k ∈ range (2 * g + 1), C (D.charPoly.coeff k * a ^ k) * X ^ (2 * g - k)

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

variable {H : Type*} [CommGroup H] [DecidableEq H]

variable (φ : H → ℝ) (hφ : ∀ x y, φ (x * y) = φ x + φ y)
include hφ

/-- Lowest terms when every `φ y ≥ μ > 0`: below `μ` only the constant `1`, at height `μ` the
coefficient of `t` is `-count t Y`. -/
theorem onePoly_coeff_of_lt {μ : ℝ} (hμ : 0 < μ) (Y : Multiset H) (hY : ∀ y ∈ Y, μ ≤ φ y) :
    (∀ t, φ t < μ → (onePoly Y).coeff t = if t = 1 then 1 else 0) ∧
    (∀ t, φ t = μ → (onePoly Y).coeff t = -(Y.count t : ℤ)) := by
  induction Y using Multiset.induction_on with
  | empty =>
    refine ⟨fun t _ => by rw [onePoly_zero, coeff_one_apply], fun t ht => ?_⟩
    have h1 : t ≠ 1 := by
      intro h
      rw [h, grade_one φ hφ] at ht
      linarith
    simp [onePoly_zero, coeff_one_apply, h1]
  | cons y Y ih =>
    have hy := hY y (Multiset.mem_cons.2 (Or.inl rfl))
    obtain ⟨ih1, ih2⟩ := ih (fun z hz => hY z (Multiset.mem_cons_of_mem hz))
    rw [onePoly_cons]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hne : y⁻¹ * t ≠ 1 := by
        intro h
        have := congrArg φ h
        rw [grade_inv_mul φ hφ, grade_one φ hφ] at this
        linarith
      rw [coeff_one_sub_mul, ih1 t ht,
        ih1 (y⁻¹ * t) (by rw [grade_inv_mul φ hφ]; linarith), if_neg hne, sub_zero]
    · rw [coeff_one_sub_mul, ih2 t ht, ih1 (y⁻¹ * t) (by rw [grade_inv_mul φ hφ]; linarith),
        Multiset.count_cons]
      by_cases h : t = y
      · subst h
        simp only [inv_mul_cancel, if_true]
        push_cast
        ring
      · have hne : y⁻¹ * t ≠ 1 := by
          rw [ne_eq, inv_mul_eq_one]
          exact fun h' => h h'.symm
        simp [h, hne]

/-- The lowest term of `onePoly Y` when no `φ y` is `0`: it sits at height `σ ≤ 0`, and `σ = 0`
only when every `φ y > 0`. -/
theorem onePoly_coeff_inf (Y : Multiset H) (hY : ∀ y ∈ Y, φ y ≠ 0) :
    ∃ σ : ℝ, σ ≤ 0 ∧ (σ = 0 → ∀ y ∈ Y, 0 < φ y) ∧ (∃ t, φ t = σ ∧ (onePoly Y).coeff t ≠ 0) ∧
      ∀ t, φ t < σ → (onePoly Y).coeff t = 0 := by
  induction Y using Multiset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun _ y hy => by simp at hy, ⟨1, grade_one φ hφ, ?_⟩, fun t ht => ?_⟩
    · simp [onePoly_zero]
    · have h1 : t ≠ 1 := by
        intro h
        rw [h, grade_one φ hφ] at ht
        exact lt_irrefl _ ht
      simp [onePoly_zero, coeff_one_apply, h1]
  | cons y Y ih =>
    obtain ⟨σ, hσ, h0, ⟨t₀, ht₀, hc⟩, hlow⟩ :=
      ih (fun z hz => hY z (Multiset.mem_cons_of_mem hz))
    rcases lt_or_gt_of_ne (hY y (Multiset.mem_cons.2 (Or.inl rfl))) with hneg | hpos
    · refine ⟨φ y + σ, by linarith, fun h => by linarith, ⟨y * t₀, by rw [hφ, ht₀], ?_⟩,
        fun t ht => ?_⟩
      · rw [onePoly_cons, coeff_one_sub_mul, inv_mul_cancel_left,
          hlow (y * t₀) (by rw [hφ, ht₀]; linarith), zero_sub, neg_ne_zero]
        exact hc
      · rw [onePoly_cons, coeff_one_sub_mul, hlow t (by linarith),
          hlow (y⁻¹ * t) (by rw [grade_inv_mul φ hφ]; linarith), sub_zero]
    · refine ⟨σ, hσ, fun h z hz => ?_, ⟨t₀, ht₀, ?_⟩, fun t ht => ?_⟩
      · rcases Multiset.mem_cons.1 hz with rfl | hz
        · exact hpos
        · exact h0 h z hz
      · rw [onePoly_cons, coeff_one_sub_mul,
          hlow (y⁻¹ * t₀) (by rw [grade_inv_mul φ hφ, ht₀]; linarith), sub_zero]
        exact hc
      · rw [onePoly_cons, coeff_one_sub_mul, hlow t ht,
          hlow (y⁻¹ * t) (by rw [grade_inv_mul φ hφ]; linarith), sub_zero]

end Graded

/-! ### Step 2: in `ℤ[Multiplicative ℝ]`, `∏ (1 - [y]) = (1 - [c])^n` forces `Y = {c, ..., c}` -/

section Real

end Real

/-! ### Steps 1 and 3: from `ℂ` to the group rings and back -/

section Complex

theorem mapDomain_onePoly (Y : Multiset ℂˣ) :
    MonoidAlgebra.mapDomainRingHom ℤ logNorm (onePoly Y) = onePoly (Y.map logNorm) := by
  rw [onePoly, onePoly, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  simp only [Function.comp_apply, map_sub, map_one]
  congr 1
  exact MonoidAlgebra.mapDomain_single

end Complex

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Zeta =====
section

/-!
# Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)

* `deg_one_sub_X_pow`: `deg(1 - π^m) = ∏_j (1 - a_j^m)` over the roots `a_j` of `P_π` (A5).
* `card_ker_one_sub_X_pow`: `#Ker(1 - π^m) = deg(1 - π^m)` (D3, `p ∤ 1`).
* `roots_charPoly_eq`, `charPoly_map_eq_prod`: with `h_m = ∏_i (1 - ω_i^m)` and RH `|ω_i| = √q`, the complex
  roots of `P_π` are the `ω_i` and `P_π = ∏_i (X - ω_i)` (A6 via `multiset_eq_of_prod_one_sub_pow_sqrt`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ} (D : DegreeData π g p)

section Roots

end Roots

/-- (D3) for `1 - π^m`: `deg(1 - π^m) = #Ker(1 - π^m)` (here `p ≠ 1`, so `p ∤ 1`). -/
theorem card_ker_one_sub_X_pow (hp : p ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    D.deg (1 - X ^ m) = Nat.card (LinearMap.ker (aeval π (1 - X ^ m : ℤ[X]))) := by
  refine D.deg_eq_card_ker _ ?_
  rw [coeff_sub, coeff_one_zero, coeff_X_pow, if_neg (by omega), sub_zero]
  intro h
  exact hp (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h)

end DegreeData

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_JacAlg_Div =====
section

/-!
# Core B algebra, part 5: divisibility (unit S4-JacAlg, lemma L2 = route A1)

S4-CoreA writes `A[l^∞] ≃ (ℚ_l/ℤ_l)^s × Φ` with `Φ` finite and `l`-primary. Here `D` stands for the divisible
part and `Φ` for the finite part, both abstract:
* `card_tors_eq_mul`: `#(D × Φ)[n] = #D[n] * #Φ[n]` (through any `G ≃+ D × Φ`);
* `subsingleton_of_card_tors_eq`: if `#G[l] = #D[l]` (finite) and `Φ` is `l`-primary then `Φ = 0` (CB1);
* `DegreeData.card_tors`: `#A[n] = n^(2g)` for `p ∤ n` (the other half of A1, from (D2) + (D3)).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Polynomial

namespace DegreeData

variable {A : Type*} [AddCommGroup A] {π : Module.End ℤ A} {g p : ℕ} (D : DegreeData π g p)

include D in
/-- `#A[n] = n^(2g)` for `p ∤ n` (A1, first half, as torsion of `A`). -/
theorem card_tors (n : ℕ) (hn : ¬ (p : ℤ) ∣ n) : Nat.card (Tors A n) = n ^ (2 * g) := by
  rw [← D.card_ker_natCast n hn]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1, (mem_ker_natCast (π := π) n x.1).mpr x.2⟩
      invFun := fun y => ⟨y.1, (mem_ker_natCast (π := π) n y.1).mp y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end DegreeData

end RamanujanPetersson.JacAlg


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
/-- Rows `j + 1`: `Ext^(n+1)(L A, N) = 0` for `n < j`. -/
theorem ext_row_eq_zero : (j : ℕ) → (N : C) → Injective (R.obj N) →
    (∀ q : ℕ, q ≠ j → IsZero ((R.rightDerived (q + 1)).obj N)) → (n : ℕ) → n < j →
    ∀ x : Ext (L.obj A) N (n + 1), x = 0
  | 0, _, _, _, n, hn, _ => absurd hn (Nat.not_lt_zero n)
  | j + 1, N, hI, hN, 0, _, x => by
    have : Injective (R.obj N) := hI
    exact ext1_eq_zero adj A (injectiveResolution N) (hN 0 (by omega)) x
  | j + 1, N, hI, hN, n + 1, hn, x => by
    have : Injective (R.obj N) := hI
    have : R.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
    obtain ⟨y, rfl⟩ := (deltaEquiv (L.obj A) (injectiveResolution N) n (n + 1 + 1) rfl).surjective x
    rw [ext_row_eq_zero j (Qc (injectiveResolution N))
      (injective_RQc (injectiveResolution N) R (hN 0 (by omega)))
      (fun q hq => (hN (q + 1) (by omega)).of_iso (dsIso (injectiveResolution N) R q)) n (by omega) y,
      map_zero]

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_CdOne_KumOrb =====
section

/-!
# S4-PD (3)(iii)(K), part O: Galois orbits of primes and valuations mod `n`

`R → B` with a finite group `G` acting on the Dedekind domain `B` with invariants `R` (`Algebra.IsInvariant`),
`F = Frac B` with a compatible `G`-action.
* `smul_eq_pullH`: `w' = g • w` as ideals ⇒ `w' = pullH g⁻¹ w`;
* `dvd_sub_of_under_eq`: if `g • b / b` has `n`-divisible valuations for every `g`, then two primes of `B` over the
  same prime of `R` give congruent valuations of `b` mod `n` (transitivity of `G` on the fibre).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IsDedekindDomain
open scoped Pointwise

variable {R B : Type*} [CommRing R] [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {G : Type*} [Group G] [MulSemiringAction G B]

variable [Finite G] [SMulCommClass G R B] [Algebra.IsInvariant R B G]
  {F : Type*} [Field F] [Algebra B F] [IsFractionRing B F] [MulSemiringAction G F]

/-- **Valuations are constant mod `n` on a fibre** when every `g • b / b` has `n`-divisible valuations. -/
theorem dvd_sub_of_under_eq (hcomp : ∀ (g : G) (x : B), algebraMap B F (g • x) = g • algebraMap B F x)
    (n : ℤ) (b : F)
    (hb : ∀ (g : G) (w : HeightOneSpectrum B),
      n ∣ WithZero.log (w.valuation F (g • b)) - WithZero.log (w.valuation F b))
    (w w' : HeightOneSpectrum B) (h : w.asIdeal.under R = w'.asIdeal.under R) :
    n ∣ WithZero.log (w.valuation F b) - WithZero.log (w'.valuation F b) := by
  have := w.isPrime
  have := w'.isPrime
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R B G w.asIdeal w'.asIdeal h
  have hw' := smul_eq_pullH g w w' hg
  have hv : w'.valuation F b = w.valuation F (g⁻¹ • b) := by
    rw [hw']
    exact PicDescent.valuation_pullH (MulSemiringAction.toRingEquiv G B g⁻¹)
      (MulSemiringAction.toRingEquiv G F g⁻¹) (fun x => hcomp g⁻¹ x) w b
  rw [hv]
  have h2 := dvd_neg.2 (hb g⁻¹ w)
  rwa [neg_sub] at h2

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_CdOne_Trans =====
section

/-!
# S4-PD (3)(iii), part T: transport of `HypL` to `π₁^geo`

* `hypL_of_equiv`: `HypL` transports along an isomorphism of topological groups;
* `geoEquiv A K q : π₁^geo ≃* Gal(K_U / E₀)` with `E₀ = constFieldU A K q` the field generated by the constants
  (`fixingSubgroup_constFieldU`); it is a homeomorphism (`geoEquiv_continuous`, `geoEquiv_symm_continuous`:
  compact to Hausdorff);
* `hypL_pi1geo`: `HypL l Gal(K_U/E₀) → HypL l π₁^geo`;
* `exists_zeta_constFieldU`: `E₀` contains a primitive `N`-th root of unity (`N` prime to `p`);
* `AllC1 E₀ Ω`, `KumClosure l E₀ Ω`: the two field hypotheses of `hypL_of_field`, as named propositions;
* `hypL_pi1geo_of_field`: `HypL l π₁^geo` from `AllC1` and `KumClosure` for `K_U / E₀`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Tsen Topology RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer

set_option synthInstance.maxHeartbeats 400000 in
/-- The Kummer-closure hypothesis of `hypL_of_field`. -/
def KumClosure (l : ℕ) (E₀ Ω : Type*) [Field E₀] [Field Ω] [Algebra E₀ Ω] : Prop :=
  ∀ (E : IntermediateField E₀ Ω) (L : IntermediateField E Ω), FiniteDimensional E₀ E →
    FiniteDimensional E L → IsGalois E L → ∀ b : Lˣ, (∀ σ : Gal(L/E), ∃ c : Lˣ, σ • b / b = c ^ l) →
    ∃ a : E, a ≠ 0 ∧ ∃ y : Ω, y ^ l = algebraMap E Ω a * ((b : L) : Ω)

section Geo

end Geo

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

/-- Projective over `R[G]` (Higman's criterion). -/
def IsProj (ρ : Representation R G P) : Prop := ∃ E : P →ₗ[R] P, IsHigman ρ E

/-- `G`-equivariant linear maps. -/
def IsEquivariant (ρ : Representation R G P) (σ : Representation R G Q) (f : P →ₗ[R] Q) : Prop :=
  ∀ g : G, f ∘ₗ ρ g = σ g ∘ₗ f

variable {ρ : Representation R G P}

lemma IsHigman.apply {E : P →ₗ[R] P} (hE : IsHigman ρ E) (x : P) :
    ∑ h : G, ρ h (E (ρ h⁻¹ x)) = x := by
  have := LinearMap.congr_fun hE x
  simpa [LinearMap.sum_apply] using this

/-- The HS density `g ↦ Tr_R (ρ g⁻¹ ∘ φ ∘ E)`. -/
noncomputable def hsFun (ρ : Representation R G P) (E φ : P →ₗ[R] P) (g : G) : R :=
  LinearMap.trace R P (ρ g⁻¹ ∘ₗ φ ∘ₗ E)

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

variable (Λ : Type) [CommRing Λ] (Gf : Type) [Group Gf]

theorem leftRep_apply (x : Gf) (a : MonoidAlgebra Λ Gf) : leftRep Λ Gf x a = single x 1 * a := rfl

end Regular

section Lift

end Lift

section Cocycles

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf)

variable (Λ) in
/-- `G` acting on `Λ[Gf]` by left multiplication through `π`. -/
def regRep : Representation Λ G (MonoidAlgebra Λ Gf) := (leftRep Λ Gf).comp π

theorem regRep_apply (g : G) (a : MonoidAlgebra Λ Gf) : regRep Λ π g a = single (π g) 1 * a := rfl

end Cocycles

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
variable {ρ : Representation R G P}

lemma isHigman_iff_avg (E : P →ₗ[R] P) : IsHigman ρ E ↔ avg ρ ρ E = LinearMap.id := Iff.rfl

end Avg

section SES

end SES

section Perm

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}

open Classical in
/-- Higman datum of a module with a basis permuted by `G` with free orbits and a transversal `S`. -/
theorem isHigman_of_basis {ι : Type*} [MulAction G ι] (b : Module.Basis ι R P)
    (hb : ∀ (g : G) (i : ι), ρ g (b i) = b (g • i)) (S : Set ι)
    (hS : ∀ i, ∃! g : G, g⁻¹ • i ∈ S) :
    IsHigman ρ (b.constr R (fun i => if i ∈ S then b i else 0)) := by
  refine b.ext fun i => ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
  simp_rw [hb, Module.Basis.constr_basis]
  obtain ⟨g, hg, huniq⟩ := hS i
  rw [Finset.sum_eq_single g]
  · rw [if_pos hg, hb, smul_inv_smul]
  · intro h _ hne
    rw [if_neg (fun hh => hne (huniq h hh)), map_zero]
  · simp

lemma permRep_apply {X : Type*} [MulAction G X] (g : G) (f : X → R) (x : X) :
    permRep R G X g f x = f (g⁻¹ • x) := rfl

lemma permRep_single {X : Type*} [MulAction G X] [DecidableEq X] (g : G) (x : X) (r : R) :
    permRep R G X g (Pi.single x r) = Pi.single (g • x) r := by
  ext y
  simp only [permRep_apply, Pi.single_apply, inv_smul_eq_iff]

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

/-- Transport of cocycles along conjugation: `c ↦ (g ↦ ρ x (c (x⁻¹ g x)))`. -/
def conjMap (x : G) {Δ Δ' : Subgroup G} (hx : ∀ g ∈ Δ, x⁻¹ * g * x ∈ Δ') : Z1 ρ Δ' →ₗ[k] Z1 ρ Δ where
  toFun c := ⟨fun g => ρ x ((c : Δ' → M) (conjSub x hx g)), (mem_Z1 ρ Δ _).2
    ⟨(((mem_Z1 ρ Δ' _).1 c.2).1.comp_continuous (continuous_conjSub x hx)).comp (ρ x), fun g g' => by
      show ρ x ((c : Δ' → M) (conjSub x hx (g * g'))) =
        ρ x ((c : Δ' → M) (conjSub x hx g)) + ρ (g : G) (ρ x ((c : Δ' → M) (conjSub x hx g')))
      rw [conjSub_mul, ((mem_Z1 ρ Δ' _).1 c.2).2, map_add, rho_conjSub]⟩⟩
  map_add' c d := Subtype.ext (funext fun g => by
    show ρ x ((c : Δ' → M) (conjSub x hx g) + (d : Δ' → M) (conjSub x hx g)) =
      ρ x ((c : Δ' → M) (conjSub x hx g)) + ρ x ((d : Δ' → M) (conjSub x hx g))
    exact map_add _ _ _)
  map_smul' r c := Subtype.ext (funext fun g => by
    show ρ x (r • (c : Δ' → M) (conjSub x hx g)) = r • ρ x ((c : Δ' → M) (conjSub x hx g))
    exact map_smul _ _ _)

end Conj

section Frob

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

theorem mem_normSub (ϖ : Λ) (a : MonoidAlgebra Λ Gf) :
    a ∈ normSub S ϖ ↔ ∀ s : S, ∃ z, a * single ((s : Gf)⁻¹) 1 - a = ϖ • z := Iff.rfl

theorem psi_mem (ϖ : Λ) (p : MonoidAlgebra Λ Gf × MonoidAlgebra Λ Gf) : psi S ϖ p ∈ normSub S ϖ :=
  (mem_normSub S ϖ _).2 fun s => ⟨p.2 * single ((s : Gf)⁻¹) 1 - p.2, by
    rw [psi_apply, add_mul, mul_assoc, nS_mul_single, smul_mul_assoc, smul_sub]; abel⟩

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

theorem rcRep_eq_of_mem {x y : Gf} (h : y * x⁻¹ ∈ D) : rcRep D y = rcRep D x := by
  have := rcRep_mul D (y * x⁻¹) x h
  rwa [inv_mul_cancel_right] at this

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

end Sec

section LC

end LC

section Ind

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Δ : Subgroup G) (K : Subgroup G)
  (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hK in
theorem indK_mem (p : Δ.map π) (g : Δ) :
    (secOf π Δ p)⁻¹ * (g : G) * secOf π Δ ((π (g : G))⁻¹ * p) ∈ K := by
  have hq : (π (g : G))⁻¹ * (p : Gf) ∈ Δ.map π :=
    (Δ.map π).mul_mem ((Δ.map π).inv_mem (Subgroup.mem_map_of_mem π g.2)) p.2
  refine (hK _).2 ⟨Δ.mul_mem (Δ.mul_mem (Δ.inv_mem (secOf_mem π Δ _)) g.2) (secOf_mem π Δ _), ?_⟩
  rw [map_mul, map_mul, map_inv, secOf_map π Δ p.2, secOf_map π Δ hq]
  group

end Ind

section Norm

end Norm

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem zlift_ite {N : ℕ} (hN : (N : Λ) = 0) (P : Prop) [Decidable P] :
    zlift Λ N hN (if P then 1 else 0) = if P then 1 else 0 := by
  split_ifs
  · exact zlift_one hN
  · exact map_zero _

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

variable {k G : Type} [CommRing k] [Group G] {V W M : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M] {σ : Representation k G V} {ρ : Representation k G W} (f : IntertwiningMap σ ρ)

/-- The representation on `coker f`. -/
abbrev cokRep : Representation k G (W ⧸ LinearMap.range f.toLinearMap) :=
  ρ.quotient _ (range_le_comap_of_intertwining f)

end RExact

section Top

end Top

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobF =====
section

/-!
# S4-Swan (K2), part 15: fixed rings of Dedekind domains, and fixed fractions

* `isDedekindDomain_fixed`: if `S` is a Dedekind domain, finite and torsion-free over a Dedekind domain `R`, and
  `H` is a group of `R`-automorphisms of `S`, then the fixed ring `S^H = FixedPoints.subalgebra R S H` is a
  Dedekind domain (Noetherian as an `R`-submodule of `S`, dimension one as an integral extension of `R`,
  integrally closed because `S` is and `H` fixes the integral closure inside `Frac (S^H)`), and `S` is finite
  over it.
* `exists_fixed_mul_eq`: for a finite group `H` acting compatibly on `S` and `L = Frac S`, every `H`-fixed
  `x ∈ L` is a quotient of `H`-fixed elements of `S` (multiply by the norm `∏_h h b` of a denominator `b`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.Swan

section FixedRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G)

variable [Module.Finite R S]

variable [IsDedekindDomain R] [IsDedekindDomain S]

/-- The fixed ring of a group of automorphisms of a finite Dedekind extension is Dedekind. -/
theorem isDedekindDomain_fixed : IsDedekindDomain (FixedPoints.subalgebra R S H) := by
  set A := FixedPoints.subalgebra R S H
  have hN : IsNoetherian R A := isNoetherian_of_injective A.val.toLinearMap Subtype.val_injective
  have : Algebra.IsIntegral R A := isIntegral_fixedSubalgebra H
  refine (isDedekindDomain_iff A (FractionRing A)).2 ⟨inferInstance, isNoetherian_of_tower R hN,
    Ring.DimensionLEOne.of_isIntegral R A, ?_⟩
  intro x hx
  let FS := FractionRing S
  have hinj : Function.Injective (algebraMap A FS) := by
    rw [IsScalarTower.algebraMap_eq A S FS]
    exact (IsFractionRing.injective S FS).comp Subtype.val_injective
  let f : FractionRing A →ₐ[A] FS := IsFractionRing.liftAlgHom (g := Algebra.ofId A FS) hinj
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.tower_top (A := S) (hx.map f))
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hb0 : (b : S) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  have hfab : f (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) =
      algebraMap S FS a / algebraMap S FS b := by
    rw [map_div₀, AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply A S FS,
      IsScalarTower.algebraMap_apply A S FS]
    rfl
  have hsb : s * b = a := by
    apply IsFractionRing.injective S FS
    have hb' : algebraMap S FS b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S FS)).2 hb0
    rw [map_mul, hs, hfab, div_mul_cancel₀ _ hb']
  have hfix : ∀ σ : H, σ • s = s := by
    intro σ
    have h1 : σ • (s * (b : S)) = s * b := by rw [hsb]; exact a.2 σ
    rw [smul_mul', b.2 σ] at h1
    exact mul_right_cancel₀ hb0 h1
  refine ⟨⟨s, hfix⟩, f.toRingHom.injective ?_⟩
  change f (algebraMap A (FractionRing A) ⟨s, hfix⟩) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A S FS]
  exact hs

end FixedRing

section NormTrick

end NormTrick

end RamanujanPetersson.Swan

end

end

-- ===== S4.Def_RP_Cone_ResMax =====
section

/-!
# S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels

* `exists_stable`: finitely many families of subsets of `ℤ/N`, monotone along divisibility, are all constant on the
  multiples of one index `k₀`.
* `radVal` (valuation classes of the radicands of a level at `Q ∩ B_L`), `radVal_mono` (they grow along extensions in
  which inertia fixing the smaller level fixes the larger one).
* `exists_stable_tau`: for boundary primes `Q t` (`t` in a finite type) there are `k₀ > 0` and generators `τ t`
  normalised at every constant level `M ⊔ K(𝔽_{p^(e k)})` with `k₀ ∣ k` (from one normalisation per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial

noncomputable section

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Constant levels grow with divisibility. -/
theorem constLevel_le_of_dvd {k k' : ℕ} (hk' : 0 < k') (h : k ∣ k') : constLevel K p k ≤ constLevel K p k' := by
  refine IntermediateField.adjoin_le_iff.2 fun y hy => ?_
  have hy' : y ^ p ^ k = y := by
    rw [mem_rootSet] at hy
    simpa [sub_eq_zero] using hy.2
  obtain ⟨j, rfl⟩ := h
  exact mem_constLevel hk' (pow_pow_mul_eq hy' j)

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResCos =====
section

/-!
# S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)

`π : G →* Gf`, `Γ ≤ G`, subgroups `I s`. The cover points are `CosT = Σ s, π(Γ) ⧸ π(Γ ∩ I s)` (left cosets), with lifts
`cosX t ∈ Γ` of the coset representatives (`cosX = 1` on the trivial coset).

* `cos_rep`: every `p ∈ π(Γ)` lies in exactly one coset `π(x_t) π(Γ ∩ I s)` over `s` (the `hrep` field of `ResDat`).
* `cos_cover`, `cos_disj`: for an action of `G` with `I s ≤ Stab(P s)`, every `γ • P s` (`γ ∈ Γ`) is `g • (x_t • P s)` with
  `g ∈ Γ ∩ ker π`, and such a `t` is unique when `Γ`-conjugate base points coincide and `Γ`-stabilisers lie in `I s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

section Cos

variable {G Gf : Type} [Group G] [Group Gf] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

open Classical in
/-- A lift to `Γ` of the coset representative (`1` on the trivial coset). -/
def cosX (t : CosT π Γ I) : G :=
  if t.2 = ((1 : Γ.map π) : (Γ.map π) ⧸ cosD π Γ I t.1) then 1
  else Classical.choose (Subgroup.mem_map.1 (Quotient.out t.2).2)

variable {π Γ I}

variable [Finite S] [Finite Gf]

instance finite_cosT : Finite (CosT π Γ I) := by
  have : ∀ s : S, Finite ((Γ.map π) ⧸ cosD π Γ I s) := fun s => Quotient.finite _
  exact Finite.instSigma

end Cos

section Act

end Act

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

/-- Local and cover-level input for `ResHyp`: generators `σ s` with `LocGen`, cover points `t` over `sh t` with
`y t = x t σ (sh t) (x t)⁻¹ ∈ Γ_H`, the coset condition `hrep`, the residue theorem `hR`, existence `hE`. -/
structure ResDat where
  σ : S → G
  hσ : ∀ s, σ s ∈ Γ ⊓ I s
  hσπ : ∀ s, π (σ s) = 1
  J : S → Subgroup G
  hJ : ∀ s g, g ∈ J s ↔ g ∈ Γ ⊓ I s ∧ π g = 1
  hloc : ∀ s, LocGen (J s) (I s) N ⟨σ s, (hJ s (σ s)).2 ⟨hσ s, hσπ s⟩⟩
  ΓH : Subgroup G
  hΓH : ∀ g, g ∈ ΓH ↔ g ∈ Γ ∧ π g = 1
  sh : T → S
  x : T → G
  hx : ∀ t, x t ∈ Γ
  y : T → ΓH
  hy : ∀ t, (y t : G) = x t * σ (sh t) * (x t)⁻¹
  hrep : ∀ s, ∀ p ∈ Γ.map π, ∃! t, sh t = s ∧ (π (x t))⁻¹ * p ∈ (Γ ⊓ I s).map π
  hR : ∀ χ : ΓH → ZMod N, IsLocallyConstant χ → (∀ a b, χ (a * b) = χ a + χ b) → ∑ t, χ (y t) = 0
  hE : ∀ c : T → ZMod N, ∑ t, c t = 0 → ∃ χ : ΓH → ZMod N, IsLocallyConstant χ ∧
    (∀ a b, χ (a * b) = χ a + χ b) ∧ ∀ t, χ (y t) = c t
  s0 : S

namespace ResDat

end ResDat

end Dat

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResAsm =====
section

/-!
# S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart

S3 setting (`F / 𝔽_q`, chart `(Rfin, F, Rinf)`), boundary primes `P s` (one per `π₁^geo`-orbit), a finite level
`M ≤ K_U` with `π : π₁ → Gf` (`Gf` finite, `ker π = Gal(K_U/M)`), and `N` prime to `p`.

* `conj_mem_inertia_smul`: `x I(Q) x⁻¹ ⊆ I(x • Q)`; `Inert Q := I(Q)`, `Jt π Q := I(Q) ∩ ker π`.
* `cosQA`, `cosB`, `cosQA_base`: the cover points `x_t • P (sh t)` and the base points (trivial cosets), with the
  cover / disjointness / inertia facts proved for a general chart `(A, K, R0)` (elaboration note: statements in the
  concrete S3 chart never mention `Ideal.inertia` or a generic `[MulAction]` term directly; they go through these
  chart-generic abbreviations, which instantiate cheaply).
* `exists_norm_tau_fin` (level data discharged) is in `Def_RP_Cone_ResAsmFin`.
* The assembly `exists_resDat` is in `Def_RP_Cone_ResAsm2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Conj

end Conj

section Gen

variable {G Gf : Type} [Group G] [Group Gf] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- The base point over `s` (the trivial coset). -/
abbrev cosB (s : S) : CosT π Γ I := ⟨s, ((1 : Γ.map π) : (Γ.map π) ⧸ cosD π Γ I s)⟩

theorem locGen_of_eq {H : Type} [Group H] [TopologicalSpace H] {J I1 I2 : Subgroup H} {N : ℕ} {τ : J}
    (h : I1 = I2) (hl : PerfectCx.LocGen J I1 N τ) : PerfectCx.LocGen J I2 N τ := by
  subst h
  exact hl

end Gen

section CosA

end CosA

section S3

end S3

end

end Residue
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

theorem pushc_mem_Z1c {f : M →ₗ[k] N} (hf : IsEquivariant ρ ρ' f) {p : (Γ → M) × (S → M)}
    (hp : p ∈ Z1c ρ Γ I) : pushc Γ f p ∈ Z1c ρ' Γ I :=
  ⟨push_mem_Z1 Γ hf hp.1, fun s g hg => by
    show f (p.1 g) = ρ' g (f (p.2 s)) - f (p.2 s)
    rw [hp.2 s g hg, map_sub, hf]⟩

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

variable (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ)

/-- The element of `f_* M` extending an equivariant function on `Γ`. -/
def coindOf (φ : Γ → M) (hφ : EquivOnΓ Γ H σ φ) : coindV H.subtype σ :=
  ⟨coindExt Γ H σ hcov φ, coindExt_mem Γ H σ hcov φ hφ⟩

end Ext

/-! ## Degree 0 -/

/-! ## Degree 1: the map -/

/-! ## Degree 1: surjectivity (the Shapiro lift) -/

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

/-- **The relative data is a relative cocycle.** -/
theorem relPair_mem (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (hfix : ∀ s, ∀ τ ∈ I s, ρE τ (w' s) = w' s) (hcl : IsLocallyConstant (extCocycle h w)) :
    relPair h w w' hp ∈ CurveCoh.Z1c ρ ⊤ I := by
  refine ⟨(CurveCoh.mem_Z1 _ _ _).2 ⟨hcl.comp_continuous continuous_subtype_val,
    fun g g' => isCocycle_extCocycle h w g.1 g'.1⟩, fun s g hg => h.inj ?_⟩
  show i (extCocycle h w g.1) = i (ρ (g : P) (relB h w w' hp s) - relB h w w' hp s)
  have e1 : i (ρ (g : P) (relB h w w' hp s)) = ρE (g : P) (i (relB h w w' hp s)) := by
    rw [← LinearMap.comp_apply i (ρ (g : P)), h.equiv_i (g : P), LinearMap.comp_apply]
  rw [i_extCocycle, map_sub, e1, i_relB, map_sub, hfix s (g : P) hg]
  abel

section Phi

end Phi

end RamanujanPetersson.EtCompact.RelAlg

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

/-- **`(Q ← j_* G)_s̄ ≫ bdStkIso = 𝟙`** off `U`. -/
theorem g_bdStk (x : X) (hx : x ∉ Set.range j) :
    ((geomPtAt x).stalkF Λ).map (bdSC j G).g ≫ (bdStkIso j G x hx).hom = 𝟙 _ := by
  show ((geomPtAt x).stalkF Λ).map (cokernel.π (cnt j G)) ≫ (bdStkIso j G x hx).hom = 𝟙 _
  rw [bdStkIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom, ← Category.assoc,
    π_comp_cokernelIsoOfEq_hom, cokernelZeroIsoTarget_hom, cokernel.π_desc]

end Gen

end RamanujanPetersson.EtCompact.RelDat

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

/-- Abstract cotrace data for an extension `L / K` of function fields given by `RR.Data`. -/
structure Cotrace (dK : Data Fq K ιK) (dL : Data Fq L ιL) where
  pr : ιL → ιK
  sec : ιK → ιL
  pr_sec : ∀ P, pr (sec P) = P
  fib_finite : ∀ P, {Q | pr Q = P}.Finite
  e : ιL → ℕ
  d : ιL →₀ ℤ
  d_nonneg : 0 ≤ d
  tr : L →ₗ[K] K
  v_algebraMap : ∀ Q (c : K), dL.v Q (algebraMap K L c) = dK.v (pr Q) c ^ e Q
  trace_le : ∀ P (n : ℤ) (y : L), (∀ Q, pr Q = P → dL.v Q y ≤ exp ((e Q : ℤ) * n + d Q)) →
    dK.v P (tr y) ≤ exp n
  trace_sharp : ∀ Q0 (n : ℤ), ∃ y : L, (∀ Q, pr Q = pr Q0 →
    dL.v Q y ≤ exp ((e Q : ℤ) * n + d Q + Finsupp.single Q0 1 Q)) ∧ dK.v (pr Q0) (tr y) = exp (n + 1)
  resid : ∀ P (n : ℤ) (z w : K), dK.v P z ≤ exp (n + 1) → dK.v P w = exp (n + 1) →
    ∃ c : K, dK.v P c ≤ 1 ∧ dK.v P (z - c * w) ≤ exp n
  approx : ∀ P (α : ιL → L) (E : ιL → ℤ), ∃ y : L, ∀ Q, pr Q = P → dL.v Q (α Q - y) ≤ exp (E Q)

namespace Cotrace

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_A_Gen =====
section

/-!
# S4-GOS-A, part 2: the conductor of `A[ϖ]` in a totally ramified extension

`S / A` is a finite torsion-free extension of Dedekind domains with Galois group `G` (`IsGaloisGroup G A S`) and
`Q` is a height-one prime of `S` with finite residue field whose inertia group is all of `G` (`hI`). Then `Q` is the
only prime of `S` over `q = Q ∩ A` (`eq_of_map_le`), so `Q ^ k ⊆ q S` for some `k`; every element of `S` is
`Q`-adically approximated by `A[ϖ]` for a uniformizer `ϖ` (`exists_adjoin_sub_mem`, residue field of `S` = that of
`A` by `Swan.exists_inertia_fixed_sub_mem`), and Nakayama over `q` gives `t ∈ A \ q` with `t S ⊆ A[ϖ]`, i.e. the
conductor of `A[ϖ]` is prime to `Q` (`exists_mem_conductor_not_mem`). No completion is used.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped Classical Pointwise

namespace RamanujanPetersson.GOS

section Tot

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G A S]
  (Q : HeightOneSpectrum S) (hI : ∀ σ : G, σ ∈ Q.asIdeal.inertia G)

omit [IsDedekindDomain A] [Module.Finite A S] [Module.IsTorsionFree A S] in
include hI in
theorem exists_algebraMap_sub_mem [Finite (S ⧸ Q.asIdeal)] (y : S) :
    ∃ a : A, y - algebraMap A S a ∈ Q.asIdeal := by
  have := Q.isMaximal
  obtain ⟨b, hb, hyb⟩ := Swan.exists_inertia_fixed_sub_mem (R := A) (G := G) Q.asIdeal y
  obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) b (fun σ => hb σ (hI σ))
  exact ⟨a, hyb⟩

include hI in
theorem exists_pow_le_map : ∃ k : ℕ, Q.asIdeal ^ k ≤ (Q.under A).asIdeal.map (algebraMap A S) := by
  have := Q.isMaximal
  have hne : (Q.under A).asIdeal.map (algebraMap A S) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A S)).not.mpr
      (Q.under A).ne_bot
  obtain ⟨J, hQJ, heq⟩ := Ideal.eq_prime_pow_mul_coprime hne Q.asIdeal
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
    have hMQ : M = Q.asIdeal := eq_of_map_le Q hI M (by rw [heq]; exact Ideal.mul_le_right.trans hJM)
    exact Q.isPrime.ne_top (top_le_iff.1 (hQJ ▸ sup_le le_rfl (hMQ ▸ hJM)))
  rw [hJ, Ideal.mul_top] at heq
  exact ⟨_, heq.symm.le⟩

end Tot

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_A_Min =====
section

/-!
# S4-GOS-A, part 3: the minimal polynomial of an element with trivial stabilizer

`S / A` is a finite torsion-free extension of Dedekind domains with Galois group `G`. If `σ ϖ = ϖ` only for
`σ = 1`, then `minpoly A ϖ` maps to `∏_σ (X - σ ϖ)` (`minpoly_map_eq_charpoly`), has degree `|G|`,
`f'(ϖ) = ∏_{σ ≠ 1} (ϖ - σ ϖ)` (`aeval_derivative_minpoly`), and `ϖ` generates `Frac S` over `Frac A`
(`adjoin_eq_top`), the hypothesis of Mathlib's `conductor_mul_differentIdeal`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial IntermediateField
open scoped Classical nonZeroDivisors

namespace RamanujanPetersson.GOS

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Min

variable {A S : Type*} [CommRing A] [IsDedekindDomain A] [CommRing S] [IsDedekindDomain S]
  [Algebra A S] [Module.Finite A S] [Module.IsTorsionFree A S]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G S] [IsGaloisGroup G A S]

variable {ϖ : S} (hst : ∀ σ : G, σ • ϖ = ϖ → σ = 1)

include hst in
/-- Hilbert's formula for `f'(ϖ)`: `f'(ϖ) = ∏_{σ ≠ 1} (ϖ - σ ϖ)`. -/
theorem aeval_derivative_minpoly :
    aeval ϖ (derivative (minpoly A ϖ)) = ∏ σ ∈ Finset.univ.erase (1 : G), (ϖ - σ • ϖ) := by
  rw [aeval_def, ← eval_map, ← derivative_map, minpoly_map_eq_charpoly hst,
    MulSemiringAction.charpoly_eq, derivative_prod_finset, eval_finsetSum,
    Finset.sum_eq_single (1 : G)]
  · simp [eval_prod]
  · intro σ _ hσ
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := 1)
      (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ _⟩) (by simp), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

include hst in
/-- `ϖ` generates the fraction field extension. -/
theorem adjoin_eq_top :
    Algebra.adjoin (FractionRing A) {algebraMap S (FractionRing S) ϖ} = ⊤ := by
  have hint : IsIntegral A ϖ := Algebra.IsIntegral.isIntegral ϖ
  set x := algebraMap S (FractionRing S) ϖ
  have hxA : IsIntegral A x := hint.map (IsScalarTower.toAlgHom A S (FractionRing S))
  have hxK : IsIntegral (FractionRing A) x := hxA.tower_top
  have hmin : minpoly (FractionRing A) x = (minpoly A ϖ).map (algebraMap A (FractionRing A)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing A) hxA,
      minpoly.algebraMap_eq (IsFractionRing.injective S (FractionRing S))]
  have hdeg : Module.finrank (FractionRing A) (FractionRing A)⟮x⟯ = Fintype.card G := by
    rw [IntermediateField.adjoin.finrank hxK, hmin, (minpoly.monic hint).natDegree_map,
      natDegree_minpoly hst]
  have hfin : Module.finrank (FractionRing A) (FractionRing S) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, IsGaloisGroup.card_eq_finrank' G A S,
      IsFractionRing.finrank_eq A (FractionRing A) S (FractionRing S)]
  have : FiniteDimensional (FractionRing A) (FractionRing S) := .of_isLocalization A S A⁰
  have htop : (FractionRing A)⟮x⟯ = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [hdeg, IntermediateField.finrank_top', hfin])
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxK.isAlgebraic, htop,
    IntermediateField.top_toSubalgebra]

end Min

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_MASCH =====
section

/-!
# S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order

For a finite group `G` with `|G|` invertible in the field `k`: the averaging map kills exactly the coinvariant kernel
(`coinvariantsKer_eq_ker_averageMap`), so **`finrank_coinvariants_eq_invariants`**: `dim V_G = dim V^G`.
Also `invariants_comp_map`: the invariants of `H ≤ G` acting through `f : G →* Gf` are those of `f(H)`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

open Representation Module

section Masch

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

theorem mk_averageMap [Invertible (Fintype.card G : k)] (v : V) :
    Coinvariants.mk ρ (ρ.averageMap v) = Coinvariants.mk ρ v := by
  rw [averageMap_eq_smul_sum, map_smul, map_sum]
  simp only [Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]

end Masch

section Sub

end Sub

end RamanujanPetersson.GOS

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

variable {G G' B B' : Type} [Group G] [Group G'] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G' B']

theorem inertia_eq_bot_of_injective (f : B →+* B') (r : G' →* G) (hr : Function.Injective r)
    (hf : ∀ (σ : G') (b : B), f (r σ • b) = σ • f b)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (Q' : Ideal B') (hQ' : Q'.IsPrime) :
    Q'.inertia G' = ⊥ := by
  have hP : (Q'.comap f).IsPrime := Ideal.IsPrime.comap _
  rw [eq_bot_iff]
  intro σ hσ
  have hin := mem_inertia_comap f r hf Q' hσ
  rw [h _ hP, Subgroup.mem_bot] at hin
  rw [Subgroup.mem_bot]
  exact hr (hin.trans r.map_one.symm)

end InertiaHom

section Ext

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

variable {G B : Type} [Group G] [CommRing B] [MulSemiringAction G B]

/-- Inertia is stable under conjugation: `g⁻¹ σ g` is inertial at the prime translated by `g`. -/
theorem conj_mem_inertia (g : G) (Q : Ideal B) {σ : G} (hσ : σ ∈ Q.inertia G) :
    g⁻¹ * σ * g ∈ (Q.comap (MulSemiringAction.toRingHom G B g)).inertia G :=
  mem_inertia_comap (MulSemiringAction.toRingHom G B g) (fun τ => g⁻¹ * τ * g)
    (fun τ b => by
      rw [MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply, smul_smul, smul_smul]
      congr 1
      group) Q hσ

end Conj

section Fix

end Fix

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

variable {L₁ L₂ : Type} [Field L₁] [Field L₂] (k : L₁ ≃+* L₂) (q : ℕ)

theorem isConst_iff_of_ringEquiv (x : L₁) : IsConst q (k x) ↔ IsConst q x :=
  ⟨fun h => by simpa using h.map k.symm, fun h => h.map k⟩

theorem fixConst_iff_of_conj (σ₁ : L₁ → L₁) (σ₂ : L₂ → L₂) (h : ∀ x, σ₂ (k x) = k (σ₁ x)) :
    (∀ x, IsConst q x → σ₁ x = x) ↔ (∀ y, IsConst q y → σ₂ y = y) := by
  constructor
  · intro h1 y hy
    have hy' : IsConst q (k.symm y) :=
      (isConst_iff_of_ringEquiv k q _).1 (by rwa [RingEquiv.apply_symm_apply])
    have h3 := h (k.symm y)
    rw [RingEquiv.apply_symm_apply, h1 _ hy', RingEquiv.apply_symm_apply] at h3
    exact h3
  · intro h2 x hx
    apply k.injective
    rw [← h, h2 _ ((isConst_iff_of_ringEquiv k q x).2 hx)]

theorem frobConst_iff_of_conj (σ₁ : L₁ → L₁) (σ₂ : L₂ → L₂) (h : ∀ x, σ₂ (k x) = k (σ₁ x)) :
    (∀ x, IsConst q x → σ₁ x = x ^ q) ↔ (∀ y, IsConst q y → σ₂ y = y ^ q) := by
  constructor
  · intro h1 y hy
    have hy' : IsConst q (k.symm y) :=
      (isConst_iff_of_ringEquiv k q _).1 (by rwa [RingEquiv.apply_symm_apply])
    have h3 := h (k.symm y)
    rw [RingEquiv.apply_symm_apply, h1 _ hy', map_pow, RingEquiv.apply_symm_apply] at h3
    exact h3
  · intro h2 x hx
    apply k.injective
    rw [← h, h2 _ ((isConst_iff_of_ringEquiv k q x).2 hx), map_pow]

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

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

-- ===== S4.Def_RP_Lefschetz_PtFix =====
section

/-!
# S4-Lefschetz, L5c1: generic point-count bookkeeping

* `card_algHom_eq_fixed`: `k`-points of a `k`-algebra `R` (`k` finite, `|k| = Q`) are the `Ω`-points `v` of `R`
  with `v ∘ (k → R) = ι` and `v ^ Q = v`.
* `card_fixed_ptRes_pred`: `card_fixed_ptRes` with an extra condition `Rp` on the points (constant on fibers),
  and `finite_fixed_ptRes_pred` (the counted points form a finite set).
* `card_eq_sum_fiber`: counting a set of points by their restrictions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtFixGen

/-- **`k`-points as `Fr_Q`-fixed `Ω`-points.** -/
theorem card_algHom_eq_fixed {k R Ω : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] [Field Ω]
    (ι : k →+* Ω) :
    Nat.card (R →ₐ[k] k) =
      Nat.card {v : R →+* Ω // v.comp (algebraMap k R) = ι ∧ ∀ r, v r ^ Fintype.card k = v r} := by
  classical
  have hι : Function.Injective ι := ι.injective
  let Φ : (R →ₐ[k] k) →
      {v : R →+* Ω // v.comp (algebraMap k R) = ι ∧ ∀ r, v r ^ Fintype.card k = v r} :=
    fun f => ⟨ι.comp f.toRingHom,
      RingHom.ext fun a => by
        show ι (f (algebraMap k R a)) = ι a
        exact congrArg ι (f.commutes a),
      fun r => by
        show ι (f r) ^ Fintype.card k = ι (f r)
        rw [← map_pow, FiniteField.pow_card]⟩
  refine Nat.card_congr (Equiv.ofBijective Φ ⟨fun f f' h => ?_, fun v => ?_⟩)
  · ext r
    exact hι (RingHom.congr_fun (congrArg Subtype.val h) r)
  · choose c hc using fun r => mem_range_of_pow_card_pt ι (v.2.2 r)
    refine ⟨{ toFun := c
              map_one' := hι (by rw [hc, map_one, map_one])
              map_mul' := fun x y => hι (by rw [hc, map_mul, map_mul, hc, hc])
              map_zero' := hι (by rw [hc, map_zero, map_zero])
              map_add' := fun x y => hι (by rw [hc, map_add, map_add, hc, hc])
              commutes' := fun a => hι (by rw [hc]; exact RingHom.congr_fun v.2.1 a) }, ?_⟩
    exact Subtype.ext (RingHom.ext fun r => hc r)

end PtFixGen

section PtFix

end PtFix

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockCov =====
section

/-!
# S4-Lefschetz, L3f2a: block data in the `Rfin` chart

`coind_triv_eq_one` / `isOpen_ker_coind_triv`: the coinduced trivial representation from an open subgroup of a compact
group has open kernel. `isLocalRing_zmod_pow`: `ℤ/l^n` is local. `exists_block_c0`: a fixed block gives
`ψ^m = c0 g` with `c0 ∈ Γ`, `π g = a γ⁻¹ a⁻¹`. `exists_blockCover`: for `g = c0⁻¹ φ⁻¹^m` the cover `E` with
`#k'_E = q^m`, a Frobenius lift `σ` of `E` with `thetaE σ = g⁻¹`, and `x ∈ range thetaE ↔ π x = 1` on `Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a Representation

section CoindKer

variable {k G' : Type} [CommRing k] [Group G'] (U : Subgroup G') (σH : Representation k U k) (hσ : ∀ h, σH h = 1)

include hσ in
theorem isOpen_ker_coind_triv [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    (hU : IsOpen (U : Set G')) : IsOpen ((coind U.subtype σH).ker : Set G') := by
  have := Subgroup.quotient_finite_of_isOpen U hU
  have := Subgroup.finiteIndex_of_finite_quotient (H := U)
  have hc : IsOpen (U.normalCore : Set G') :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (Subgroup.isClosed_of_isOpen U hU))
  refine Subgroup.isOpen_mono (fun x hx => ?_) hc
  exact coind_triv_eq_one U σH hσ x fun y => hx y

end CoindKer

section BlockCover

end BlockCover

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockTr =====
section

/-!
# S4-Lefschetz, L3b: traces over a block decomposition

Pure linear algebra over a commutative ring `R`, on a free finite module `V`.
* `trace_eq_sum_blocks`: for a family of endomorphisms `P ω` summing to `1`, `tr f = Σ_ω tr (P ω * f)`;
* `trace_block_eq_zero`: if the `P ω` are orthogonal idempotents and `f` moves block `ω` to block `s ω`
  (`P (s ω) * f = f * P ω`), then a block that is not fixed by `s` contributes `0`;
* `trace_eq_sum_fixed` (headline): `tr f = Σ_{ω, s ω = ω} tr (P ω * f)`;
* `trace_transfer`: if `q : V → W`, `j : W → V` with `q ∘ j = id` and `q ∘ op = g ∘ q`, then
  `tr (j ∘ q ∘ op) = tr g`; `trace_block_transfer` is the same with `P ω = j ∘ q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

section BlockTr

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {W : Type*} [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]

theorem trace_block_transfer (P : Module.End R V) (q : V →ₗ[R] W) (j : W →ₗ[R] V)
    (hP : P = j ∘ₗ q) (hqj : q ∘ₗ j = LinearMap.id)
    (op : Module.End R V) (g : Module.End R W) (hop : q ∘ₗ op = g ∘ₗ q) :
    LinearMap.trace R V (P * op) = LinearMap.trace R W g := by
  rw [hP, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  exact trace_transfer q j hqj op g hop

end BlockTr

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockAlg =====
section

/-!
# S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`

Pure algebra. For a subgroup `P` of a group `Gf`, the blocks are the right cosets `P x`
(`Blk P`, the quotient by `QuotientGroup.rightRel P`), and `eB P ω` is the coefficient projection of
`Λ[Gf]` onto the block `ω`.
* `sum_eB`, `eB_mul`: the `eB P ω` are orthogonal idempotents summing to `1`;
* `eB_left`: left multiplication by `single p 1`, `p ∈ P`, commutes with every `eB P ω`;
* `blkShift`, `eB_shift`: for `u` normalizing `P`, `F ↦ single u 1 * F * single v 1` maps block `ω`
  to block `blkShift P u v hu ω` (the block of `u x v`);
* `blkShift_fixed_iff`: the block of `a` is fixed iff `u * a * v * a⁻¹ ∈ P`.
-/

set_option autoImplicit false

universe u

namespace RamanujanPetersson
namespace Lefschetz

open MonoidAlgebra

section BlockAlg

variable {Λ : Type*} [CommRing Λ] {Gf : Type u} [Group Gf] (P : Subgroup Gf)

theorem sum_eB [Finite Gf] : ∑ ω, (eB P ω : Module.End Λ (MonoidAlgebra Λ Gf)) = 1 := by
  refine LinearMap.ext fun F => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [LinearMap.sum_apply, coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (blk P x) (fun ω _ hω => coeff_eB_of_ne P (Ne.symm hω) F)
      (fun h => absurd (Finset.mem_univ _) h), coeff_eB_of_eq P rfl]
  rfl

theorem eB_mul (ω ω' : Blk P) :
    (eB P ω * eB P ω' : Module.End Λ (MonoidAlgebra Λ Gf)) = if ω = ω' then eB P ω else 0 := by
  refine LinearMap.ext fun F => MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [Module.End.mul_apply]
  by_cases h : ω = ω'
  · rw [if_pos h, ← h]
    by_cases hx : blk P x = ω
    · rw [coeff_eB_of_eq P hx, coeff_eB_of_eq P hx]
    · rw [coeff_eB_of_ne P hx, coeff_eB_of_ne P hx]
  · rw [if_neg h, LinearMap.zero_apply, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hx : blk P x = ω
    · rw [coeff_eB_of_eq P hx, coeff_eB_of_ne P fun h' => h (hx.symm.trans h')]
    · rw [coeff_eB_of_ne P hx]

theorem eB_single (ω : Blk P) (x : Gf) (r : Λ) :
    eB P ω (single x r) = if blk P x = ω then single x r else 0 := by
  classical
  by_cases h : blk P x = ω
  · rw [if_pos h]
    refine MonoidAlgebra.ext (Finsupp.ext fun y => ?_)
    by_cases hy : blk P y = ω
    · rw [coeff_eB_of_eq P hy]
    · rw [coeff_eB_of_ne P hy, coeff_single, Finsupp.single_apply, if_neg]
      rintro rfl
      exact hy h
  · rw [if_neg h]
    refine MonoidAlgebra.ext (Finsupp.ext fun y => ?_)
    rw [coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hy : blk P y = ω
    · rw [coeff_eB_of_eq P hy, coeff_single, Finsupp.single_apply, if_neg]
      rintro rfl
      exact h hy
    · rw [coeff_eB_of_ne P hy]

theorem eB_left {p : Gf} (hp : p ∈ P) (ω : Blk P) (F : MonoidAlgebra Λ Gf) :
    eB P ω (single p 1 * F) = single p 1 * eB P ω F := by
  refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  have hx : blk P (p⁻¹ * x) = blk P x := blk_mul_left P (P.inv_mem hp) x
  simp only [coeff_eB, coeff_single_mul_apply, one_mul]
  rw [hx]

theorem eB_shift (u v : Gf) (hu : u ∈ Subgroup.normalizer (P : Set Gf)) (ω : Blk P) (F : MonoidAlgebra Λ Gf) :
    eB P (blkShift P u v hu ω) (single u 1 * F * single v 1) = single u 1 * eB P ω F * single v 1 := by
  refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  have hx : blk P x = blkShift P u v hu (blk P (u⁻¹ * (x * v⁻¹))) := by
    rw [blkShift_blk]
    congr 1
    group
  simp only [coeff_eB, coeff_mul_single_apply, coeff_single_mul_apply, one_mul, mul_one]
  by_cases h : blk P (u⁻¹ * (x * v⁻¹)) = ω
  · rw [if_pos h, if_pos (hx.trans (congrArg (blkShift P u v hu) h))]
  · rw [if_neg h, if_neg fun h' => h ((blkShift P u v hu).injective (hx.symm.trans h'))]

end BlockAlg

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

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) (G' : Subgroup G)

theorem downΓh_cont : Continuous (downΓh Γ G') :=
  continuous_induced_rng.2 (show Continuous fun y : ↥(Γ.subgroupOf G') => ((y : G') : G) from
    continuous_subtype_val.comp continuous_subtype_val)

variable {Γ G'} (hΓ : Γ ≤ G')

theorem liftΓh_cont : Continuous (liftΓh hΓ) :=
  continuous_induced_rng.2 (continuous_induced_rng.2
    (show Continuous fun x : Γ => (x : G) from continuous_subtype_val))

end Homs

section Tri2

end Tri2

section Cone

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) {H G' : Subgroup G}
  (σH : Representation Λ (H.subgroupOf G') Λ)

/-- The cone `[NB → Z¹(Γ ∩ G'; NB) × NB^S → Π_s Z¹((Γ ⊓ I s) ∩ G'; NB)]` as an `ℕ`-indexed family. -/
abbrev KN : ℕ → Type :=
  Tri (NB σH) (Z1 (σB σH) (Γ.subgroupOf G') × (S → NB σH))
    ((s : S) → Z1 (σB σH) (Γ.subgroupOf G' ⊓ (I s).subgroupOf G'))

end Cone

section Free

end Free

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf]

theorem blk_bRep (P : Subgroup Gf) (ω : Blk P) : blk P (bRep P ω) = ω := (blk_surjective P ω).choose_spec

end TotC

section Blocks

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

theorem trace_pow_eq_of_comm {k : Type} [CommRing k] {N₁ N₂ : Type} [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] (e : N₁ ≃ₗ[k] N₂) (f : Module.End k N₁) (g : Module.End k N₂)
    (hfg : ∀ x, e (f x) = g (e x)) (m : ℕ) :
    LinearMap.trace k N₁ (f ^ m) = LinearMap.trace k N₂ (g ^ m) := by
  have hc : e.conj f = g := by
    ext x
    simp [LinearEquiv.conj_apply, hfg]
  rw [← hc, ← conj_pow_end, LinearMap.trace_conj']

/-! ## Shapiro and Frobenius -/

section Shap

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

open Classical in
theorem indH_apply (x : G) :
    ((indH σ hσ : coindV H.subtype σ) : G → k) x = if x ∈ H then 1 else 0 := rfl

variable [IsTopologicalGroup G] [Γ.Normal]

theorem mk_rho_inv (c : Γ) :
    Coinvariants.mk ((pushRep H σ).comp Γ.subtype) (pushRep H σ ((c : G)⁻¹) (indH σ hσ)) =
      Coinvariants.mk ((pushRep H σ).comp Γ.subtype) (indH σ hσ) :=
  Coinvariants.mk_self_apply ((pushRep H σ).comp Γ.subtype) c⁻¹ (indH σ hσ)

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

include hsurj ht in
/-- If `f : V → V'` is onto with kernel inside `t • V`, then `Λ' ⊗ V → V'` is bijective. -/
theorem bijective_liftBaseChange (f : V →ₗ[Λ] V') (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 → ∃ y, x = t • y) : Function.Bijective (f.liftBaseChange Λ') := by
  refine ⟨fun u v huv => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_one_tmul_of_surj hsurj u
    obtain ⟨x', rfl⟩ := exists_one_tmul_of_surj hsurj v
    rw [LinearMap.liftBaseChange_one_tmul, LinearMap.liftBaseChange_one_tmul, ← sub_eq_zero, ← map_sub] at huv
    obtain ⟨z, hz⟩ := hk _ huv
    rw [← sub_eq_zero, ← tmul_sub, hz, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one, ht, zero_tmul]
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨1 ⊗ₜ x, LinearMap.liftBaseChange_one_tmul _ _ _⟩

end BC

section RedA

end RedA

section RedZ1

end RedZ1

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtSum =====
section

/-!
# S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count

* `ptCount S f γ`: the number of `u ∈ S` with `f u` conjugate to `γ`;
* group counting: `card_conj_fiber`, `card_conj_fiber_zero`, `sum_card_conj_eq`, `card_coset_conj`,
  `sum_fixed_blk_card`;
* `pi_mem_geo_of_fix`: an element of `π₁` fixing a primitive `(q^N0 - 1)`-th root of unity (`|Gf| ∣ N0`) maps into
  `π(π₁^geo)`;
* `euler_eq_count`: `Σ_i (-1)^i Tr(ρPC γ⁻¹ ∘ frobPC^m | PC^i) = |Z(γ)| · #{u ∈ S | π(F_u) ~ γ}` (the `hcount`
  hypothesis of `lefschetz_pow_eq_count`), `S` the `F_{q^m}`-points of `U` and `F_u` normalized Frobenius elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation

section Count

variable {G : Type} [Group G]

theorem sum_fixed_blk_card [Finite G] (P : Subgroup G) (u0 γ X : G)
    (hu : u0 ∈ Subgroup.normalizer (P : Set G)) (hX : u0 * X ∈ P) :
    ∑ ω ∈ Finset.univ.filter (fun ω => blkShift P u0 γ hu ω = ω),
        Nat.card {b : G // blk P b = ω ∧ b⁻¹ * X * b = γ} = Nat.card {b : G // b⁻¹ * X * b = γ} := by
  refine (card_eq_sum_fiber (blk P) (fun b => b⁻¹ * X * b = γ) _ fun b hb => ?_).symm
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (blkShift_fixed_iff P u0 γ hu b).2 ?_⟩
  have e : u0 * b * γ * b⁻¹ = u0 * X := by
    rw [← hb]
    group
  rw [e]
  exact hX

end Count

section Main

end Main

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

instance isScalarTower_Fq_intF (E : IntermediateField (RatFunc Fq) L) : IsScalarTower Fq E L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance isScalarTower_poly_intF (E : IntermediateField (RatFunc Fq) L) : IsScalarTower Fq[X] E L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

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

variable {R A L : Type} [CommRing R] [CommRing A] [CommRing L] [Algebra A L] (φ : R →+* A) (M : Submonoid R)
  (hsurj : ∀ a : A, ∃ s ∈ M, ∃ x : R, φ s * a = φ x)

variable [IsDomain A]

include hsurj in
/-- **Clearing denominators** in an integral equation. -/
theorem exists_isIntegralElem_mul (hφ : Function.Injective φ) (h0 : (0 : R) ∉ M) (y : L) (hy : IsIntegral A y) :
    ∃ s ∈ M, ((algebraMap A L).comp φ).IsIntegralElem (algebraMap A L (φ s) * y) := by
  classical
  obtain ⟨p, hp, hpy⟩ := hy
  obtain ⟨s, hs, h⟩ := exists_common_den φ M hsurj (Finset.image p.coeff (Finset.range (p.natDegree + 1)))
  have hc : ∀ i, ∃ x : R, φ s * p.coeff i = φ x := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · exact h _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), mul_zero, map_zero]⟩
  have hl : C (φ s) * p ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨x, hx⟩ := hc i
    exact ⟨x, by rw [coeff_C_mul, hx]⟩
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 hl
  have hs0 : φ s ≠ 0 := fun e => h0 (hφ (e.trans (map_zero φ).symm) ▸ hs)
  have hlc : P.leadingCoeff = s := by
    apply hφ
    rw [← leadingCoeff_map_of_injective hφ, hP, leadingCoeff_mul, leadingCoeff_C, hp.leadingCoeff, mul_one]
  letI : Algebra R L := ((algebraMap A L).comp φ).toAlgebra
  have hP0 : aeval y P = 0 := by
    rw [aeval_def, show algebraMap R L = (algebraMap A L).comp φ from rfl, ← eval₂_map, hP, eval₂_mul, hpy,
      mul_zero]
  have := isIntegral_leadingCoeff_smul P y hP0
  rw [hlc, Algebra.smul_def] at this
  exact ⟨s, hs, this⟩

end Den

section Oinf

end Oinf

end RamanujanPetersson.EtPi1Geo

end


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

variable (F FK k : Type) [Field F] [Field FK] [Field k] [Algebra F FK] [Algebra k FK]

omit [Fact p.Prime] in
/-- `FK = F(k)` with `k` constants: `FK` is generated over `F` by constants. -/
theorem hgen_of (hk : ∀ c : k, IsConst p c) (hFK : ∀ y : FK, y ∈ adjoin F (Set.range (algebraMap k FK))) :
    ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x} := fun c =>
  adjoin.mono F _ _ (by rintro _ ⟨a, rfl⟩; exact (hk a).map (algebraMap k FK)) (hFK c)

theorem isAlgebraic_of (hk : ∀ c : k, IsConst p c)
    (hFK : ∀ y : FK, y ∈ adjoin F (Set.range (algebraMap k FK))) : Algebra.IsAlgebraic F FK := by
  have hS : ∀ x ∈ Set.range (algebraMap k FK), IsIntegral F x := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨n, hn, h⟩ := (hk a).map (algebraMap k FK)
    exact isIntegral_of_pow_eq_self p hn h
  haveI := isAlgebraic_adjoin hS
  refine ⟨fun y => ?_⟩
  exact (isAlgebraic_iff (x := (⟨y, hFK y⟩ : adjoin F (Set.range (algebraMap k FK))))).1
    (Algebra.IsAlgebraic.isAlgebraic _)

end InstF

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Ker =====
section

/-!
# S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`

* `chi_eq_zero_iff`: the ring map `chi t : R → Ω_t` of the geometric point at `t` has kernel `t`.
* `algebraMap_mem_chartPrime`: `a ∈ p1Pt s ⟹ a ∈ P_s` (`Inert.chartPrime`, the prime of the pro-chart).
* `algebraMap_notMem_chartPrime_inf`: at `s = ∞`, a polynomial with `P(0) ≠ 0` is not in `P_∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.InGal Polynomial

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Rho

variable {R : Type} [CommRing R] (t : Spec (CommRingCat.of R))

theorem chi_eq_zero_iff (a : R) : (chi t).hom a = 0 ↔ a ∈ t.asIdeal := by
  have hp : t.asIdeal.IsPrime := PrimeSpectrum.isPrime t
  have e : rho t = CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of R) t).inv := by
    apply Spec.map_injective
    rw [rho, Spec.map_preimage, Spec.map_comp, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  have key : (chi t).hom a = algebraMap _ (Om t) ((Scheme.Spec.residueFieldIso (CommRingCat.of R) t).inv.hom
      (algebraMap R t.asIdeal.ResidueField a)) := by
    have k1 := congrArg (fun f => CommRingCat.Hom.hom f a) (chi_eq t)
    rw [e] at k1
    exact k1
  exact (Iff.of_eq (congrArg (· = 0) key)).trans (((map_eq_zero_iff _ (RingHom.injective _)).trans
    (map_eq_zero_iff _ (RingHom.injective _))).trans Ideal.algebraMap_residueField_eq_zero)

end Rho

section Chart

end Chart

end RamanujanPetersson.EtPi1Geo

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

theorem higman_mul {ρ : Representation Λ C Y} {E : Y →ₗ[Λ] Y} (hE : IsHigman ρ E) :
    ∑ h : C, ρ h * (E * ρ h⁻¹) = 1 := hE

theorem higman_inv {ρ : Representation Λ C Y} {E : Y →ₗ[Λ] Y} (hE : IsHigman ρ E) :
    ∑ h : C, ρ h⁻¹ * (E * ρ h) = 1 := by
  rw [← higman_mul hE]
  exact Fintype.sum_equiv (Equiv.inv C) _ _ (fun h => by simp)

theorem trace_eq_card_tauC (hC : ∀ a b : C, a * b = b * a) {ρ : Representation Λ C Y} {E : Y →ₗ[Λ] Y}
    (hE : IsHigman ρ E) (g : C) :
    LinearMap.trace Λ Y (ρ g) = (Fintype.card C : Λ) * tauC g⁻¹ (eRep ρ E) := by
  unfold tauC
  rw [eRep_coeff, inv_inv]
  have h2 : ∀ h : C, LinearMap.trace Λ Y (ρ g * (ρ h * (E * ρ h⁻¹))) =
      LinearMap.trace Λ Y (E * ρ g) := by
    intro h
    have e1 : ρ g * (ρ h * (E * ρ h⁻¹)) = (ρ g * ρ h * E) * ρ h⁻¹ := by simp only [mul_assoc]
    rw [e1, LinearMap.trace_mul_comm Λ (ρ g * ρ h * E) (ρ h⁻¹), ← mul_assoc, ← mul_assoc,
      ← map_mul ρ, ← map_mul ρ, hC h⁻¹ g, inv_mul_cancel_right, LinearMap.trace_mul_comm Λ (ρ g) E]
  calc LinearMap.trace Λ Y (ρ g) = LinearMap.trace Λ Y (∑ h : C, ρ g * (ρ h * (E * ρ h⁻¹))) := by
        rw [← Finset.mul_sum, higman_mul hE, mul_one]
    _ = ∑ h : C, LinearMap.trace Λ Y (E * ρ g) := by rw [map_sum]; exact Fintype.sum_congr _ _ h2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Alg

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

theorem tauC_eq_tauC_map {l a N : ℕ} (hl : l.Prime) (hC : ∀ a b : C, a * b = b * a)
    (hΛ : ((l ^ N : ℕ) : Λ) = 0) (φ : C →* C) {b : C} (hb : b ^ (l ^ a) = 1)
    (hφ : ∀ x : C, ∃ j : ℕ, φ x = x * b ^ j) {e : MonoidAlgebra (Module.End Λ Y) C}
    (he : IsIdempotentElem e) (c : C) : tauC c e = tauC c (mapDomainRingHom (Module.End Λ Y) φ e) := by
  obtain ⟨w, hw⟩ := exists_sub_mapDomain φ hφ e
  obtain ⟨u, hu⟩ := exists_unit_conj_of_idem (he.map (mapDomainRingHom (Module.End Λ Y) φ)) he
    (isNilpotent_z (C := C) (Y := Y) hl hΛ hb)
    (fun r => (single_commute hC b r).sub_left (Commute.one_left r)) hw
  have h : mapDomainRingHom (Module.End Λ Y) φ e = (u : MonoidAlgebra (Module.End Λ Y) C) * e *
      ((u⁻¹ : (MonoidAlgebra (Module.End Λ Y) C)ˣ) : MonoidAlgebra (Module.End Λ Y) C) := by
    rw [hu, mul_assoc, Units.mul_inv, mul_one]
  rw [h, tauC_conj hC c u e]

end Alg

section Res

end Res

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtOrth_GosAvg =====
section

/-!
# S4-EtOrth, part 13a (COUNT, generic): invariants versus coinvariants, `dim H²_c`

For a finite group `G` with `|G|` invertible in the field `k`: the average **`avgM`**, **`invCoinvEquiv`**
`V^G ≃ₗ V_G`; if `π(Γ) = Gf`, **`coinvKer_eq_of_geo`** and **`finrank_h2c_of_geo`**: `dim H²_c(τ ∘ π, Γ) = dim M^{Gf}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open CurveCoh

section Avg

variable {k : Type} [Field k] {G : Type} [Group G] [Fintype G] [Invertible (Fintype.card G : k)]
  {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- `V^G ≃ V_G` when `|G|` is invertible. -/
def invCoinvEquiv : invariants ρ ≃ₗ[k] Coinvariants ρ :=
  LinearEquiv.ofBijective ((Coinvariants.mk ρ).comp (invariants ρ).subtype) ⟨by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Coinvariants.mk_eq_zero] at hv
    rw [Submodule.mem_bot]
    apply Subtype.ext
    rw [← avgM_inv ρ v v.2, avgM_ker ρ _ hv]
    rfl, fun c => by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ c
    refine ⟨⟨avgM ρ v, avgM_mem ρ v⟩, ?_⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Coinvariants.mk_eq_iff]
    have := Submodule.neg_mem _ (sub_avgM_mem ρ v)
    rwa [neg_sub] at this⟩

end Avg

section H2

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] {Gf : Type} [Group Gf]
  {M : Type} [AddCommGroup M] [Module k M] (τ : Representation k Gf M) (π : G →* Gf) (Γ : Subgroup G)

/-- `dim H²_c(τ ∘ π, Γ) = dim M^{Gf}` when `π(Γ) = Gf` and `|Gf|` is invertible. -/
theorem finrank_h2c_of_geo [Fintype Gf] [Invertible (Fintype.card Gf : k)] (h : Γ.map π = ⊤) :
    Module.finrank k (H2c (τ.comp π) Γ) = Module.finrank k (invariants τ) := by
  rw [← (invCoinvEquiv τ).finrank_eq.symm]
  exact (Submodule.quotEquivOfEq _ _ (coinvKer_eq_of_geo τ π Γ h)).finrank_eq

end H2

end RamanujanPetersson.EtOrth

end

end


