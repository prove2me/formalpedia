-- Prove2me | Definitions.hex_0f.hex_cb.Def_RPLib_FX_Lisse2D_031
-- name    : RPLib_FX_Lisse2D_031
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:06:06.339589+00:00
-- url     : https://prove2.me/theorems/0fcb3ca5-29d6-5c61-93e4-26cdbd2178bb
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 031
-- statement:
--   File 031 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
--   * `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
--   * `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
--   * `S4.Def_RP_JacDivisors_D`: S4-JacDivisors D (O3a and O4: Serre's hard direction)
--   * `S4.Def_RP_IntersectB_Pen3`: S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function
--   * `S4.Def_RP_IntersectB_Fam1`: S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)
--   * `S4.Def_RP_IsogDegA_Mult`: S4-IsogDegA, file Mult: the degree is multiplicative (O4)
--   * `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_DerT`: S4-IsogDegB, tangent vectors over a `k`-tower (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_DomB`: S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)
--   * `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
--   * `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
--   * `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
--   * `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
--   * `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
--   * `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
--   * `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
--   * `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
--   * `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
--   * `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
--   * `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_Cone_E4SRes`: S4-PD E4S, part 2: the residue map on the top term of the cone
--   * `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
--   * `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
--   * `S4.Def_RP_Swan_LocQc`: S4-Swan (K2), part 10: the quotient ramification function and Herbrand for local data
--   * `S4.Def_RP_TameInertia_Stab`: Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)
--   * `S4.Def_RP_Swan_GlobT`: S4-Swan (K2), part 11: towers of local data (independence of the level)
--   * `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
--   * `S4.Def_RP_EtCompact_RelWb`: S4-EtCompact, O9c assembly A6b (RelWb): the boundary lifts of `bdδ (mk₀ q)`
--   * `S4.Def_RP_CupDuality_Cover`: Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places
--   * `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
--   * `S4.Def_RP_Lefschetz_PtCount`: S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover
--   * `S4.Def_RP_Lefschetz_PtFix`: S4-Lefschetz, L5c1: generic point-count bookkeeping
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--   * `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--   * `S4.Def_RP_Lefschetz_ConeComp`: S4-Lefschetz, L3a: composition law for the cone Frobenius
--   * `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
--   * `S4.Def_RP_Lefschetz_H1Les`: S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free
--   * `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
--   * `S4.Def_RP_GOS_B_Seq`: S4-GOS-B, part Seq: the twisted Frobenius trace sequence of the perfect complex
--   * `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
--   * `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
--   * `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
--   * `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_GOS_B_Lift`: S4-GOS-B, part Lift: an `l`-independent integer lift of the character of the perfect complex
--   * `S4.Def_RP_GOS_C_BETA`: S4-GOS-C, part BETA: the Brauer trace function `β`
--   * `S4.Def_RP_GOS_C_HSR2`: S4-GOS-C, part HSR2: coinvariants of a lift
--   * `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
import Definitions.hex_7a.hex_66.Def_RPLib_FX_Lisse2D_028
import Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 031

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
* `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
* `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
* `S4.Def_RP_JacDivisors_D`: S4-JacDivisors D (O3a and O4: Serre's hard direction)
* `S4.Def_RP_IntersectB_Pen3`: S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function
* `S4.Def_RP_IntersectB_Fam1`: S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)
* `S4.Def_RP_IsogDegA_Mult`: S4-IsogDegA, file Mult: the degree is multiplicative (O4)
* `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_DerT`: S4-IsogDegB, tangent vectors over a `k`-tower (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_DomB`: S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)
* `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
* `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
* `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
* `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
* `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
* `S4.Def_RP_PerfectCx_CxIso`: S4-PD (5), E3: `P ⊗_{Λ[Gf]} M ≅ K(M)`
* `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
* `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
* `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
* `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
* `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_Cone_E4SRes`: S4-PD E4S, part 2: the residue map on the top term of the cone
* `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
* `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
* `S4.Def_RP_Swan_LocQc`: S4-Swan (K2), part 10: the quotient ramification function and Herbrand for local data
* `S4.Def_RP_TameInertia_Stab`: Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)
* `S4.Def_RP_Swan_GlobT`: S4-Swan (K2), part 11: towers of local data (independence of the level)
* `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
* `S4.Def_RP_EtCompact_RelWb`: S4-EtCompact, O9c assembly A6b (RelWb): the boundary lifts of `bdδ (mk₀ q)`
* `S4.Def_RP_CupDuality_Cover`: Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places
* `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
* `S4.Def_RP_Lefschetz_PtCount`: S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover
* `S4.Def_RP_Lefschetz_PtFix`: S4-Lefschetz, L5c1: generic point-count bookkeeping
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
* `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
* `S4.Def_RP_Lefschetz_ConeComp`: S4-Lefschetz, L3a: composition law for the cone Frobenius
* `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
* `S4.Def_RP_Lefschetz_H1Les`: S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free
* `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
* `S4.Def_RP_GOS_B_Seq`: S4-GOS-B, part Seq: the twisted Frobenius trace sequence of the perfect complex
* `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
* `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
* `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
* `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_GOS_B_Lift`: S4-GOS-B, part Lift: an `l`-independent integer lift of the character of the perfect complex
* `S4.Def_RP_GOS_C_BETA`: S4-GOS-C, part BETA: the Brauer trace function `β`
* `S4.Def_RP_GOS_C_HSR2`: S4-GOS-C, part HSR2: coinvariants of a lift
* `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
-/

set_option autoImplicit false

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

/-- If `H¹_par = 0` then `H¹_c ≅ (⊕_s M^{I_s}) / H⁰`. -/
noncomputable def bdryQuotEquivH1c (hpar : H1par ρ Γ I = ⊥) :
    (bdryInv ρ Γ I ⧸ LinearMap.range (h0ToBdry ρ Γ I)) ≃ₗ[k] H1c ρ Γ I :=
  LinearEquiv.ofBijective (bdryQuotToH1c ρ Γ I)
    ⟨bdryQuotToH1c_injective ρ Γ I, by
      intro x
      obtain ⟨b, rfl⟩ := bdryToH1c_surjective ρ Γ I hpar x
      exact ⟨Submodule.Quotient.mk b, rfl⟩⟩

/-! ## Constant coefficients -/

section Constant

/-- Constant coefficients: `H⁰ = M`. -/
noncomputable def h0ConstEquiv (htriv : ∀ g : Γ, ρ g = 1) : H0 ρ Γ ≃ₗ[k] M :=
  (LinearEquiv.ofEq _ _ (H0_eq_top_of_trivial ρ Γ htriv)).trans (LinearEquiv.ofTop ⊤ rfl)

variable (s0 : S)

/-- Constant coefficients: `M^{S ∖ {s₀}} ≅ (⊕_s M) / M`. -/
noncomputable def constQuotEquiv (htriv : ∀ g : Γ, ρ g = 1) :
    (bdryInv ρ Γ I ⧸ LinearMap.range (h0ToBdry ρ Γ I)) ≃ₗ[k] ({s // s ≠ s0} → M) :=
  (Submodule.quotEquivOfEq _ _ (ker_bdryDiff ρ Γ I s0 htriv).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (bdryDiff_surjective ρ Γ I s0 htriv))

end Constant

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S3.RR_B =====
section

/-!
# Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem

Abstract setting of part A (`RamanujanPetersson.RR.Data` with `Data.Axioms`).  Following
Stichtenoth ch. 1.4-1.5 (with `Fq`-dimensions and `Fq`-degrees; `ℓ 0 = [k : Fq]` for the full
constant field `k`, so the classical statements are the case `ℓ 0 = 1`):

* `ell_eq_zero_of_degD_neg`, `defect_le` (Riemann's bound), `gamma = max_D (deg D - ℓ D)`;
* `rI_adeles`: `[A : A(D) + F] = q ^ iota D` with `iota D = ℓ D - deg D + γ`; `genus = iota 0`;
* Weil differentials `Omega D` (linear forms on the adeles vanishing on `A(D) + F`), the `F`-action
  `wsmul`, `finrank_Omega : dim Ω(D) = iota D`, one-dimensionality over `F`
  (`exists_eq_wsmul`, `exists_weilDiff_ne_zero`), the divisor of a differential (`exists_divisor`);
* `riemannRoch`: `ℓ D - ℓ (W - D) = deg D + ℓ 0 - g` for a canonical divisor `W`, and the
  corollaries `ell_canonical`, `degD_canonical`, `ell_eq_of_large_degD`, `ell_le_degD_add`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

section General

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! ### Definitions -/

/-- The maximal defect `γ = sup_D (deg D - ℓ D)` (finite under the axioms, `defect_le`). -/
noncomputable def gamma : ℤ := sSup (Set.range fun D : ι →₀ ℤ => d.degD D - d.ell D)

/-- The index exponent `iota D = ℓ D - deg D + γ`, so that `[A : A(D) + F] = q ^ iota D`. -/
noncomputable def iota (D : ι →₀ ℤ) : ℕ := ((d.ell D : ℤ) - d.degD D + d.gamma).toNat

/-! ### Weil differentials -/

end General

/-! ### Results under the axioms -/

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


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

theorem xF_inv_eq : (xF Fq F)⁻¹ = algebraMap (Places.Rinf Fq F) F
    (algebraMap (Places.Oinf Fq) (Places.Rinf Fq F) (Places.piInf Fq)) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Places.Oinf Fq) (RatFunc Fq) F]
  show _ = algebraMap (RatFunc Fq) F (1 / RatFunc.X)
  rw [xF, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) F, RatFunc.algebraMap_X, one_div,
    map_inv₀]

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.RR_D =====
section

/-!
# Riemann-Roch, part D: the pole-divisor family and constant field extensions

For the separating element `x` with pole divisor `B`, `L(n B) = Rfin ∩ x ^ n Rinf`
(`mem_LF_poleB`). For a constant field extension `F' / L` of `F / Fq` (given in coordinates by an
`Fq`-basis `c` of `L`: the images of `c` form an `F`-basis of `F'`, both rings of integers are spanned
coordinatewise, and `x` is kept), `ℓ'(n B') = ℓ(n B)` for every `n`; hence `ℓ'(0) = ℓ(0)`,
`deg B' = deg B`, the genus is invariant (`IsConstExt.genusF_eq`) and a full constant field stays full.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

section PoleFamily

end PoleFamily

section ConstantFieldExtension

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (L : Type*) [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable (F' : Type*) [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

/-- `F' / L` is the constant field extension `L F` of `F / Fq`, in coordinates: for an `Fq`-basis
`c` of `L`, the elements `c j` form an `F`-basis of `F'`, an element `Σ f_j c_j` lies in the ring
of integers over `L[x]` (resp. over the valuation ring at `x = ∞`) iff every coordinate `f_j` lies in
the corresponding ring of `F`, and the separating element `x` of `F'` is that of `F`
(`Rfin L F' = L ⊗ Rfin Fq F`, `Rinf L F' = L ⊗ Rinf Fq F`). -/
structure IsConstExt {ι : Type*} [Fintype ι] (c : Module.Basis ι Fq L) : Prop where
  linearIndependent : LinearIndependent F fun j => algebraMap L F' (c j)
  span : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j))
  xF_eq : algebraMap F F' (xF Fq F) = xF L F'
  fin : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap (Places.Rfin L F') F').range ↔
    ∀ j, f j ∈ (algebraMap (Places.Rfin Fq F) F).range
  inf : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap (Places.Rinf L F') F').range ↔
    ∀ j, f j ∈ (algebraMap (Places.Rinf Fq F) F).range

end ConstantFieldExtension

end RamanujanPetersson.RR


end

-- ===== S3.SB_Transport =====
section

/-!
# Transport of places along automorphisms of a function field (obligation O1)

`σ : F ≃ₐ[RatFunc Fq] F` restricts to ring automorphisms of `Rfin` and `Rinf`, hence permutes the
places (`placeMap σ`), preserving degrees and valuations: `v_{σ P} (σ f) = v_P f`. These are the
hypotheses `hτ`, `hπ` of `twisted_stepanov` (SB_Core) for `τ = σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `σ` restricted to the infinite integral closure `Rinf`. -/
noncomputable def infEquiv (σ : F ≃ₐ[RatFunc Fq] F) : Places.Rinf Fq F ≃+* Places.Rinf Fq F :=
  ((σ.restrictScalars (Places.Oinf Fq)).mapIntegralClosure :
    integralClosure (Places.Oinf Fq) F ≃ₐ[Places.Oinf Fq] integralClosure (Places.Oinf Fq) F).toRingEquiv

end FF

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

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (Fq F) in
/-- The image of `1/x` in `Rinf F`. -/
noncomputable abbrev piInfR : Places.Rinf Fq F :=
  algebraMap (Places.Oinf Fq) (Places.Rinf Fq F) (Places.piInf Fq)

end FF

end RamanujanPetersson.ZetaSB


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

instance : IsGalois (GalE0 Fq F) (GalE Fq F n) :=
  IsGalois.of_separable_splitting_field (frobPoly_separable Fq n (GalE0 Fq F))

instance : Algebra.IsSeparable (RatFunc Fq) (GalE Fq F n) :=
  Algebra.IsSeparable.trans (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n)

instance : IsGalois (RatFunc Fq) (GalE Fq F n) := by
  refine isGalois_iff.mpr ⟨inferInstance, ?_⟩
  have h1 : minpoly (RatFunc Fq) (primPB Fq F).gen ≠ 0 :=
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have h2 : frobPoly Fq n ≠ 0 := by
    have := frobPoly_separable Fq n (RatFunc Fq)
    rw [Algebra.algebraMap_self, Polynomial.map_id] at this
    exact this.ne_zero
  have := Polynomial.IsSplittingField.mul (K := GalE0 Fq F) (L := GalE Fq F n) _ _ h1 h2
  exact Normal.of_isSplittingField (minpoly (RatFunc Fq) (primPB Fq F).gen * frobPoly Fq n)

end Closure

end RamanujanPetersson.ZetaSB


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

theorem algebraMap_tensorToA' (t : L ⊗[Fq] A) :
    algebraMap A' F' (tensorToA' hA' hc t) = tensorMap Fq L F F' A t := by
  have h1 := AlgEquiv.ofInjective_apply (IsScalarTower.toAlgHom L A' F') hA' (tensorToA' hA' hc t)
  have h2 : (AlgEquiv.ofInjective (IsScalarTower.toAlgHom L A' F') hA') (tensorToA' hA' hc t) =
      ⟨tensorMap Fq L F F' A t, tensorMap_mem hc t⟩ :=
    AlgEquiv.apply_symm_apply _ _
  rw [h2] at h1
  exact h1.symm

end TensorIso

section Instances

end Instances

end RamanujanPetersson.PicDescent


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

variable {A K}

/-- Elements of a constant level are fixed by `π₁^geo`. -/
theorem fixed_of_mem_constLevel {e k : ℕ} (he : 0 < e) (hk : 0 < k) {x : maxUnram A K}
    (hx : (x : AlgebraicClosure K) ∈ constLevel K p k) : ∀ σ ∈ pi1geo A K (p ^ e), σ x = x := by
  intro σ hσ
  let C : IntermediateField K (maxUnram A K) :=
    IntermediateField.adjoin K {y : maxUnram A K | y ^ p ^ k = y}
  have hσC : σ ∈ C.fixingSubgroup := by
    refine mem_fixingSubgroup_adjoin' ?_
    intro y hy
    refine (mem_pi1geo A K _ σ).1 hσ y ⟨k, hk, ?_⟩
    have hy' : y ^ p ^ k = y := hy
    rw [← pow_mul, mul_comm e k]
    exact pow_pow_mul_eq hy' e
  have hxC : x ∈ C := by
    have hle : constLevel K p k ≤ C.map (maxUnram A K).val := by
      rw [IntermediateField.adjoin_map]
      refine IntermediateField.adjoin_le_iff.2 fun r hr => ?_
      have hr' : r ^ p ^ k = r := by
        rw [mem_rootSet] at hr
        simpa [sub_eq_zero] using hr.2
      refine IntermediateField.subset_adjoin K _ ⟨⟨r, mem_maxUnram_of_pow A hk hr'⟩, ?_, rfl⟩
      exact Subtype.ext hr'
    obtain ⟨y, hy, hyx⟩ := hle hx
    rwa [show y = x from Subtype.ext hyx] at hy
  exact (IntermediateField.mem_fixingSubgroup_iff ..).1 hσC x hxC

end Fix

end

end Kummer
end RamanujanPetersson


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

end Alg

section Mat

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Trace of geometric Frobenius (R4).** Let `χ_M = P0` with `P0 ∈ ℤ[X]` monic, `P0 = Π (X - c_i)` over `ℂ`,
`0 ∉ c`, `{q / c_i} = {c_i}`, and `G M = q` with `q` a unit. Then `d = #c` and `tr(M^(k+1))`, `tr(G^(k+1))`,
`Σ c_i^(k+1)` are the images of one integer `s k`. -/
theorem exists_trace_pow_frob [Nontrivial R] (M G : Matrix n n R) (q0 : ℕ) (hGM : G * M = (q0 : R) • 1)
    (hq : IsUnit (q0 : R)) (P0 : ℤ[X]) (hP0 : P0.Monic) (c : Multiset ℂ)
    (hc : P0.map (Int.castRingHom ℂ) = (c.map fun r => X - Polynomial.C r).prod)
    (hM : M.charpoly = P0.map (Int.castRingHom R)) (h0 : (0 : ℂ) ∉ c)
    (hfe : c.map (fun x => (q0 : ℂ) / x) = c) :
    Fintype.card n = Multiset.card c ∧ ∃ s : ℕ → ℤ, ∀ k : ℕ, trace (M ^ (k + 1)) = (s k : R) ∧
      trace (G ^ (k + 1)) = (s k : R) ∧ (c.map (· ^ (k + 1))).sum = (s k : ℂ) := by
  classical
  have hdeg : P0.natDegree = Multiset.card c := by
    have := congrArg Polynomial.natDegree hc
    rwa [hP0.natDegree_map, natDegree_multiset_prod_X_sub_C_eq_card] at this
  have hn : Fintype.card n = Multiset.card c := by
    rw [← charpoly_natDegree_eq_dim M, hM, hP0.natDegree_map, hdeg]
  have hL0 : (P0.reflect (Multiset.card c)).coeff 0 = 1 := by
    rw [coeff_reflect, revAt_zero, ← hdeg]
    exact hP0
  have hLM : M.charpolyRev = (P0.reflect (Multiset.card c)).map (Int.castRingHom R) := by
    rw [← reverse_charpoly, hM, Polynomial.reverse, hP0.natDegree_map, hdeg, reflect_map]
  have hLc : (P0.reflect (Multiset.card c)).map (Int.castRingHom ℂ) =
      (c.map fun r => 1 - Polynomial.C r * X).prod := by
    rw [← reflect_map, hc, reflect_prod_X_sub_C]
  have hdetM : IsUnit M.det := by
    have h := congrArg Matrix.det hGM
    rw [det_mul, det_smul, det_one, mul_one] at h
    exact isUnit_of_mul_isUnit_right (h ▸ hq.pow _)
  have hdet : M.det = (-1) ^ Fintype.card n * ((P0.coeff 0 : ℤ) : R) := by
    rw [det_eq_sign_charpoly_coeff, hM, coeff_map, eq_intCast]
  have hFEint : P0.comp (Polynomial.C (q0 : ℤ) * X) =
      Polynomial.C (P0.coeff 0) * P0.reflect (Multiset.card c) := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) (RingHom.injective_int _)
    have h1 : ((P0.coeff 0 : ℤ) : ℂ) = ((c.map fun r => X - Polynomial.C r).prod).coeff 0 := by
      rw [← hc, coeff_map, eq_intCast]
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, hLc, hc]
    simp only [eq_intCast, Int.cast_natCast]
    rw [h1]
    exact fe_comp c (q0 : ℂ) h0 hfe
  have hcomp : M.charpoly.comp (Polynomial.C (q0 : R) * X) =
      Polynomial.C ((P0.coeff 0 : ℤ) : R) * (P0.reflect (Multiset.card c)).map (Int.castRingHom R) := by
    have h := congrArg (Polynomial.map (Int.castRingHom R)) hFEint
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X] at h
    simp only [eq_intCast, Int.cast_natCast] at h
    rw [hM, h]
  have hLG : G.charpolyRev = (P0.reflect (Multiset.card c)).map (Int.castRingHom R) := by
    apply (Polynomial.isUnit_C.mpr hdetM).mul_left_cancel
    rw [det_mul_charpolyRev_of_mul_eq M G _ hGM, hcomp, hdet, Polynomial.C_mul, Polynomial.C_pow,
      Polynomial.C_neg, Polynomial.C_1]
    ring
  obtain ⟨s, hs⟩ := exists_trace_pow_eq_sum_pow M _ c hL0 hLM hLc
  obtain ⟨s', hs'⟩ := exists_trace_pow_eq_sum_pow G _ c hL0 hLG hLc
  have hss : s = s' := funext fun k => by
    have := (hs k).2.symm.trans (hs' k).2
    exact_mod_cast this
  subst hss
  exact ⟨hn, s, fun k => ⟨(hs k).1, (hs' k).1, (hs k).2⟩⟩

end Mat

section Concrete

open Places RR ZetaSB

end Concrete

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

theorem trace_frobH0_triv (ψ : G) (m : ℕ) :
    LinearMap.trace k (H0 (Representation.trivial k G k) Γ) (frobH0 (Representation.trivial k G k) Γ ψ ^ m) = 1 := by
  rw [frobH0_triv, one_pow]
  exact trace_one_of_equiv (h0ConstEquiv (Representation.trivial k G k) Γ (fun _ => rfl))

end Pair

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_BdryInf =====
section

/-!
# S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`

For the chart `Rinf` at infinity of a function field `F/𝔽_q`, with `𝔽_{q^m} ⊆ K_U` for all `m` (`hζc`):
* `good_inf`: residue rings of boundary primes are finite of `q`-power order.
* `card_fix_inf`: `#{s | τ^m s = s} = #Hom_{𝔽_q}(Rinf, 𝔽_{q^m})` for the true boundary permutation `τ` of `φ⁻¹`.
* `numPoints_eq_add_fix`: `N_m = #U(𝔽_{q^m}) + #{s | τ^m s = s}`, `#U(L) := #Hom_{𝔽_q}(Rfin, L)`, `[L : 𝔽_q] = m`.
* `lefschetz_count`: `Tr(F^m | H²_c) - Tr(F^m | H¹_c) = #U(𝔽_{q^m})` in `ℤ/l^n` (Core B as a hypothesis).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section BdryInf

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

omit [Fintype Fq] [FunctionField Fq F] [Algebra.IsSeparable (RatFunc Fq) F] in
theorem algebraMap_Fq_maxUnram (a : Fq) : algebraMap Fq (maxUnram (Rfin Fq F) F) a =
    algebraMap (Rinf Fq F) (maxUnram (Rfin Fq F) F) (algebraMap Fq (Rinf Fq F) a) := by
  rw [IsScalarTower.algebraMap_apply (Rinf Fq F) F (maxUnram (Rfin Fq F) F),
    IsScalarTower.algebraMap_apply Fq F (maxUnram (Rfin Fq F) F),
    ← IsScalarTower.algebraMap_apply Fq (Rinf Fq F) F]

end BdryInf

end

end RamanujanPetersson.CP4a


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

/-- O4 (Serre, hard direction), by induction on the number of generators of `m`. -/
theorem isRegularLocalRing_of_hasPDLT_aux : ∀ (d : ℕ) (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R], (maximalIdeal R).spanFinrank ≤ d → ∀ n : ℕ,
      HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ maximalIdeal R)) n → IsRegularLocalRing R := by
  intro d
  induction d with
  | zero =>
    intro R _ _ _ hd n hn
    exact isRegularLocalRing_of_maximalIdeal_eq_bot ((Submodule.spanFinrank_eq_zero_iff_eq_bot
      (maximalIdeal R).fg_of_isNoetherianRing).mp (by omega))
  | succ d ih =>
    intro R _ _ _ hd n hn
    by_cases hb : maximalIdeal R = ⊥
    · exact isRegularLocalRing_of_maximalIdeal_eq_bot hb
    by_cases hdis : Disjoint (maximalIdeal R : Set R) (nonZeroDivisors R)
    · exfalso
      obtain ⟨s, hs, hs0⟩ :=
        SetLike.exists_of_lt (Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors hdis)
      refine hb (maximalIdeal_eq_bot_of_depth_zero (s := s)
        (fun h0 => hs0 ((Submodule.mem_bot R).mpr h0)) (fun y hy => ?_) n hn)
      exact congrArg Subtype.val ((Module.mem_annihilator.mp hs) ⟨y, hy⟩)
    have hm2 : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := fun hle => hb
      (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
        (maximalIdeal R).fg_of_isNoetherianRing (by rwa [pow_two] at hle)
        (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]))
    obtain ⟨x, hx, hx2, hxnz⟩ := exists_nonZeroDivisor_not_mem_sq hm2 hdis
    have : IsLocalRing (R ⧸ span {x}) := isLocalRing_quotient_span hx
    have hxR : IsSMulRegular R x := isSMulRegular_of_mem_nonZeroDivisors hxnz
    have hSm : (ShortComplex.moduleCatMk (maximalIdeal R).subtype (maximalIdeal R).mkQ
        (LinearMap.exact_subtype_mkQ _).linearMap_comp_eq_zero).ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ _)
        (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
    have hP : Projective (ModuleCat.of R R) :=
      ModuleCat.projective_of_free (Module.Basis.singleton Unit R)
    have hn2 : HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ maximalIdeal R)) (n + 2) :=
      hasProjectiveDimensionLT_of_ge _ n (n + 2) (by omega)
    have hmn := (hSm.hasProjectiveDimensionLT_X₃_iff n hP).mp hn2
    have hq := hasPDLT_quotSMulTop hxR n (ModuleCat.of R (maximalIdeal R)) inferInstance
      (isSMulRegular_submodule hxR _) hmn
    have hk := hasPDLT_residue_of_quotSMulTop hx hx2 (n + 1) hq
    have hS1 := spanFinrank_maximalIdeal_quotient_add_one_le hx hx2
    have := ih (R ⧸ span {x}) (by omega) (n + 1) hk
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have h1 := spanFinrank_maximalIdeal_le_quotient_add_one (R := R) hx
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hxnz hx,
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ span {x})]
    exact_mod_cast h1

end RamanujanPetersson.JacDivisors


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

/-- The prime ideal sheaves of finitely many codimension-one points are principal on one affine
chart around `x`. -/
lemma exists_chart_gens (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (s : Finset X) (hs : ∀ z ∈ s, coheight z = 1) (x : X) :
    ∃ W : X.affineOpens, x ∈ (W : X.Opens) ∧ ∃ a : X → Γ(X, W),
      ∀ z ∈ s, (primeI z).ideal W = Ideal.span {a z} := by
  classical
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨y, rfl⟩ := exists_fromSpec_eq hV hxV
  obtain ⟨m, hm, hym⟩ := Ideal.exists_le_maximal y.asIdeal y.isPrime.ne_top
  have key : ∀ z : X, ∃ v t : Γ(X, V), t ∉ m ∧ (z ∈ s → v ∈ (primeI z).ideal ⟨V, hV⟩ ∧
      ∀ w ∈ (primeI z).ideal ⟨V, hV⟩, t * w ∈ Ideal.span {v}) := by
    intro z
    by_cases hz : z ∈ s
    · obtain ⟨v, hv, t, ht, h⟩ := isLocPrin_primeI hufd (hs z hz) ⟨V, hV⟩ m hm
      exact ⟨v, t, ht, fun _ => ⟨hv, h⟩⟩
    · exact ⟨1, 1, fun h => hm.ne_top ((Ideal.eq_top_iff_one m).mpr h), fun h => absurd h hz⟩
  choose v t ht hv using key
  have : m.IsPrime := hm.isPrime
  have hT : (∏ z ∈ s, t z) ∉ m := by
    intro h
    obtain ⟨z, -, hz⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact ht z hz
  obtain ⟨W, hW⟩ : ∃ W : X.affineOpens,
      W = X.affineBasicOpen (U := ⟨V, hV⟩) (∏ z ∈ s, t z) := ⟨_, rfl⟩
  have hWV : (W : X.Opens) ≤ V := by rw [hW]; exact X.basicOpen_le _
  have h1 : IsUnit ((X.presheaf.map (homOfLE hWV).op).hom (∏ z ∈ s, t z)) := by
    subst hW; exact X.toRingedSpace.isUnit_res_basicOpen _
  refine ⟨W, ?_, fun z => (X.presheaf.map (homOfLE hWV).op).hom (v z), fun z hz => ?_⟩
  · rw [hW]; exact (fromSpec_mem_basicOpen_iff hV _ y).mpr fun h => hT (hym h)
  · set ρ := (X.presheaf.map (homOfLE hWV).op).hom with hρ
    have hu : IsUnit (ρ (t z)) := by
      have h2 := map_mul ρ (t z) (∏ w ∈ s.erase z, t w)
      rw [Finset.mul_prod_erase s t hz] at h2
      rw [h2] at h1
      exact isUnit_of_mul_isUnit_left h1
    rw [← (primeI z).map_ideal (U := W) (V := ⟨V, hV⟩) hWV]
    apply le_antisymm
    · refine Ideal.map_le_of_le_comap fun w hw => ?_
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((hv z hz).2 w hw)
      refine Ideal.mem_span_singleton'.mpr ⟨↑hu.unit⁻¹ * ρ c, ?_⟩
      have e : ρ c * ρ (v z) = ρ (t z) * ρ w := by rw [← map_mul, ← map_mul, hc]
      rw [mul_assoc, e, ← mul_assoc, hu.val_inv_mul, one_mul]
      exact rfl
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ (hv z hz).1))

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Fam1 =====
section

/-!
# S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)

* `flat_atPrime_of_flat_away`: if `M_b` is flat over `B` then so is `M_𝔮` for every prime `𝔮 ∌ b`.
* `flat_away_of_projective`: `M_b` is flat over `B` when `(M_b)` is projective over `B_b`.
* `flat_semilocal`: for `M` finite over `B` with `M_𝔮` flat over `B` for all `𝔮` over `𝔭`, the
  semilocal ring `M_𝔭` is flat over `B`.
* `exists_flat_basicOpen`: (ring form of the open flat locus) there is `b ∉ 𝔭` such that `M_𝔮` is
  flat over `B` for every prime `𝔮` of `M` not containing `b`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace RamanujanPetersson.IntersectB

section Ring

end Ring

section Scheme

/-- (B') A proper morphism to a locally Noetherian scheme with a finite fibre at `t` whose stalk
maps over `t` are flat is finite over an open neighbourhood `V` of `t`, with flat stalk maps at
every point over `V`. -/
theorem exists_flat_nbhd {Z T : Scheme.{u}} (p : Z ⟶ T) [IsProper p] [IsLocallyNoetherian T]
    (t : T) (hfin : (p ⁻¹' {t}).Finite) (hflat : ∀ z, p z = t → (p.stalkMap z).hom.Flat) :
    ∃ V : T.Opens, t ∈ V ∧ IsFinite (p ∣_ V) ∧ ∀ z, p z ∈ V → (p.stalkMap z).hom.Flat := by
  obtain ⟨V1, htV1, hV1⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton p t hfin
  obtain ⟨U, hU, htU, hUV1⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens htV1
  have hU' : IsAffineOpen U := hU
  have : IsFinite (p ∣_ U) := isFinite_restrict_of_le p hUV1
  have : IsAffine U := hU'
  have hV : IsAffineOpen (p ⁻¹ᵁ U) := isAffine_of_isAffineHom (p ∣_ U)
  have : IsNoetherianRing Γ(T, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU'⟩
  obtain ⟨b, htb, H⟩ := exists_basicOpen_flat_stalk p U hU' hV
    (finite_app_of_isFinite_restrict p U hU') t htU hflat
  exact ⟨T.basicOpen b, htb, isFinite_restrict_of_le p ((T.basicOpen_le b).trans hUV1), H⟩

end Scheme

section Const

end Const

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IsogDegA_Mult =====
section

/-!
# S4-IsogDegA, file Mult: the degree is multiplicative (O4)

If `f ≫ g` is dominant and `g` has discrete fibres, then `f` is dominant: `g` sends both the
generic point `η` and `f η` (a specialization of `η`) to the generic point, and a discrete
fibre has no nontrivial specializations. Together with `degree_comp` (dominant pairs) this gives
`degree (f ≫ g) = degree f * degree g` whenever `g` is locally quasi-finite once dominant, in
particular for every composite of endomorphisms of a proper group variety (O3: dominant ⇒ finite).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology

namespace RamanujanPetersson.IsogDegA

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] [IsAlgClosed k]
  [IsProper A.hom] [IsIntegral A.left]

/-- O4: `deg (φ ∘ ψ) = deg ψ * deg φ` for endomorphisms `ψ`, `φ` (`φ` a group hom). -/
theorem degree_comp_left (ψ φ : A ⟶ A) [IsMonHom φ] :
    degree (ψ ≫ φ).left = degree ψ.left * degree φ.left := by
  rw [Over.comp_left]
  refine degree_comp_of_lqf _ _ fun _ ↦ ?_
  have := isFinite_left A φ
  infer_instance

/-- O4 for group homomorphisms (both factors). -/
theorem degree_comp_left' (ψ φ : A ⟶ A) [IsMonHom ψ] [IsMonHom φ] :
    degree (ψ ≫ φ).left = degree φ.left * degree ψ.left := by
  rw [degree_comp_left, mul_comm]

end Variety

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

variable (φ : A ⟶ A) [IsMonHom φ]

variable [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]

/-- `Ker φ (k)` is the fibre over the origin. -/
noncomputable def kerEquivFiber [IsDominant φ.left] : kerPts A φ ≃ (φ.left ⁻¹' {pt A 1}) := by
  have := isFinite_left A φ
  refine Equiv.ofBijective (fun c ↦ ⟨pt A c.1, by simp [← pt_comp, c.2]⟩) ⟨fun c₁ c₂ h ↦ ?_, ?_⟩
  · exact Subtype.ext (pt_injective A (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := exists_pt_eq A x (isClosed_of_mem_fiber φ.left _ (isClosed_pt A 1) x hx)
    refine ⟨⟨c, pt_injective A ?_⟩, rfl⟩
    rw [pt_comp]
    exact hx

/-- Translations identify all fibres over closed points. -/
noncomputable def fiberEquivFiber [IsDominant φ.left] (y : A.left) (hy : IsClosed ({y} : Set A.left)) :
    (φ.left ⁻¹' {pt A 1}) ≃ (φ.left ⁻¹' {y}) := by
  have := isFinite_left A φ
  have := surjective_of_isDominant A φ
  have hc := Classical.choose_spec (φ.left.surjective y)
  set x₀ := Classical.choose (φ.left.surjective y)
  have hc₀ := Classical.choose_spec (exists_pt_eq A x₀ (isClosed_of_mem_fiber φ.left y hy x₀ hc))
  set c₀ := Classical.choose (exists_pt_eq A x₀ (isClosed_of_mem_fiber φ.left y hy x₀ hc))
  have hcomm : ∀ z, φ.left (translEquiv A c₀ z) = translEquiv A (c₀ ≫ φ) (φ.left z) := fun z ↦ by
    show φ.left ((transl A c₀).left z) = (transl A (c₀ ≫ φ)).left (φ.left z)
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, transl_comp_hom, Over.comp_left,
      Scheme.Hom.comp_apply]
  have hy' : translEquiv A (c₀ ≫ φ) (pt A 1) = y := by
    change (transl A (c₀ ≫ φ)).left (pt A 1) = y
    rw [transl_pt, _root_.one_mul, pt_comp, hc₀, hc]
  refine Equiv.subtypeEquiv (translEquiv A c₀) fun z ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hcomm, ← hy']
  exact (translEquiv A (c₀ ≫ φ)).injective.eq_iff.symm

/-- **L24.** For dominant `φ`: `degree φ = [K(A) : φ^* K(A)]`, and `φ` is finite and surjective. -/
theorem isogDeg_L24 [IsDominant φ.left] :
    degree φ.left = @Module.finrank _ _ _ _ (ffAlgebra φ.left).toModule ∧
      IsFinite φ.left ∧ Function.Surjective φ.left := by
  have := surjective_of_isDominant A φ
  exact ⟨degree_of_isDominant _, isFinite_left A φ, φ.left.surjective⟩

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

variable [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]

/-- A dominant endomorphism is surjective on `k`-points. -/
theorem exists_lift (φ : A ⟶ A) [IsMonHom φ] [IsDominant φ.left]
    (c : 𝟙_ (Over (Spec (.of k))) ⟶ A) : ∃ b, b ≫ φ = c := by
  have := isFinite_left A φ
  obtain ⟨x, hx⟩ := (surjective_of_isDominant A φ).surj (pt A c)
  obtain ⟨b, rfl⟩ := exists_pt_eq A x (isClosed_of_mem_fiber φ.left _ (isClosed_pt A c) x hx)
  exact ⟨b, pt_injective A (by rw [pt_comp]; exact hx)⟩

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

theorem tvec_tOf (h : A.left.presheaf.stalk (pt A 1) ⟶ CommRingCat.of (DualNumber k))
    [IsLocalHom h.hom] (hh : h ≫ fstC k = ev0 A)
    (hk : kS A ≫ h = CommRingCat.ofHom (algebraMap k (DualNumber k))) :
    tvec (tOf h hh hk) = h :=
  stalkLift_injective _ _ (tvec_spec _)

theorem coeff_tOf (h : A.left.presheaf.stalk (pt A 1) ⟶ CommRingCat.of (DualNumber k))
    [IsLocalHom h.hom] (hh : h ≫ fstC k = ev0 A)
    (hk : kS A ≫ h = CommRingCat.ofHom (algebraMap k (DualNumber k))) (r) :
    coeff (tOf h hh hk) r = (h.hom r).snd := by
  rw [coeff, tvec_tOf]

end Tangent

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_DerT =====
section

/-!
# S4-IsogDegB, tangent vectors over a `k`-tower (L27 of S4_COREB_ROUTE.md §3)

With `k → S → R` and `k`-points on `S` and `R`: the tangent vector of `exists_tangent_of_not_le` kills all of `S`,
and the residue hypotheses of `Unram.formallyUnramified_of_le` hold.
-/

set_option autoImplicit false

namespace RamanujanPetersson.IsogDegB

open IsLocalRing

section Points

end Points

section Tower

variable {k S R : Type*} [Field k] [CommRing S] [CommRing R] [IsLocalRing S] [IsLocalRing R]
  [Algebra S R] [IsLocalHom (algebraMap S R)] [Algebra k R] [Algebra k S] [IsScalarTower k S R]

/-- **Alg-1 over a tower.** A non-surjective cotangent map gives a nonzero tangent vector of `R`
killed by all of `S`. -/
theorem exists_tangent_of_not_le' (ev : R →ₐ[k] k) (evS : S →ₐ[k] k)
    (hJ : ¬ maximalIdeal R ≤ Ideal.map (algebraMap S R) (maximalIdeal S) ⊔ maximalIdeal R ^ 2) :
    ∃ h : R →ₐ[k] DualNumber k, (∀ r, (h r).fst = ev r) ∧
      (∀ s, (h (algebraMap S R s)).snd = 0) ∧ ∃ r, (h r).snd ≠ 0 := by
  obtain ⟨h, h1, h2, h3⟩ := exists_tangent_of_not_le (S := S) ev (mem_of_ev_eq_zero ev) hJ
  refine ⟨h, h1, fun s ↦ ?_, h3⟩
  have e : algebraMap S R s =
      algebraMap S R (s - algebraMap k S (evS s)) + algebraMap k R (evS s) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply, sub_add_cancel]
  rw [e, map_add, TrivSqZeroExt.snd_add, h2 _ (sub_algebraMap_mem evS s), h.commutes]
  simp [TrivSqZeroExt.algebraMap_eq_inl]

end Tower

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

/-- Finitely many kernel points ⇒ `φ` dominant. -/
theorem isDominant_of_finite_ker (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    [IsIntegral A.left] (h : Finite (kerPts A φ)) : IsDominant φ.left := by
  refine isDominant_of_quasiFiniteAt φ (pt A 1) (quasiFiniteAt_of_finite_fiber φ.left (pt A 1) ?_)
  rw [left_pt_one φ]
  exact finite_fiber_of_finite_ker φ h

end Variety

end RamanujanPetersson.IsogDegB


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
open RamanujanPetersson.Places (Rfin)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.IsogDegA
open RamanujanPetersson.JacDivisors

universe u

section OpenImm

variable {P U C : Scheme.{u}} [IsIntegral P] [IsIntegral U] [IsIntegral C] (ι : U ⟶ C) [IsOpenImmersion ι]
  [IsDominant ι]

/-- Regularity and values of `(ffMap ι)⁻¹ H` along `ℓ ≫ ι`. -/
lemma fpull_invFF (ℓ : P ⟶ U) {H : U.functionField} (hH : RegAt (ℓ (genericPoint P)) H) :
    RegAt ((ℓ ≫ ι) (genericPoint P)) ((inv (ffMap ι)).hom H) ∧
      fpull (ℓ ≫ ι) ((inv (ffMap ι)).hom H) = fpull ℓ H := by
  obtain ⟨w, rfl⟩ := (regAt_iff _ _).mp hH
  obtain ⟨v, rfl⟩ : ∃ v, (ι.stalkMap (ℓ (genericPoint P))).hom v = w :=
    ⟨(inv (ι.stalkMap (ℓ (genericPoint P)))).hom w, by
      rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]⟩
  rw [invFF_algebraMap ι (ℓ (genericPoint P)) v]
  refine ⟨(regAt_iff _ _).mpr ⟨v, rfl⟩, ?_⟩
  refine (fpull_algebraMap (ℓ ≫ ι) v).trans ?_
  rw [fpull_algebraMap ℓ, Scheme.Hom.stalkMap_comp]
  rfl

end OpenImm

section SpecVal

variable {R : Type u} [CommRing R] [IsDomain R]

/-- The global function `a` of `Spec R` as a rational function. -/
noncomputable def gff (a : R) : (Spec (.of R)).functionField :=
  (Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv.hom a)

lemma appTop_SpecMap {S : Type u} [CommRing S] (φ : R →+* S) (a : R) :
    (Scheme.ΓSpecIso (.of S)).inv.hom (φ a) =
      (Spec.map (CommRingCat.ofHom φ)).appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom a) :=
  congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))

end SpecVal

section Trace

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The constant `c` as a rational function on `Spec K`. -/
noncomputable def kff (c : K) : (𝟙_ (Over (Spec (.of K)))).left.functionField := gff (R := K) c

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

/-- **The quadratic relation** from the cube relation and symmetry. -/
theorem quad_of_cube_fun (hQ0 : Q 0 = 0)
    (hcube : ∀ a b e : R, Q (a + b + e) - Q (a + b) - Q (a + e) - Q (b + e) + Q a + Q b + Q e = 0)
    (hsym : ∀ a, Q (-a) = Q a) (n : ℤ) (a b : R) :
    Q (n • a + b) = n ^ 2 • Q a + n • polar Q a b + Q b := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [quad_step hQ0 hcube hsym, ih]
    simp only [add_sq, add_smul, mul_smul, one_pow, mul_one, one_smul]
    abel
  | pred i ih =>
    have hs := quad_step hQ0 hcube hsym (-(i : ℤ) - 1) a b
    rw [sub_add_cancel, ih] at hs
    have h : Q ((-(i : ℤ) - 1) • a + b) = ((-(i : ℤ)) ^ 2 • Q a + (-(i : ℤ)) • polar Q a b + Q b) -
        (2 * (-(i : ℤ) - 1) + 1) • Q a - polar Q a b := by
      rw [hs]
      abel
    rw [h]
    simp only [sub_sq, neg_sq, add_smul, sub_smul, mul_smul, one_pow, mul_one, one_smul, neg_smul, two_smul]
    abel

end Quad

end RamanujanPetersson.DegPoly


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

/-- **C2 (core).** If `‖Res(P₀, F)‖_l = ‖det F(M)‖_l` for every integer `F` with `p ∤ F(0)`, then
`charpoly M = P₀` over `ℤ_l`. -/
theorem charpoly_eq_of_norm_det {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) {P0 : ℤ[X]} (hP0 : P0.Monic)
    {T : Type*} [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T]
    (M : Module.End ℤ_[l] T)
    (hkey : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
      ‖((resultant P0 F : ℤ) : ℤ_[l])‖ = ‖LinearMap.det (aeval M (F.map (Int.castRingHom ℤ_[l])))‖) :
    M.charpoly = P0.map (Int.castRingHom ℤ_[l]) := by
  have hι : Function.Injective (algebraMap ℤ_[l] ℚ_[l]) := IsFractionRing.injective ℤ_[l] ℚ_[l]
  have hz : Function.Injective (Int.castRingHom ℤ_[l]) := (Int.castRingHom ℤ_[l]).injective_int
  have hχ : M.charpoly.Monic := LinearMap.charpoly_monic M
  have hP : (P0.map (Int.castRingHom ℤ_[l])).Monic := hP0.map _
  have H : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
      ‖resultant (P0.map (Int.castRingHom ℤ_[l])) (F.map (Int.castRingHom ℤ_[l]))‖ =
        ‖resultant M.charpoly (F.map (Int.castRingHom ℤ_[l]))‖ := by
    intro F hF
    have h := hkey F hF
    rw [linearMap_det_aeval_eq_resultant, ← LinearMap.charpoly_natDegree M] at h
    rw [← h, natDegree_map_eq_of_injective hz, natDegree_map_eq_of_injective hz, resultant_map_map,
      eq_intCast]
  have heq := eq_of_norm_resultant_eq (hP.map _) (hχ.map _) (norm_resultant_eq_of_int_rat hp hpl hP hχ H)
  exact (Polynomial.map_injective _ hι heq).symm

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

theorem isTateMat_intCast (a : ℤ) :
    IsTateMat hdiv b1 hb1 (a : AddMonoid.End G) (a : Matrix (Fin s) (Fin s) ℤ_[l]) := by
  induction a using Int.induction_on with
  | zero => simpa using isTateMat_zero hdiv b1 hb1
  | succ n ih =>
    have h := isTateMat_add hdiv b1 hb1 ih (isTateMat_one hdiv b1 hb1)
    rwa [Int.cast_add, Int.cast_add, Int.cast_one, Int.cast_one]
  | pred n ih =>
    have h := ih.sub hdiv b1 hb1 (isTateMat_one hdiv b1 hb1)
    rwa [Int.cast_sub, Int.cast_sub, Int.cast_one, Int.cast_one]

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

theorem unrIn_of_algEquiv {L₁ : IntermediateField K Ω₁} {L₂ : IntermediateField K Ω₂} (e : L₁ ≃ₐ[K] L₂)
    (h : UnrIn A K Ω₁ L₁) : UnrIn A K Ω₂ L₂ := by
  obtain ⟨hfd, hgal, hun⟩ := h
  refine ⟨LinearEquiv.finiteDimensional e.toLinearEquiv, IsGalois.of_algEquiv e, ?_⟩
  exact inertia_eq_bot_of_equiv₂ (intClMap (A := A) e) (AlgEquiv.autCongr e) (intClMap_smul e) hun

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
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

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]

lemma classSum_conj (a : G → R) (h : G) : classSum (fun g => a (h * g * h⁻¹)) = classSum a := by
  funext c
  rw [classSum_apply, classSum_apply]
  refine Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ (fun g => ?_)
  by_cases hg : ConjClasses.mk g = c
  · rw [if_pos hg]
    exact (if_pos (show ConjClasses.mk ((MulAut.conj h).toEquiv g) = c from
      (mk_conj h g).trans hg)).symm
  · rw [if_neg hg]
    exact (if_neg (show ¬ ConjClasses.mk ((MulAut.conj h).toEquiv g) = c from
      fun h' => hg ((mk_conj h g).symm.trans h'))).symm

end ClassSum

section Higman

end Higman

end RamanujanPetersson.HattoriStallings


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

end Pi

section QMap

end QMap

section Comb

end Comb

section Iso

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

/-- **E2(c), injectivity** of `Phi`. -/
theorem Phi_injective [Finite Λ] [Finite Gf] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
    (hall : H2All Λ G Γ l N) (hπ : IsOpen (π.ker : Set G)) : Function.Injective (Phi π Γ τ) := by
  classical
  haveI := Fintype.ofFinite M
  have := finite_A Λ Gf
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ u
  obtain ⟨c, rfl⟩ := Theta_surjective π Γ x
  have hCK : ∀ g, (assemble π Γ M c : Γ → M → MonoidAlgebra Λ Gf) g ∈ (qKer π τ).toSubmodule := fun g => by
    rw [mem_qKer]
    have h1 : (Phi π Γ τ (Representation.Coinvariants.mk _ (Theta Λ π Γ M c)) : Γ → M) g = 0 := by
      rw [hu]
      rfl
    rw [Phi_mk_Theta] at h1
    have h2 : (assemble π Γ M c : Γ → M → MonoidAlgebra Λ Gf) g = fun m => (c m : Γ → MonoidAlgebra Λ Gf) g :=
      funext fun m => assemble_apply π Γ M c g m
    rw [h2]
    exact h1
  haveI : Fintype (qKer π τ).toSubmodule := Fintype.ofFinite _
  obtain ⟨D, hD⟩ := lift_of_values (piRep Λ π (qKer π τ).toSubmodule) (piRep Λ π M) Γ hall
    (nsmul_eq_zero_of_cast hΛ) (isOpen_piRep_ker π _ hπ)
    (combMap fun k : (qKer π τ).toSubmodule => (k : M → MonoidAlgebra Λ Gf))
    (combMap_equiv π fun k : (qKer π τ).toSubmodule => (k : M → MonoidAlgebra Λ Gf)) (qKer π τ)
    (fun d => (mem_qKer π τ _).2 (by
      rw [qMap_combMap]
      exact Finset.sum_eq_zero fun k _ => by rw [(mem_qKer π τ _).1 k.2, map_zero]))
    (fun w hw => ⟨Pi.single ⟨w, hw⟩ 1, combMap_single _ _⟩) (assemble π Γ M c) hCK
  have hc : ∀ m, c m = ∑ k : (qKer π τ).toSubmodule,
      eMul π Γ ((k : M → MonoidAlgebra Λ Gf) m) (projZ1 π Γ (qKer π τ).toSubmodule k D) :=
    fun m => Subtype.ext (funext fun g => by
      rw [← assemble_apply π Γ M c g m, ← hD g, combMap_apply, Submodule.coe_sum, Finset.sum_apply]
      rfl)
  rw [Theta_apply]
  simp_rw [hc, sum_tmul, map_sum, mk_eMul_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := mk_sum_tmul π Γ τ (projZ1 π Γ (qKer π τ).toSubmodule k D) (k : M → MonoidAlgebra Λ Gf)
  rw [(mem_qKer π τ _).1 k.2, tmul_zero, map_zero] at hk
  exact hk

end Iso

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

theorem IsProj.retract (hρ : IsProj ρ) {i : Q →ₗ[R] P} {r : P →ₗ[R] Q}
    (hi : IsEquivariant σ ρ i) (hr : IsEquivariant ρ σ r) (hri : r ∘ₗ i = LinearMap.id) :
    IsProj σ :=
  let ⟨_, hE⟩ := hρ
  ⟨_, hE.retract hi hr hri⟩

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

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable [Module.Free R P] [Module.Finite R P]

/-- Fibre counting: `∑_h f (h⁻¹ γ h) = |Z(γ)| · ∑_{g ∈ [γ]} f g`. -/
lemma sum_conj_eq_card_mul_classSum (f : G → R) (γ : G) :
    ∑ h : G, f (h⁻¹ * γ * h) =
      (Nat.card {z : G // z⁻¹ * γ * z = γ} : R) * classSum f (ConjClasses.mk γ) := by
  classical
  have hZ : Nat.card {z : G // z⁻¹ * γ * z = γ} =
      (Finset.univ.filter fun z : G => z⁻¹ * γ * z = γ).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hZ, classSum_apply, Finset.mul_sum]
  have e1 : ∀ h : G, f (h⁻¹ * γ * h) = ∑ g : G, if h⁻¹ * γ * h = g then f g else 0 := fun h => by
    rw [Finset.sum_ite_eq]; simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hg : IsConj γ g
  · have hmk : ConjClasses.mk g = ConjClasses.mk γ :=
      (ConjClasses.mk_eq_mk_iff_isConj.2 hg).symm
    rw [if_pos hmk, card_conj_fiber γ g hg]
  · have hmk : ¬ ConjClasses.mk g = ConjClasses.mk γ := fun h =>
      hg (ConjClasses.mk_eq_mk_iff_isConj.1 h.symm)
    rw [if_neg hmk, card_conj_fiber_eq_zero γ g hg]
    simp

end TraceRel

section Coinv

end Coinv

section Twisted

end Twisted

section BaseChange

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}
variable (A : Type*) [CommRing A] [Algebra R A]

variable {A}

lemma IsProj.baseChange (hρ : IsProj ρ) : IsProj (repBaseChange A ρ) :=
  let ⟨_, hE⟩ := hρ
  ⟨_, hE.baseChange⟩

variable [Module.Free R P] [Module.Finite R P]

lemma classSum_algebraMap (f : G → R) (c : ConjClasses G) :
    classSum (fun g => algebraMap R A (f g)) c = algebraMap R A (classSum f c) := by
  classical
  rw [classSum_apply, classSum_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

end BaseChange

section Conj

end Conj

end RamanujanPetersson.HattoriStallings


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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) (hπ : IsOpen (π.ker : Set G)) {M : Type} [AddCommGroup M] [Module Λ M]

variable (Λ) in
/-- `d¹` as an intertwining map. -/
def d1I : IntertwiningMap (rho1 Λ π Γ S) (rho2 Λ π Γ I) := ⟨d1 Λ π Γ I hπ, d1_equiv π Γ I hπ⟩

theorem d1I_apply (p : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) : d1I Λ π Γ I hπ p = d1 Λ π Γ I hπ p := rfl

theorem d1I_val_apply (p : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) (s : S) (g : ↥(Γ ⊓ I s)) :
    ((d1I Λ π Γ I hπ p s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf)) g =
      (p.1 : Γ → MonoidAlgebra Λ Gf) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ - (single (π g) 1 * p.2 s - p.2 s) := rfl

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

variable {k : Type*} [Field k] {S : Type*} [Group S] [Fintype S]
variable {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
variable {σ : Representation k S M}

/-- **Field case.** A finite-dimensional representation of a `p`-group over a finite field of
characteristic `p` whose invariants are norms (`Ĥ⁰(S, M) = 0`) is projective (in fact free). -/
theorem isProj_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k] (hS : IsPGroup p S)
    (hN : ∀ x : M, (∀ s : S, σ s x = x) → ∃ y : M, x = ∑ s : S, σ s y) : IsProj σ := by
  classical
  -- a basis of the invariants, written as norms
  let I := σ.invariants
  let n := Module.finrank k I
  let bI : Module.Basis (Fin n) k I := Module.finBasis k I
  have hyex : ∀ j : Fin n, ∃ y : M, ((bI j : I) : M) = ∑ s : S, σ s y := fun j =>
    hN _ ((Representation.mem_invariants σ _).1 (bI j).2)
  choose y hy using hyex
  -- the free permutation module on `Fin n × S`
  letI : MulAction S (Fin n × S) := prodRightAction (Fin n) S
  have hsmul : ∀ (s : S) (x : Fin n × S), s • x = (x.1, s * x.2) := fun _ _ => rfl
  let ρF := permRep k S (Fin n × S)
  have hρF : ∀ (s : S) (f : Fin n × S → k) (x : Fin n × S), ρF s f x = f (x.1, s⁻¹ * x.2) :=
    fun s f x => by simp only [ρF, permRep_apply, hsmul]
  -- `φ (e_(j,t)) = σ t (y j)`
  let φ : (Fin n × S → k) →ₗ[k] M := Fintype.linearCombination k (fun x : Fin n × S => σ x.2 (y x.1))
  have hφ : ∀ f : Fin n × S → k, φ f = ∑ x : Fin n × S, f x • σ x.2 (y x.1) := fun _ => rfl
  have hφE : IsEquivariant ρF σ φ := by
    refine isEquivariant_iff.2 fun g f => ?_
    rw [hφ, hφ, map_sum]
    refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g⁻¹)) _ _ fun x => ?_
    simp only [hρF, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.refl_apply, Equiv.coe_mulLeft, map_smul, rep_apply_apply σ, mul_inv_cancel_left]
    rfl
  have hinvF : ∀ f : Fin n × S → k, (∀ s : S, ρF s f = f) → f = fun x => f (x.1, 1) := by
    intro f hf
    funext x
    have h := congrFun (hf x.2⁻¹) (x.1, 1)
    simp only [hρF, inv_inv, mul_one] at h
    exact h
  have hφc : ∀ c : Fin n → k, φ (fun x => c x.1) = ∑ j, c j • ((bI j : I) : M) := by
    intro c
    simp only [hφ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j, Finset.smul_sum]
  have hli : ∀ c : Fin n → k, ∑ j, c j • ((bI j : I) : M) = 0 → c = 0 := by
    intro c hc
    have hc' : ∑ j, c j • bI j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      exact hc
    funext j
    exact Fintype.linearIndependent_iff.1 bI.linearIndependent c hc' j
  -- `φ` is injective (fixed-point lemma)
  have hker : LinearMap.ker φ = ⊥ := by
    refine eq_bot_of_no_invariants (θ := ρF) p hS (LinearMap.ker φ) (fun s f hf => ?_)
      (fun f hf hinv => ?_)
    · rw [LinearMap.mem_ker] at hf ⊢
      rw [hφE.apply, hf, map_zero]
    · rw [LinearMap.mem_ker] at hf
      have hfc := hinvF f hinv
      have h2 : φ (fun x => f (x.1, 1)) = ∑ j, f (j, 1) • ((bI j : I) : M) :=
        hφc (fun j => f (j, 1))
      rw [← hfc] at h2
      rw [h2] at hf
      have h3 := hli _ hf
      rw [hfc]
      funext x
      exact congrFun h3 x.1
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective φ hker
  -- the equivariant retraction `r m (j, t) = L (σ t⁻¹ m) (j, 1)`
  let r : M →ₗ[k] (Fin n × S → k) :=
    LinearMap.pi fun x : Fin n × S =>
      (LinearMap.proj ((x.1, 1) : Fin n × S) ∘ₗ L) ∘ₗ σ x.2⁻¹
  have hr : ∀ (m : M) (x : Fin n × S), r m x = L (σ x.2⁻¹ m) (x.1, 1) := fun _ _ => rfl
  have hrE : IsEquivariant σ ρF r := by
    refine isEquivariant_iff.2 fun g m => ?_
    funext x
    rw [hρF, hr, hr, rep_apply_apply σ]
    simp only
    rw [show (g⁻¹ * x.2)⁻¹ = x.2⁻¹ * g by group]
  have hrφ : ∀ f, r (φ f) = f := by
    intro f
    funext x
    rw [hr, ← hφE.apply, ← LinearMap.comp_apply L φ, hL, LinearMap.id_apply]
    simp only [hρF, inv_inv, mul_one, Prod.mk.eta]
  -- `r` is injective (fixed-point lemma again)
  have : Finite M := Module.finite_of_finite k
  have hrker : LinearMap.ker r = ⊥ := by
    refine eq_bot_of_no_invariants (θ := σ) p hS (LinearMap.ker r) (fun s m hm => ?_)
      (fun m hm hinv => ?_)
    · rw [LinearMap.mem_ker] at hm ⊢
      rw [hrE.apply, hm, map_zero]
    · rw [LinearMap.mem_ker] at hm
      have hmI : m ∈ I := (Representation.mem_invariants σ m).2 hinv
      obtain ⟨c, hm'⟩ : ∃ c : Fin n → k, m = ∑ j, c j • ((bI j : I) : M) := by
        refine ⟨bI.repr ⟨m, hmI⟩, ?_⟩
        have h := congrArg Subtype.val (bI.sum_repr ⟨m, hmI⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h
        exact h.symm
      have hmφ : m = φ (fun x => c x.1) := by rw [hφc]; exact hm'
      rw [hmφ, hrφ] at hm
      have hc0 : ∀ j, c j = 0 := fun j => by simpa using congrFun hm (j, 1)
      rw [hm']
      simp [hc0]
  have hrinj : Function.Injective r := LinearMap.ker_eq_bot.1 hrker
  have hφr : φ ∘ₗ r = LinearMap.id :=
    LinearMap.ext fun m => hrinj (by simp only [LinearMap.comp_apply, LinearMap.id_apply, hrφ])
  refine IsProj.retract (isProj_permRep fun s x hx => ?_) hrE hφE hφr
  rw [hsmul] at hx
  simpa using congrArg Prod.snd hx

end FieldCase

section Relative

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}

theorem IsProj.of_subgroup (S : Subgroup G) [Fintype S] (hS : IsProj (ρ.comp S.subtype))
    (hu : IsUnit (S.index : R)) : IsProj ρ := by
  obtain ⟨E, hE⟩ := hS
  obtain ⟨u, hu⟩ := hu
  exact ⟨_, hE.of_subgroup S (u := ↑u⁻¹) (by rw [← hu, Units.inv_mul])⟩

end Relative

section Lift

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

section Hyps

variable [IsLocalRing Λ] [Finite Λ] {ϖ : Λ} (hϖ : maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ}
  (hn : ϖ ^ n = 0) (hn' : ∀ m < n, ϖ ^ m ≠ 0) {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
  (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N) (hπ : IsOpen (π.ker : Set G))
  [Module.Finite Λ (Z1 (regRep Λ π) Γ)] [∀ s, Module.Finite Λ (Z1 (regRep Λ π) (Γ ⊓ I s))]

include hϖ hn hn' hΛ hall hallI hπ in
/-- All terms of `PC` are free and finite over `Λ` (E2(a), `free_E`). -/
theorem pc_free_finite [Finite Gf] [Finite S] :
    (∀ i, Module.Free Λ (PC Λ π Γ I i)) ∧ ∀ i, Module.Finite Λ (PC Λ π Γ I i) := by
  have : Module.Free Λ (Z1 (regRep Λ π) Γ) := free_E π Γ hϖ hn hn' hΛ hall hπ
  have : ∀ s, Module.Free Λ (Z1 (regRep Λ π) (Γ ⊓ I s)) := fun s =>
    free_E π (Γ ⊓ I s) hϖ hn hn' hΛ (hallI s) hπ
  exact ⟨fun i => inferInstance, fun i => inferInstance⟩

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

theorem kerEquivZ1c_apply (p : LinearMap.ker (cx1 ρ Γ I hρ)) :
    ((kerEquivZ1c ρ Γ I hρ p : Z1c ρ Γ I) : (Γ → M) × (S → M)) = ((p.1.1 : Γ → M), p.1.2) := rfl

/-- `im d⁰` corresponds to the relative coboundaries `B1c`. -/
theorem map_range_cx0 :
    ((LinearMap.range (cx0 ρ Γ S hρ)).comap (LinearMap.ker (cx1 ρ Γ I hρ)).subtype).map
      (kerEquivZ1c ρ Γ I hρ : LinearMap.ker (cx1 ρ Γ I hρ) →ₗ[k] Z1c ρ Γ I) =
      (B1c ρ Γ I).comap (Z1c ρ Γ I).subtype := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  simp only [Submodule.mem_comap, LinearMap.mem_range, Submodule.subtype_apply,
    LinearEquiv.coe_coe, mem_B1c]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨x.2, m, fun g => ?_, fun s => ?_⟩
    · exact (congrArg (fun p : Z1 ρ Γ × (S → M) => (p.1 : Γ → M) g) hm).symm
    · exact (congrArg (fun p : Z1 ρ Γ × (S → M) => p.2 s) hm).symm
  · rintro ⟨-, m, hm, hm'⟩
    exact ⟨m, Prod.ext (Subtype.ext (funext fun g => (hm g).symm)) (funext fun s => (hm' s).symm)⟩

/-- `d⁰` landing in `Z1c ≃ ker d¹`: `m ↦ (dm, (m)_s)`. -/
def cx0c : M →ₗ[k] Z1c ρ Γ I :=
  (kerEquivZ1c ρ Γ I hρ).toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (cx1 ρ Γ I hρ)) (cx0 ρ Γ S hρ) (cx0_mem_ker ρ Γ I hρ)

theorem cx0c_apply (m : M) :
    ((cx0c ρ Γ I hρ m : Z1c ρ Γ I) : (Γ → M) × (S → M)) = (fun g : Γ => ρ g m - m, fun _ => m) := rfl

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_FrobIso =====
section

/-!
# S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula

The cone Frobenius (`frob1`, `frob2` of `Def_RP_PerfectCx_Frob`) preserves `ker d¹` (`frobKer`), where it is the
`twistc` operator of `CurveCoh_Pair` (`kerEquivZ1c_frobKer`), so it induces `frobH1c` on `H¹_c` (`frobH1c_kerEquiv`);
it also induces `frobH2K` on `H²(K) = coker d¹`. On the perfect complex `PC` the Frobenius `frobPC` is
`Gf`-equivariant (`frobPC_equiv`) and the identifications `(PC i ⊗ M)_{Gf} ≅ K^i(M)` carry `frobPC i ⊗ id` to the
cone Frobenius with coefficients `τ ∘ π` (`pcIso0_frob`, `pcIso1_frob`, `pcIso2_frob`). Hence (`lefschetz_frob`)
`Tr(F | M) - Tr(F | K¹(M)) + Tr(F | K²(M)) = Σ_c L(frobPC)[c] · Tr(τ(c)⁻¹ | M)` (SGA 4½, *Rapport*).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct

noncomputable section

section H

end H

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)
  (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

theorem frobPC_equiv : ∀ i, RamanujanPetersson.HattoriStallings.IsEquivariant (ρPC Λ π Γ I i) (ρPC Λ π Γ I i) (frobPC Λ π Γ I ψ t h hI i) :=
  triMap_equiv (show RamanujanPetersson.HattoriStallings.IsEquivariant (rRep Λ Gf) (rRep Λ Gf) (regRep Λ π ψ) from
      fun x => LinearMap.ext fun a => (mulRight_regRep π (single x⁻¹ 1) ψ a).symm)
    (frob1_equiv (Λ := Λ) (π := π) (Γ := Γ) (ψ := ψ) (t := t) (h := h))
    (frob2_equiv (Λ := Λ) (π := π) (Γ := Γ) (I := I) (ψ := ψ) (t := t) (h := h) hI)

end Model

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

variable [Fintype (Δ.map π)]

theorem indFun_lc (hπ : IsOpen (π.ker : Set G)) (χ : K → Λ) (hχc : IsLocallyConstant χ)
    (hχ : ∀ a b, χ (a * b) = χ a + χ b) : IsLocallyConstant (indFun π Δ K hK χ) := by
  have h10 : χ 1 = 0 := by
    have h := hχ 1 1
    rw [mul_one] at h
    simpa using h
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (hχc {0})
  have hO0 : ∀ k : K, (k : G) ∈ O → χ k = 0 := fun k hk => by
    have h : k ∈ χ ⁻¹' {0} := by rw [← hOeq]; exact hk
    exact h
  have h1O : (1 : G) ∈ O := by
    have h : (1 : K) ∈ χ ⁻¹' {0} := h10
    rw [← hOeq] at h
    exact h
  refine lc_of_cocycle (regRep Λ π) Δ (indFun_mul π Δ K hK χ hχ)
    (W := ⋂ p : Δ.map π, (fun w : Δ => (secOf π Δ p)⁻¹ * (w : G) * secOf π Δ p) ⁻¹' (O ∩ π.ker)) ?_ ?_ ?_
  · exact isOpen_iInter_of_finite fun p => (hO.inter hπ).preimage (by fun_prop)
  · simp only [Set.mem_iInter, Set.mem_preimage, OneMemClass.coe_one, mul_one, inv_mul_cancel]
    exact fun _ => ⟨h1O, π.ker.one_mem⟩
  · intro w hw
    have hw' := Set.mem_iInter.1 hw
    have hw1 : π (w : G) = 1 := by
      have h := (hw' 1).2
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
        secOf_map π Δ (1 : Δ.map π).2] at h
      simpa using h
    unfold indFun
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hO0 _ ?_, single_zero]
    rw [indK_coe_of_ker π Δ K hK p w hw1]
    exact (hw' p).1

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf)

variable {N : ℕ} [NeZero N]

/-- (Linv) from `LocGen`. -/
theorem linv_of_locGen {Δ K I' : Subgroup G} (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1) (hΔ : Δ ≤ I') {τ : K}
    (h : LocGen K I' N τ) (hN : (N : Λ) = 0) (e : Z1 (regRep Λ π) Δ) (g : Δ) :
    (e : Δ → MonoidAlgebra Λ Gf) (g * ⟨τ, ((hK τ).1 τ.2).1⟩ * g⁻¹) =
      (e : Δ → MonoidAlgebra Λ Gf) ⟨τ, ((hK τ).1 τ.2).1⟩ := by
  have hτ := (hK τ).1 τ.2
  have hj : (g : G) * τ * (g : G)⁻¹ ∈ K := (hK _).2 ⟨Δ.mul_mem (Δ.mul_mem g.2 hτ.1) (Δ.inv_mem g.2), by
    rw [map_mul, map_mul, map_inv, hτ.2, mul_one, mul_inv_cancel]⟩
  exact h.conj (nsmul_alg hN) _ (resK_lc π Δ K hK e) (resK_add π Δ K hK e) g (hΔ g.2) hj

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

theorem gF_inv (h : Gf) : gF π Γ τ ∘ₗ ((rRepΓ π Γ).tprod τ) h = gF π Γ τ := by
  refine TensorProduct.ext' fun x m => ?_
  induction x using Coinvariants.induction_on with
  | h a =>
    have hinv : τ h⁻¹ (τ h m) = m := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul, rRepΓ_mk, gF_mk_tmul,
      gF_mk_tmul, map_mul, Module.End.mul_apply, Representation.asAlgebraHom_single_one, hinv]

/-- Balancedness: `⟦⟦b a⟧ ⊗ m⟧ = ⟦⟦b⟧ ⊗ a · m⟧`. -/
theorem gmk_mul_tmul (b a : MonoidAlgebra Λ Gf) (m : M) :
    Coinvariants.mk ((rRepΓ π Γ).tprod τ) (Coinvariants.mk _ (b * a) ⊗ₜ m) =
      Coinvariants.mk ((rRepΓ π Γ).tprod τ) (Coinvariants.mk _ b ⊗ₜ τ.asAlgebraHom a m) := by
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    rw [Representation.asAlgebraHom_of, of_apply]
    have hb : (Coinvariants.mk ((regRep Λ π).comp Γ.subtype) (b * single x 1) : AΓ (Λ := Λ) π Γ) =
        rRepΓ π Γ x⁻¹ (Coinvariants.mk _ b) := by rw [rRepΓ_mk, inv_inv]
    rw [hb, Coinvariants.mk_inv_tmul]
  | add a a' ha ha' => simp only [mul_add, map_add, add_tmul, ha, ha', LinearMap.add_apply, tmul_add]
  | smul r a ha => simp only [mul_smul_comm, map_smul, ← smul_tmul', ha, LinearMap.smul_apply, tmul_smul]

theorem gBk_inv (g : Γ) :
    (Coinvariants.mk ((rRepΓ π Γ).tprod τ) ∘ₗ TensorProduct.mk Λ (AΓ (Λ := Λ) π Γ) M (Coinvariants.mk _ 1)) ∘ₗ
        ((τ.comp π).comp Γ.subtype) g =
      Coinvariants.mk ((rRepΓ π Γ).tprod τ) ∘ₗ TensorProduct.mk Λ (AΓ (Λ := Λ) π Γ) M (Coinvariants.mk _ 1) := by
  refine LinearMap.ext fun m => ?_
  show Coinvariants.mk ((rRepΓ π Γ).tprod τ) (Coinvariants.mk _ 1 ⊗ₜ τ (π (g : G)) m) =
    Coinvariants.mk ((rRepΓ π Γ).tprod τ) (Coinvariants.mk _ 1 ⊗ₜ m)
  rw [← Coinvariants.mk_inv_tmul (rRepΓ π Γ) τ, rRepΓ_mk, inv_inv, one_mul]
  have h1 : (Coinvariants.mk ((regRep Λ π).comp Γ.subtype) (single (π (g : G)) 1) : AΓ (Λ := Λ) π Γ) =
      Coinvariants.mk _ 1 := by
    have := Coinvariants.mk_self_apply ((regRep Λ π).comp Γ.subtype) g (1 : MonoidAlgebra Λ Gf)
    rw [← this]
    show _ = Coinvariants.mk _ (single (π (g : G)) 1 * 1)
    rw [mul_one]
  rw [h1]

end CoinvG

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

/-- `coker f ⊗ M → (W ⊗ M)_G / im`. -/
def cokT : (W ⧸ LinearMap.range f.toLinearMap) ⊗[k] M →ₗ[k]
    (Coinvariants (ρ.tprod τ) ⧸ LinearMap.range (Coinvariants.map _ _ (f.rTensor τ))) :=
  TensorProduct.lift (Submodule.liftQ _ (cokB f τ) (range_le_ker_cokB f τ))

end RExact

section Top

end Top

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

variable {π Γ I}

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

/-- `R ∘ d¹ = 0` (the residue theorem `GR`). -/
theorem resL_d1 (hπ : IsOpen (π.ker : Set G)) (p : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) :
    H.resL (d1 Λ π Γ I hπ p) = 0 := by
  rw [resL_apply]
  have h : ∀ s, ((d1 Λ π Γ I hπ p s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s)) =
      (p.1 : Γ → MonoidAlgebra Λ Gf) (H.sG s) := fun s => by
    show (p.1 : Γ → MonoidAlgebra Λ Gf) (H.sG s) - (regRep Λ π (H.σ s) (p.2 s) - p.2 s) =
      (p.1 : Γ → MonoidAlgebra Λ Gf) (H.sG s)
    rw [regRep_apply, H.hσπ s, ← one_def, one_mul, sub_self, sub_zero]
  simp only [h]
  exact H.GR' p.1

end ResHyp

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_E4SEq =====
section

/-!
# S4-PD E4S, part 3: the top term of the cone is `A_Γ`

From `ResHyp` (E4SRes): `R̄ : C = coker d¹ → A` is injective, `Ψ : A_Γ → C`, `[w] ↦ [ε_{s0} · w]` at `s0`, satisfies
`R̄ (Ψ [w]) = N_P · w`, and is a `Gf`-equivariant bijection.
* `cokResEquiv H hπ : C ≃ₗ[Λ] A_Γ`, `cokResEquiv_equiv`: it intertwines `cokRep (d1I ..)` and `rRepΓ π Γ`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} {S : Type} [Fintype S] [DecidableEq S] {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

omit [Fintype Gf] in
/-- `R e = N_P · U` for some `U`. -/
theorem exists_resL_eq (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) :
    ∃ U : MonoidAlgebra Λ Gf, H.resL e = nrmS Λ (Γ.map π) * U := by
  have hu : ∀ s, ∃ u, (e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s) = nrmS Λ ((Γ ⊓ I s).map π) * u := fun s =>
    exists_eq_nrmS_mul_of_inv ((Γ ⊓ I s).map π) _ (fun d hd => H.inv_sg s (e s) d hd)
  choose u hu using hu
  refine ⟨∑ s, u s, ?_⟩
  rw [resL_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hu s, ← mul_assoc, H.hNs s]

end ResHyp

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

end Lft

section Frob

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S] {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)] (ψ : G) (t : S → S) (h : S → Γ)

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

omit [Fintype Gf] in
/-- `N_s · π(ψ h_s) · a = π(ψ) · N_{t s} · a` for `a` invariant under `π(Γ ⊓ I (t s))`. -/
theorem Ns_mul_frob (hD : ∀ s d, d ∈ (Γ ⊓ I (t s)).map π ↔ π (ψ * h s) * d * (π (ψ * h s))⁻¹ ∈ (Γ ⊓ I s).map π)
    (s : S) (a : MonoidAlgebra Λ Gf) (ha : ∀ d ∈ (Γ ⊓ I (t s)).map π, single d (1 : Λ) * a = a) :
    H.Ns s * (single (π (ψ * h s)) (1 : Λ) * a) = single (π ψ) (1 : Λ) * (H.Ns (t s) * a) := by
  obtain ⟨u, rfl⟩ := exists_eq_nrmS_mul_of_inv _ a ha
  have e1 : single (π ψ * π (h s)) (1 : Λ) = single (π ψ) 1 * single (π (h s)) 1 := by
    rw [single_mul_single, one_mul]
  calc H.Ns s * (single (π (ψ * h s)) (1 : Λ) * (nrmS Λ ((Γ ⊓ I (t s)).map π) * u))
      = H.Ns s * (single (π (ψ * h s)) (1 : Λ) * nrmS Λ ((Γ ⊓ I (t s)).map π)) * u := by
        simp only [mul_assoc]
    _ = H.Ns s * nrmS Λ ((Γ ⊓ I s).map π) * single (π (ψ * h s)) (1 : Λ) * u := by
        rw [single_mul_nrmS _ _ _ (hD s), ← mul_assoc]
    _ = nrmS Λ (Γ.map π) * single (π ψ) 1 * single (π (h s)) 1 * u := by
        rw [H.hNs s, map_mul, e1, ← mul_assoc]
    _ = single (π ψ) 1 * (nrmS Λ (Γ.map π) * single (π (h s)) 1) * u := by
        rw [← single_mul_nrmS (Γ.map π) (Γ.map π) (π ψ) (map_conj_mem π Γ ψ), mul_assoc (single _ _)]
    _ = single (π ψ) (1 : Λ) * (H.Ns (t s) * (nrmS Λ ((Γ ⊓ I (t s)).map π) * u)) := by
        rw [nrmS_mul_single (Γ.map π) _ (Subgroup.mem_map_of_mem π (h s).2), ← mul_assoc (H.Ns (t s)),
          H.hNs (t s), mul_assoc]

end ResHyp

end Frob

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_LocQc =====
section

/-!
# S4-Swan (K2), part 10: the quotient ramification function and Herbrand for local data

For `H ⊴ G` and `ϖH` with `D.QData H ϖH`, `nq σ = v(σ ϖH - ϖH)` is right-`H`-invariant, divisible by `|H|`
off `H`, and (quotient formula, part 9) `nq σ = ∑_{h ∈ H} i_G(σ h)`. So `i_{G/H}(σH) := nq σ / |H|` is a
`RamFn (G ⧸ H)` (`QData.ram`) satisfying Serre's `QuotFormula` (`QData.quotFormula`); hence Herbrand's theorem
`π(G^v) = (G/H)^v` (`QData.map_upper`) and `Sw_G(inf ρ) = Sw_{G/H}(ρ)` (`QData.swan_comp`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)

variable {D} {H : Subgroup G} [Fintype H] {ϖH : L}

theorem QData.v_eq_nq [H.Normal] (hq : D.QData H ϖH) {σ : G} (hσ : σ ∉ H) :
    D.v (σ • ϖH - ϖH) = (D.nq ϖH σ : WithTop ℤ) :=
  eq_natCast (D.v_sub_smul_nonneg σ hq.v_nonneg) (hq.v_ne_top hσ)

/-- `nq σ = ∑_{h ∈ H} i_G(σ h)` (the quotient formula in `ℕ`). -/
theorem QData.nq_sum [H.Normal] (hq : D.QData H ϖH) {σ : G} (hσ : σ ∉ H) :
    D.nq ϖH σ = ∑ h : H, (D.ramFn.i (σ * h)).toNat := by
  have h1 := hq.v_quot hσ
  rw [hq.v_eq_nq hσ] at h1
  have h2 : ∀ h : H, D.v ((σ * h) • D.ϖ - D.ϖ) = ((D.ramFn.i (σ * h)).toNat : WithTop ℤ) := by
    intro h
    rw [ramFn_i]
    refine eq_natCast (D.v_sub_smul_nonneg _ (by rw [D.v_ϖ]; exact zero_le_one)) fun ht => ?_
    have h3 := D.eq_one_of_fix_ϖ (sub_eq_zero.1 ((D.v.top_iff).1 ht))
    rw [mul_eq_one_iff_eq_inv] at h3
    exact hσ (h3 ▸ H.inv_mem h.2)
  rw [Finset.sum_congr rfl fun h _ => h2 h, ← Nat.cast_sum] at h1
  exact natCast_inj'.1 h1

end LocData

end

end Swan
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Stab =====
section

/-!
# Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)

`Fix` shows that inertia elements fix the unique small root of the split trinomial `X^(p+1) - F X + 1`. The same proof
only uses that `σ` stabilises the prime (`σ • b ∈ P ↔ b ∈ P`), so it holds for the whole decomposition group:
`valuation_smul_lt_one_stab`, `fix_small_root_stab`, and at a finite level of the pro-chart `fix_of_stab_small`.
Also: inertia elements stabilise their prime (`stab_of_mem_inertia`), and the inertia group is normalised by the
stabiliser (`inertia_conj`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

section Gen

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  {G : Type*} [Group G] [MulSemiringAction G B] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : B), σ • algebraMap B L s = algebraMap B L (σ • s))

include hc in
/-- **T10a (level form).** An element stabilising `P` and fixing `F` fixes the unique small root of the split
trinomial. -/
theorem fix_small_root_stab (P : HeightOneSpectrum B) {p : ℕ} (hp : 0 < p) {F : L} (hF : 1 < P.valuation L F)
    (hs : (trin p F).Splits) {σ : G} (hσ : ∀ b : B, σ • b ∈ P.asIdeal ↔ b ∈ P.asIdeal) (hσF : σ • F = F) {w : L}
    (hw : (trin p F).IsRoot w) (hwv : P.valuation L w < 1) : σ • w = w := by
  obtain ⟨w₀, -, huniq⟩ := trin_existsUnique_small (P.valuation L) hp hF hs
  have hr : (trin p F).IsRoot (σ • w) := by
    have h := congrArg (fun t => σ • t) ((trin_isRoot_iff p F w).1 hw)
    simp only [smul_add, smul_sub, smul_mul', smul_pow', smul_one, smul_zero, hσF] at h
    exact (trin_isRoot_iff p F _).2 h
  exact (huniq (σ • w) ⟨hr, valuation_smul_lt_one_stab hc P hσ hwv⟩).trans (huniq w ⟨hw, hwv⟩).symm

end Gen

section Level

end Level

end

end TameInertia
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

/-- **Serre's quotient formula** along a tower of local data. -/
theorem Tower.quotFormula [Fintype G] [Fintype G'] [DecidableEq G] (hT : Tower D D' ι r) :
    RamFn.QuotFormula D'.ramFn D.ramFn r := by
  intro s hs
  set σ := D'.ramFn.best hT.surj s
  have hσ : r σ = s := D'.ramFn.map_best hT.surj s
  have hσH : σ ∉ r.ker := fun h => hs (by rw [← hσ]; exact h)
  rw [D'.ramFn.sum_fib hT.surj s]
  calc (D.ramFn.i s).toNat * Nat.card r.ker = D'.nq (ι D.ϖ) σ := by
        rw [hT.nq_eq hs σ hσ, Nat.card_eq_fintype_card]
    _ = ∑ h : r.ker, (D'.ramFn.i (σ * h)).toNat := hT.qdata.nq_sum hσH
    _ = _ := by convert rfl

/-- The Swan conductor does not depend on the level. -/
theorem Tower.swan_comp [Fintype G] [Fintype G'] [DecidableEq G] (hT : Tower D D' ι r)
    {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) : D'.ramFn.swan (ρ.comp r) = D.ramFn.swan ρ :=
  RamFn.swan_comp D'.ramFn D.ramFn ρ hT.surj hT.quotFormula

end LocData

end

end Swan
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

/-- (GR) from the residue theorem `hR`. -/
theorem GR [NeZero N] (hN : (N : Λ) = 0) (c : Z1 (regRep Λ π) Γ) :
    ∑ s, D.Ns Λ s * (c : Γ → MonoidAlgebra Λ Gf) (D.sG s) = 0 := by
  have e1 : ∀ s, D.Ns Λ s * (c : Γ → MonoidAlgebra Λ Gf) (D.sG s) =
      ∑ t ∈ Finset.univ.filter (fun t => D.sh t = s), resK π Γ D.ΓH D.hΓH c (D.y t) := fun s => by
    rw [Ns, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← (Finset.mem_filter.1 ht).2]
    exact D.conj_x c t
  rw [Finset.sum_congr rfl fun s _ => e1 s, Finset.sum_fiberwise]
  exact sum_eq_zero_of_zmod D.y D.hR (nsmul_alg hN) _ (resK_lc π Γ D.ΓH D.hΓH c) (resK_add π Γ D.ΓH D.hΓH c)

/-- KEY conjugation lemma: `χ(g⁻¹ σ_s g) = χ(y_t)` when `t` is the cover point over `s` of the coset of `π g⁻¹`. -/
theorem conj_eq [NeZero N] {M : Type*} [AddCommGroup M] (hM : ∀ m : M, N • m = 0) (χ : D.ΓH → M)
    (hχc : IsLocallyConstant χ) (hχ : ∀ a b, χ (a * b) = χ a + χ b) (g : G) (hg : g ∈ Γ) (s : S) (t : T)
    (hts : D.sh t = s) (hgt : (π (D.x t))⁻¹ * (π g)⁻¹ ∈ (Γ ⊓ I s).map π) (hgs : g⁻¹ * D.σ s * g ∈ D.ΓH) :
    χ ⟨g⁻¹ * D.σ s * g, hgs⟩ = χ (D.y t) := by
  subst hts
  obtain ⟨δ, hδ, hδπ⟩ := Subgroup.mem_map.1 hgt
  have hxt := D.hx t
  have hδΓ : δ ∈ Γ := (Subgroup.mem_inf.1 hδ).1
  have hh : g⁻¹ * δ⁻¹ * (D.x t)⁻¹ ∈ D.ΓH := (D.hΓH _).2 ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) (Γ.inv_mem hδΓ))
    (Γ.inv_mem hxt), by simp only [map_mul, map_inv, hδπ]; group⟩
  have hjδ : δ * D.σ (D.sh t) * δ⁻¹ ∈ D.J (D.sh t) := (D.hJ _ _).2 ⟨(Γ ⊓ I (D.sh t)).mul_mem
    ((Γ ⊓ I (D.sh t)).mul_mem hδ (D.hσ _)) ((Γ ⊓ I (D.sh t)).inv_mem hδ), by
    rw [map_mul, map_mul, map_inv, D.hσπ, mul_one, mul_inv_cancel]⟩
  have key := (D.hloc (D.sh t)).conj hM (D.cfun χ t (D.sh t)) (D.cfun_lc χ hχc t _) (D.cfun_add χ hχ t _) δ
    (Subgroup.mem_inf.1 hδ).2 hjδ
  have e1 : g⁻¹ * D.σ (D.sh t) * g = (g⁻¹ * δ⁻¹ * (D.x t)⁻¹) * (D.x t * (δ * D.σ (D.sh t) * δ⁻¹) * (D.x t)⁻¹) *
      (g⁻¹ * δ⁻¹ * (D.x t)⁻¹)⁻¹ := by group
  calc χ ⟨g⁻¹ * D.σ (D.sh t) * g, hgs⟩
      = χ (⟨_, hh⟩ * ⟨_, D.cmem t _ _ hjδ⟩ * (⟨_, hh⟩ : D.ΓH)⁻¹) := congrArg χ (Subtype.ext e1)
    _ = D.cfun χ t (D.sh t) ⟨δ * D.σ (D.sh t) * δ⁻¹, hjδ⟩ := hom_conj χ hχ _ _
    _ = D.cfun χ t (D.sh t) ⟨D.σ (D.sh t), D.hσJ _⟩ := key
    _ = χ (D.y t) := congrArg χ (Subtype.ext (D.hy t).symm)

end ResDat

end Dat

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelWb =====
section

/-!
# S4-EtCompact, O9c assembly A6b (RelWb): the boundary lifts of `bdδ (mk₀ q)`

* `yb`, `fst_eps_bd`; **`phi_wb_bd`**: `φ (w'_b) = ι (v • sp_b (y_b))`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

/-- `y_b := bdStkIso (q_b 1) ∈ (j_* G)_b̄`. -/
abbrev yb (q : unitSh Λ (P1 k) ⟶ bdQ j G) (b : Bd j) : stalk Λ ((push j Λ).obj G) b.1 :=
  (bdStkIso j G b.1 b.2).hom.hom ((((geomPtAt b.1).stalkF Λ).map q).hom (oneStalk Λ b.1))

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_CupDuality_Cover =====
section

/-!
# Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places

For a finite extension `Y / F` of function fields over `K` (both carrying the `K[X] ⊆ RatFunc K` package, with
`F → Y` compatible):
* generic Dedekind pairs: `eUnder A w` (ramification index of `w` over `w.under A`), `valuation_under`, `ord_under`;
* the ring maps `Rfin K F → Rfin K Y`, `Rinf K F → Rinf K Y` (integral, torsion free);
* `contr : Place K Y → Place K F`, `eQ F Q`, **`placeVal_contr`** (`v_Q` on `F` is `v_(contr Q) ^ eQ`), `ord_contr`,
  `evU_contr`;
* `placeVal_eq_of_ord`, `eq_of_ord_mul` (two places with `e' ord' = e ord` coincide) and **`contr_placeEquiv`**
  (contraction is invariant under `F`-automorphisms of `Y`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped WithZero

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin Rinf Oinf)

section Generic

end Generic

section Package

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]
variable {Y : Type*} [Field Y] [Algebra K Y] [Algebra K[X] Y] [Algebra (RatFunc K) Y]
  [IsScalarTower K[X] (RatFunc K) Y] [IsScalarTower K K[X] Y] [FunctionField K Y]
  [Algebra.IsSeparable (RatFunc K) Y]
variable [Algebra F Y] [IsScalarTower K F Y] [IsScalarTower K[X] F Y] [IsScalarTower (RatFunc K) F Y]

/-- The ring map `Rinf K F → Rinf K Y`. -/
noncomputable instance algRinf : Algebra (Rinf K F) (Rinf K Y) :=
  ((IsScalarTower.toAlgHom (Oinf K) F Y).mapIntegralClosure).toRingHom.toAlgebra

theorem algebraMap_rfin (a : Rfin K F) :
    ((algebraMap (Rfin K F) (Rfin K Y) a : Rfin K Y) : Y) = algebraMap F Y a := rfl

theorem algebraMap_rinf (a : Rinf K F) :
    ((algebraMap (Rinf K F) (Rinf K Y) a : Rinf K Y) : Y) = algebraMap F Y a := rfl

instance isScalarTower_rfin_mid : IsScalarTower (Rfin K F) F Y := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance isScalarTower_rinf_mid : IsScalarTower (Rinf K F) F Y := IsScalarTower.of_algebraMap_eq fun _ => rfl

end Package

end RamanujanPetersson.CupDuality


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

open RamanujanPetersson.Places (Rfin Rinf Oinf)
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

/-- The action of `G` on the infinite chart of `L`. -/
@[instance_reducible] def actRinf : MulSemiringAction G (Rinf Fq L) :=
  haveI := smulCommClass_oinf_gal Fq K L G
  inferInstanceAs (MulSemiringAction G (integralClosure (Oinf Fq) L))

theorem actRinf_smul (g : G) (x : Rinf Fq L) :
    letI := actRinf Fq K L G
    ((g • x : Rinf Fq L) : L) = g • (x : L) := rfl

theorem smulDistribClass_rinf :
    letI := actRinf Fq K L G
    SMulDistribClass G (Rinf Fq L) L :=
  letI := actRinf Fq K L G
  ⟨fun g b x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    rfl⟩

end Gal

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Lefschetz_PtCount =====
section

/-!
# S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover

`B / A` with a finite group `G` (`A = B^G`, unramified), a subgroup `H`, an intermediate ring `C` with `C = B^H`,
an algebraically closed field `Ω` with an endomorphism `Fr`, a point `u : A → Ω` and a lift `w0 : B → Ω` of `u` with
`Fr ∘ w0 = w0 ∘ F` (`F ∈ G`). Then (`card_fixed_ptRes`)

  `#{x ∈ G | x⁻¹ F x ∈ H} = #{v : C → Ω over u | Fr ∘ v = v} * |H|`,

via the restrictions `ptRes C w0 x : c ↦ w0 (x • c)` (fibers = left cosets `x H`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtCountGen

end PtCountGen

section PtCount

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]

variable [Finite G] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (H : Subgroup G) {C : Type} [CommRing C] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [SMulCommClass H C B] [Algebra.IsInvariant C B H]

/-- **Fibers of restriction** are the cosets `x0 H`. -/
theorem ptRes_eq_iff (hun : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (u : A →+* Ω)
    (hfin : ∀ w : B →+* Ω, w.comp (algebraMap A B) = u → Finite (B ⧸ RingHom.ker w))
    (w0 : B →+* Ω) (hw0 : w0.comp (algebraMap A B) = u) (x x0 : G) :
    ptRes C w0 x = ptRes C w0 x0 ↔ x0⁻¹ * x ∈ H := by
  constructor
  · intro hxx
    have hover : (w0.comp (MulSemiringAction.toRingHom G B x)).comp (algebraMap A B) = u := by
      refine RingHom.ext fun a => ?_
      show w0 (x • algebraMap A B a) = u a
      rw [smul_algebraMap]
      exact RingHom.congr_fun hw0 a
    haveI := hfin _ hover
    obtain ⟨h, hh⟩ := hom_smul_trans (A := C) (G := H) (w0.comp (MulSemiringAction.toRingHom G B x0))
      (w0.comp (MulSemiringAction.toRingHom G B x)) hxx.symm
    have hx : x = x0 * h := pt_smul_eq hun w0 fun b => by
      rw [mul_smul]
      exact hh b
    rw [hx, inv_mul_cancel_left]
    exact h.2
  · intro hmem
    refine RingHom.ext fun c => ?_
    show w0 (x • algebraMap C B c) = w0 (x0 • algebraMap C B c)
    have hfix : (x0⁻¹ * x) • algebraMap C B c = algebraMap C B c := smul_algebraMap (⟨x0⁻¹ * x, hmem⟩ : H) c
    calc w0 (x • algebraMap C B c) = w0 (x0 • (x0⁻¹ * x) • algebraMap C B c) := by
          rw [← mul_smul, mul_inv_cancel_left]
      _ = w0 (x0 • algebraMap C B c) := by rw [hfix]

end PtCount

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

end PtFixGen

section PtFix

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]
variable [Finite G] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (H : Subgroup G) {C : Type} [CommRing C] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [SMulCommClass H C B] [Algebra.IsInvariant C B H]

/-- Every `Fr`-fixed point of `C` over `u` is the restriction of a translate `w0 ∘ x` with `x⁻¹ F x ∈ H`. -/
theorem ptRes_surj (hun : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) [IsAlgClosed Ω] [FaithfulSMul C B]
    (Fr : Ω →+* Ω) (u : A →+* Ω)
    (hfin : ∀ w : B →+* Ω, w.comp (algebraMap A B) = u → Finite (B ⧸ RingHom.ker w))
    (w0 : B →+* Ω) (hw0 : w0.comp (algebraMap A B) = u) (F : G) (hF : ∀ b, Fr (w0 b) = w0 (F • b))
    (v : C →+* Ω) (hvu : v.comp (algebraMap A C) = u) (hvF : Fr.comp v = v) :
    ∃ x : G, x⁻¹ * F * x ∈ H ∧ ptRes C w0 x = v := by
  have : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B H
  obtain ⟨w, hw⟩ := exists_hom_extend (B := B) v
  have hwu : w.comp (algebraMap A B) = u := by
    rw [IsScalarTower.algebraMap_eq A C B, ← RingHom.comp_assoc, hw, hvu]
  have := hfin w hwu
  obtain ⟨x, hx⟩ := hom_smul_trans (A := A) (G := G) w0 w (hw0.trans hwu.symm)
  have hFu : (Fr.comp w).comp (algebraMap A B) = u := by
    rw [RingHom.comp_assoc, hwu, ← hvu, ← RingHom.comp_assoc, hvF]
  have := hfin (Fr.comp w) hFu
  have hwC : w.comp (algebraMap C B) = (Fr.comp w).comp (algebraMap C B) := by
    rw [RingHom.comp_assoc, hw, hvF]
  obtain ⟨h, hh⟩ := hom_smul_trans (A := C) (G := H) w (Fr.comp w) hwC
  have hFx : F * x = x * h := pt_smul_eq hun w0 fun b => by
    rw [mul_smul, mul_smul, ← hF, ← hx, ← hx]
    exact hh b
  refine ⟨x, ?_, ?_⟩
  · have e : x⁻¹ * F * x = h := by rw [mul_assoc, hFx, inv_mul_cancel_left]
    rw [e]
    exact h.2
  · refine RingHom.ext fun c => ?_
    show w0 (x • algebraMap C B c) = v c
    rw [← hx]
    exact RingHom.congr_fun hw c

end PtFix

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ChartE =====
section

/-!
# S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`

`K` is a function field over `𝔽_q` (S3-Places coordinates), `E ⊆ K_U` a finite subextension inside `K̄`,
`k' = Kc 𝔽_q E` its full constant field. CP4 for `E` lives on `K_U(E) = maxUnram (R_fin(k', E)) E` (inside `Ē`)
and `π₁(E) = Pi1 (R_fin(k', E)) E`; the base lives on `maxUnram (R_fin(𝔽_q, K)) K` (inside `K̄`).
* `uE : K_U(E) ≃+* K_U` with values `ι_E` (`uE_val`);
* `thetaE : π₁(E) →* π₁(U)` (= `pi1Congr ∘ theta ∘ pi1Kc`; equivariance `uE (σ y) = thetaE σ (uE y)` is part 2);
* the tower `O_∞ → R_∞(K) → K_U` and `IsIntegral R_∞(K) x ↔ IsIntegral O_∞ (x : K̄)` (`isIntegral_chartK_iff`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ChartE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-! ### The chart of `K` over `∞` in terms of `O_∞(𝔽_q)` -/

instance towerChartK : IsScalarTower (Oinf Fq) (Rinf Fq K) (maxUnram (Rfin Fq K) K) :=
  IsScalarTower.of_algebraMap_eq fun g => Subtype.ext <| by
    show algebraMap (Oinf Fq) (AlgebraicClosure K) g =
      algebraMap (Rinf Fq K) (AlgebraicClosure K) (algebraMap (Oinf Fq) (Rinf Fq K) g)
    rw [IsScalarTower.algebraMap_apply (Oinf Fq) K (AlgebraicClosure K),
      IsScalarTower.algebraMap_apply (Rinf Fq K) K (AlgebraicClosure K)]
    rfl

end ChartE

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

/-- **Shapiro for `H¹_c`**: `H¹_c(Γ, {I_s}; f_* M) → H¹_c(Γ ∩ H, {J_t}; M)`. -/
def shapiroH1c (hJ : InertiaLift Γ H I J π xT) : H1c (pushRep H σ) Γ I →ₗ[k] H1c σ (geoU Γ H) J :=
  Submodule.mapQ _ _ (shapiroZ1c Γ H σ I J π xT hJ) fun _ hp => resEvc_mem_B1c Γ H σ I J π xT hJ hp

theorem shapiroH1c_mk (hJ : InertiaLift Γ H I J π xT) (p : Z1c (pushRep H σ) Γ I) :
    shapiroH1c Γ H σ I J π xT hJ (H1c.mk (pushRep H σ) Γ I p) =
      H1c.mk σ (geoU Γ H) J (shapiroZ1c Γ H σ I J π xT hJ p) := rfl

/-! ## Injectivity -/

theorem shapiroH1c_injective (hJ : InertiaLift Γ H I J π xT)
    (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ) (hT : DCover Γ H I π xT) :
    Function.Injective (shapiroH1c Γ H σ I J π xT hJ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have hx' : Submodule.Quotient.mk (p := (B1c σ (geoU Γ H) J).comap (Z1c σ (geoU Γ H) J).subtype)
      (shapiroZ1c Γ H σ I J π xT hJ ⟨p, hp⟩) = 0 := hx
  have hB0 := (Submodule.Quotient.mk_eq_zero _).mp hx'
  have hB : resEvc Γ H σ π xT p ∈ B1c σ (geoU Γ H) J := hB0
  obtain ⟨-, m, hm, hm'⟩ := (mem_B1c _ _ _ _).mp hB
  have hz : p.1 ∈ Z1 (pushRep H σ) Γ := ((mem_Z1c _ _ _ p).mp hp).1
  have hφ : EquivOnΓ Γ H σ (fun y => m + ((p.1 y : coindV H.subtype σ) : G → M) 1) := by
    intro h y y' hy
    have hhΓ : (h : G) ∈ Γ := by
      have : (h : G) = y' * (y : G)⁻¹ := by rw [hy]; group
      rw [this]; exact Γ.mul_mem y'.2 (Γ.inv_mem y.2)
    let u : geoU Γ H := ⟨h, Subgroup.mem_subgroupOf.mpr hhΓ⟩
    have hy' : y' = geoToΓ Γ H u * y := Subtype.ext hy
    have key := Z1_coind_apply Γ H σ hz (geoToΓ Γ H u) y 1
    rw [← hy'] at key
    have e1 : ((p.1 (geoToΓ Γ H u) : coindV H.subtype σ) : G → M) 1 = σ h m - m := hm u
    have e2 : ((p.1 y : coindV H.subtype σ) : G → M) (1 * ((geoToΓ Γ H u : Γ) : G)) =
        σ h (((p.1 y : coindV H.subtype σ) : G → M) 1) := by
      rw [one_mul]; exact coind_apply_of_mem _ h
    change m + _ = σ h (m + _)
    rw [key, e1, e2, map_add]; abel
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine (mem_B1c _ _ _ _).mpr ⟨hp, coindOf Γ H σ hcov _ hφ, fun g => coind_ext_Γ Γ H σ hcov fun y => ?_,
    fun s => coind_ext_Γ Γ H σ hcov fun y => ?_⟩
  · show ((p.1 g : coindV H.subtype σ) : G → M) y =
      ((coindOf Γ H σ hcov _ hφ : coindV H.subtype σ) : G → M) ((y : G) * g) -
        ((coindOf Γ H σ hcov _ hφ : coindV H.subtype σ) : G → M) y
    rw [show (y : G) * g = ((y * g : Γ) : G) from rfl]
    simp only [coindOf_apply]
    rw [Z1_coind_apply Γ H σ hz, one_mul]
    abel
  · obtain ⟨t, ht, h, g, hg, hy⟩ := hT s y
    subst ht
    have hb0 : ((p.2 (π t) : coindV H.subtype σ) : G → M) (xT t) -
        ((p.1 (xT t) : coindV H.subtype σ) : G → M) 1 = m := hm' t
    have hm1 : resEv Γ H σ p.1 h = σ (h : H) m - m := hm h
    show ((p.2 (π t) : coindV H.subtype σ) : G → M) y =
      ((coindOf Γ H σ hcov _ hφ : coindV H.subtype σ) : G → M) y
    simp only [coindOf_apply]
    rw [Z1c_coind_bdry Γ H σ I hp (π t) h (xT t) g y hg hy, Z1_coind_dec Γ H σ hz h (xT t) g y hy, hm1, ← hb0]
    simp only [map_add, map_sub]
    abel

/-! ## Surjectivity -/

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

end Homs

section Tri2

end Tri2

section Cone

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) {H G' : Subgroup G}
  (σH : Representation Λ (H.subgroupOf G') Λ)

variable (hΓ : Γ ≤ G') (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
  (hσ : ∀ h, σH h = 1) (a : Gf)

theorem QB_JB : ∀ i, QB π Γ I σH hHΓ hcov hσ a i ∘ₗ JB π Γ I σH hΓ hHΓ hσ a i = LinearMap.id
  | 0 => LinearMap.ext fun f => qB_jB π σH hHΓ hcov hσ hΓ a f
  | 1 => LinearMap.ext fun p => Prod.ext
      (Subtype.ext (funext fun x => qB_jB π σH hHΓ hcov hσ hΓ a ((p.1 : ↥(Γ.subgroupOf G') → NB σH) x)))
      (funext fun s => qB_jB π σH hHΓ hcov hσ hΓ a (p.2 s))
  | 2 => LinearMap.ext fun e => funext fun s => Subtype.ext (funext fun x =>
      qB_jB π σH hHΓ hcov hσ hΓ a ((e s : ↥(Γ.subgroupOf G' ⊓ (I s).subgroupOf G') → NB σH) x))
  | _ + 3 => LinearMap.ext fun _ => rfl

theorem PB_eq_JB_QB :
    ∀ i, PB Λ π Γ I (blk (Γ.map π) a) i = JB π Γ I σH hΓ hHΓ hσ a i ∘ₗ QB π Γ I σH hHΓ hcov hσ a i
  | 0 => LinearMap.ext fun F => (jB_qB π σH hHΓ hcov hσ hΓ a F).symm
  | 1 => LinearMap.ext fun p => Prod.ext
      (Subtype.ext (funext fun x => (jB_qB π σH hHΓ hcov hσ hΓ a ((p.1 : Γ → MonoidAlgebra Λ Gf) x)).symm))
      (funext fun s => (jB_qB π σH hHΓ hcov hσ hΓ a (p.2 s)).symm)
  | 2 => LinearMap.ext fun e => funext fun s => Subtype.ext (funext fun x =>
      (jB_qB π σH hHΓ hcov hσ hΓ a ((e s : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) x)).symm)
  | _ + 3 => LinearMap.ext fun _ => rfl

variable [Γ.Normal]

theorem qB_op (ψ' : G') {γ : Gf} {c0 g : G} (hc0 : c0 ∈ Γ) (hg : g ∈ H) (hψ : (ψ' : G) = c0 * g)
    (hπg : π g = a * γ⁻¹ * a⁻¹) (m : MonoidAlgebra Λ Gf) :
    qB π σH hHΓ hcov hσ a (LinearMap.mulRight Λ (single γ⁻¹⁻¹ (1 : Λ)) (regRep Λ π (ψ' : G) m)) =
      (LinearMap.id : NB σH →ₗ[Λ] NB σH) (σB σH ψ' (qB π σH hHΓ hcov hσ a m)) := by
  rw [inv_inv]
  exact qB_frob π σH hHΓ hcov hσ a ψ' hc0 hg hψ hπg m

end Cone

section Free

end Free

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

end Gen

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)

/-- **L3a**: `frobPC(ψ, t, h)^m = frobPC(ψ^m, t^[m], hpow m)` termwise. -/
theorem frobPC_pow {ψ : G} {t : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ t h) (m : ℕ) (i : ℕ) :
    frobPC Λ π Γ I ψ t h hI i ^ m =
      frobPC Λ π Γ I (ψ ^ m) t^[m] (hpow Γ ψ t h m) (bdryCompat_pow Γ I hI m) i := by
  induction m with
  | zero => rw [pow_zero, frobPC_pow_zero π Γ I hI i]; rfl
  | succ m ih =>
    rw [pow_succ' (frobPC Λ π Γ I ψ t h hI i) m, ih, Module.End.mul_eq_comp, frobPC_comp π Γ I hI]
    exact frobPC_congr π Γ I (pow_succ' ψ m).symm rfl rfl _ _ i

end Model

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AmbSub =====
section

/-!
# S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`

The cone Shapiro isomorphism `shapiroH1cEquiv` needs `G = H·Γ`. For a cover `E` whose constant field is `𝔽_{q^d}`
this holds only inside the ambient subgroup `G' = H·Γ` (the degree-divisible-by-`d` part of `G`). Here every piece
of Shapiro data for `(G, Γ, H, I, J, π, x)` is moved to `(G', Γ ∩ G', H ∩ G', I ∩ G', J, π, x)` (all by definitional
unfolding: the coercions are literal), and `Γ ∩ H` computed inside `G'` is identified with `Γ ∩ H` by `eGeoT`.

* `inertiaLift_sub`, `dCover_sub`, `dDisj_sub`, `cosetReps_sub`, `hcov_sub` (`hcov'_of_le_sup`), `isOpen_sub`,
  `bdryCompat_sub`, `bdryCompat_geo_sub`, `frobMatch_sub`;
* `eGeoT : (Γ ∩ G') ∩ (H ∩ G') ≃ₜ* Γ ∩ H`, `EH : H ∩ G' ≃* H`, `intw_sub`, `intwI_sub`, `trace_geo_sub`;
* **`trace_shapiro_sub`**: `Tr(F^m | H¹_c(G'; Ind_H^{G'} σ)) = Tr(F^m | H¹_c(Γ ∩ H; σ))` for `G' = H·Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation CupDuality

section AmbSub

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module k M] {Γ H G' : Subgroup G} {S T : Type} {J : T → Subgroup H}

/-! ## Shapiro data inside `G'` -/

section Top

variable [IsTopologicalGroup G]

variable [Γ.Normal]

/-- Traces of Frobenius on `H¹_c(Γ ∩ H)` computed inside `G'` and inside `G` agree. -/
theorem trace_geo_sub (σ : Representation k H M) (hH : H ≤ G') (ψ : H) (τ' : T → T) (h' : T → geoU Γ H)
    (hI' : BdryCompat (geoU Γ H) J ψ τ' h') (m : ℕ) :
    LinearMap.trace k _ (frobH1c (σ.comp (downH H G')) (geoU (geoU Γ G') (H.subgroupOf G'))
        (fun t => (J t).comap (downH H G')) (upH hH ψ) τ' (fun t => upGeo hH (h' t))
        (bdryCompat_geo_sub hH ψ τ' h' hI') ^ m) =
      LinearMap.trace k _ (frobH1c σ (geoU Γ H) J ψ τ' h' hI' ^ m) :=
  have hψ : EH hH (upH hH ψ) = ψ := rfl
  have hh : (fun s => eGeoT Γ hH (upGeo hH (h' s))) = h' := rfl
  have hI₂ : BdryCompat (geoU Γ H) J (EH hH (upH hH ψ)) τ' (fun s => eGeoT Γ hH (upGeo hH (h' s))) := by
    rw [hψ, hh]
    exact hI'
  have key : ∀ x, h1cTr (intw_sub Γ σ hH) (intwI_sub Γ J hH) (frobH1c (σ.comp (downH H G'))
      (geoU (geoU Γ G') (H.subgroupOf G')) (fun t => (J t).comap (downH H G')) (upH hH ψ) τ'
      (fun t => upGeo hH (h' t)) (bdryCompat_geo_sub hH ψ τ' h' hI') x) =
      frobH1c σ (geoU Γ H) J ψ τ' h' hI' (h1cTr (intw_sub Γ σ hH) (intwI_sub Γ J hH) x) := fun x => by
    rw [h1cTr_frob (intw_sub Γ σ hH) (intwI_sub Γ J hH) (EH hH) (eGeoT_EH Γ hH) (upH hH ψ) rfl τ'
      (fun t => upGeo hH (h' t)) (bdryCompat_geo_sub hH ψ τ' h' hI') hI₂ x]
    exact congrFun (congrArg DFunLike.coe (frobH1c_congr σ (geoU Γ H) J hψ rfl hh hI₂ hI')) _
  trace_pow_eq_of_comm (h1cTr (intw_sub Γ σ hH) (intwI_sub Γ J hH)) _ _ key m

end Top

end AmbSub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H1Les =====
section

/-!
# S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free

* `free_finite_of_les`: in an exact `0 → H₀ → B → C → P → 0` with `B` finite, `B / H₀` free and `P` finite free,
  `C` is finite free (`C ≅ B / H₀ × P`: the sequence splits since `P` is projective).
* `free_H1c_triv`: `H¹_c(Γ, {I_s}; Λ)` is finite free when `H¹_par` is (`0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0`).
* `free_curveH1c`: for a curve `U/𝔽_q` with full constant field, `H¹_c(Ū, ℤ/l^n)` is finite free (CP4a's
  `free_curveH1par` with Core B discharged by `CoreB.coreBHyp_proved`, as in `CP4.lefschetz_point_count`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover CP4a

section Les

end Les

section Pair

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)

/-- **Constant coefficients**: `H¹_c` is finite free when `H¹_par` is. -/
theorem free_H1c_triv [Fintype S] [DecidableEq S] [Nonempty S]
    (hP : Module.Free k (H1par (Representation.trivial k G k) Γ I) ∧
      Module.Finite k (H1par (Representation.trivial k G k) Γ I)) :
    Module.Free k (H1c (Representation.trivial k G k) Γ I) ∧
      Module.Finite k (H1c (Representation.trivial k G k) Γ I) :=
  free_finite_of_les (h0ToBdry (Representation.trivial k G k) Γ I) (bdryToH1c (Representation.trivial k G k) Γ I)
    (h1cToH1par (k := k) Γ I) (exact_h0ToBdry_bdryToH1c (Representation.trivial k G k) Γ I)
    (exact_codRestrict _ _ _ _ (exact_bdryToH1c_h1cToH1 (Representation.trivial k G k) Γ I))
    (surjective_codRestrict _ _ _ (range_h1cToH1 (Representation.trivial k G k) Γ I))
    (Module.Finite.equiv (bdryTrivEquiv Γ I).symm)
    (Module.Free.of_equiv (constQuotEquiv (Representation.trivial k G k) Γ I (Classical.arbitrary S)
      (fun _ => rfl)).symm) hP

end Pair

section Curve

end Curve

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

variable [Finite Λ] [Fintype Gf] {ϖ : Λ} (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' ϖ = 0) (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = ϖ * s) {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hπ : IsOpen (π.ker : Set G))

/-- `Λ' ⊗ P¹_Λ ≃ P¹_Λ'`. -/
def pcRed1 : Λ' ⊗[Λ] (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) ≃ₗ[Λ'] Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf) :=
  redEquiv ϖ hsurj ht (red1 Λ Λ' π Γ) (red1_surjective π Γ hsurj hΛ hall hπ) (red1_ker π Γ hk hΛ hall hπ)

end Red

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Seq =====
section

/-!
# S4-GOS-B, part Seq: the twisted Frobenius trace sequence of the perfect complex

`pcSeq Λ π Γ I ψ t h hI g m = Σ_{i<3} (-1)^i Tr(ρPC_i(g⁻¹) ∘ F_i^m)` (`F = frobPC`).

* `prodMap_pow'`; `pcSeq_eq_trace`: `pcSeq` is one trace on `PC₀ × (PC₁ × PC₂)`;
* **`pcSeq_rec`**: a monic linear recurrence of order `finrank (PC₀ × (PC₁ × PC₂))` (Cayley–Hamilton);
* **`pcSeq_periodic`**: `pcSeq` is periodic in `m` when `Λ` is finite and every `F_i` is injective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open PerfectCx CurveCoh

section PC

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)
  (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

variable (Λ) in
/-- The twisted alternating Frobenius trace sequence of `PC`. -/
def pcSeq (g : Gf) (m : ℕ) : Λ :=
  ∑ i ∈ Finset.range 3, (-1 : Λ) ^ i *
    LinearMap.trace Λ (PC Λ π Γ I i) (ρPC Λ π Γ I i g⁻¹ ∘ₗ frobPC Λ π Γ I ψ t h hI i ^ m)

theorem pcSeq_eq_trace [∀ i, Module.Free Λ (PC Λ π Γ I i)] [∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    (g : Gf) (m : ℕ) :
    pcSeq Λ π Γ I ψ t h hI g m = LinearMap.trace Λ (PC Λ π Γ I 0 × (PC Λ π Γ I 1 × PC Λ π Γ I 2))
      ((ρPC Λ π Γ I 0 g⁻¹).prodMap ((-ρPC Λ π Γ I 1 g⁻¹).prodMap (ρPC Λ π Γ I 2 g⁻¹)) *
        ((frobPC Λ π Γ I ψ t h hI 0).prodMap
          ((frobPC Λ π Γ I ψ t h hI 1).prodMap (frobPC Λ π Γ I ψ t h hI 2))) ^ m) := by
  rw [prodMap_pow', prodMap_pow', LinearMap.prodMap_mul, LinearMap.prodMap_mul, LinearMap.trace_prodMap',
    LinearMap.trace_prodMap', pcSeq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mul, neg_mul,
    map_neg, Module.End.mul_eq_comp, even_two, Even.neg_pow, one_pow]
  ring

end PC

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Tow =====
section

/-!
# S4-GOS-B, part Tow: the global character `Φ` and the tower identity

For `IsGaloisGroup G K L` (function fields over `Fq`, all finite places of `L` unramified over `K`):
`χ_c(F) = 2 ℓ_F(0) - 2 g_F - Σ_{R | ∞} deg R` (`chiC`), the global character
`Φ(1) = χ_c(L)`, `Φ(σ) = Σ_{Q | ∞, σ ∈ I_Q} deg Q (i_Q(σ) - 1)` (`Phi`), and the identity
**`Σ_{σ ∈ G} Φ(σ) = |G| χ_c(K)`** (`sum_Phi_eq`), from Riemann-Hurwitz and Hilbert's different formula.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Rfin Rinf Oinf)
open RamanujanPetersson.RR

section Chi

end Chi

section Tow

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

theorem card_filter_erase_inertia (Q : HeightOneSpectrum (Rinf Fq L)) :
    letI := actRinf Fq K L G
    ((((Finset.univ.erase (1 : G)).filter (· ∈ Q.asIdeal.inertia G)).card : ℕ) : ℤ) =
      (Nat.card (Q.asIdeal.inertia G) : ℤ) - 1 := by
  letI := actRinf Fq K L G
  have h1 : (1 : G) ∈ Finset.univ.filter (· ∈ Q.asIdeal.inertia G) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem _⟩
  have hc : Nat.card (Q.asIdeal.inertia G) = (Finset.univ.filter (· ∈ Q.asIdeal.inertia G)).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)
  rw [Finset.filter_erase, Finset.card_erase_of_mem h1, hc, Nat.cast_sub (Finset.card_pos.2 ⟨1, h1⟩), Nat.cast_one]

end Tow

end RamanujanPetersson.GOS

end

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

open RamanujanPetersson.Places (Rfin Rinf Oinf)

section TowH

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]

variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G (RatFunc Fq) L]
variable (H : Subgroup G)

theorem inertia_subgroup_iff (h : H) (Q : HeightOneSpectrum (Rinf Fq L)) :
    (letI := actRinf Fq (fixF Fq L G H) L H; h ∈ Q.asIdeal.inertia H) ↔
      (letI := actRinf Fq (RatFunc Fq) L G; (h : G) ∈ Q.asIdeal.inertia G) :=
  Iff.rfl

end TowH

end RamanujanPetersson.GOS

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

theorem alpha_awayDehom' (z : Away (homogeneousSubmodule (Fin 2) K) (X 1)) :
    algebraMap (Polynomial K) (Lx K) (awayDehom' z) =
      gammaA1 K (awayMap _ (P1.X_mem K 0) (mul_comm (X 0) (X 1) : x01 K = X 1 * X 0) z) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (P1.X_mem K 1) z
  rw [awayDehom'_mk, awayMap_mk]
  symm
  apply gammaA1_mk
  rw [map_mul, map_pow, dehom'_X0, map_mul, map_pow, mul_comm]

theorem beta_awayDehom (z : Away (homogeneousSubmodule (Fin 2) K) (X 0)) :
    betaA1 K (awayDehom z) = gammaA1 K (awayMap _ (P1.X_mem K 1) (rfl : x01 K = X 0 * X 1) z) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (P1.X_mem K 0) z
  rw [awayDehom_mk, awayMap_mk]
  symm
  apply gammaA1_mk
  rw [map_mul, map_pow, dehom'_X1, one_pow, mul_one]
  refine dehom'_eq K ?_
  have h := (mem_homogeneousSubmodule _ _).1 ha
  rwa [smul_eq_mul, mul_one] at h

end ChA

end RamanujanPetersson.EtPi1Geo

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

/-- `𝔽_q[u] → R_∞`, `u ↦ 1/T`. -/
def phiR : Fq[X] →+* Rinf Fq (RatFunc Fq) := (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq))).comp (evO Fq)

theorem coe_phiR (s : Fq[X]) : ((phiR Fq s : Rinf Fq (RatFunc Fq)) : RatFunc Fq) = evI Fq s := coe_evO Fq s

theorem phiR_injective : Function.Injective (phiR Fq) := fun a b h =>
  evI_injective Fq (by rw [← coe_phiR, ← coe_phiR, h])

theorem hsurj_phiR (a : Rinf Fq (RatFunc Fq)) : ∃ s ∈ M0 Fq, ∃ x : Fq[X], phiR Fq s * a = phiR Fq x := by
  obtain ⟨s, n, hs, h⟩ := exists_den_Oinf Fq (a : RatFunc Fq) (mem_Oinf_of_rinf Fq a)
  refine ⟨s, hs, n, Subtype.ext ?_⟩
  show (phiR Fq s : RatFunc Fq) * a = phiR Fq n
  rw [coe_phiR, coe_phiR, mul_comm]
  exact h

theorem coe_algebraMap_phiR (s : Fq[X]) :
    ((algebraMap (Rinf Fq (RatFunc Fq)) (maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (phiR Fq s) :
      maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) : AlgebraicClosure (RatFunc Fq)) =
      algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) (evI Fq s) := by
  rw [← coe_phiR]
  rfl

end RamanujanPetersson.EtPi1Geo

end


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

theorem iotaK_phiFK (c : FK) : iotaK F FK (phiFK F FK c) = algebraMap FK (AlgebraicClosure FK) c := by
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  exact (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).commutes c

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Lift =====
section

/-!
# S4-GOS-B, part Lift: an `l`-independent integer lift of the character of the perfect complex

`chiPC Λ … g = Σ_{i<3} (-1)^i Tr(ρPC_i g)`.
* `pcSeq_zero`: `pcSeq … g 0 = chiPC … g⁻¹`.
* `exists_rec_ptSeq`: the counts `ptSeq g` satisfy a nonzero integer recurrence from position `1` (Hankel argument
  `exists_rec_of_mod_pow` at one prime `l₀ ∤ q`, orders fixed by `finrank_lev`, recurrences by `pcSeq_rec`).
* `exists_mul_chi_eq`: `a · chi^{l,n}(g⁻¹) = u` with `a ≠ 0`, `u` integers independent of `l ∤ q`, `n > 0`
  (periodicity `pcSeq_periodic` + `mul_zero_eq_of_periodic`).
* **`exists_int_lift`**: `∃ b₀ ≠ 0, ∃ r : Gf → ℤ, ∀ l ∤ q prime, n > 0, g: r g = b₀ · chi^{l,n}(g)` in `ℤ/l^n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Chi

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

variable (Λ) in
/-- The character of the perfect complex: `Σ_{i<3} (-1)^i Tr(ρPC_i g)`. -/
def chiPC (g : Gf) : Λ :=
  ∑ i ∈ Finset.range 3, (-1 : Λ) ^ i * LinearMap.trace Λ (PC Λ π Γ I i) (ρPC Λ π Γ I i g)

end Chi

section Lift

end Lift

end

end RamanujanPetersson.GOS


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

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem isProj_tprod {ρ : Representation R G V} {τ : Representation R G M} (hρ : IsProj ρ) :
    IsProj (ρ.tprod τ) := by
  obtain ⟨E, hE⟩ := hρ
  refine ⟨TensorProduct.map E LinearMap.id, ?_⟩
  unfold IsHigman
  rw [← sum_tw_eq_id (τ := τ) hE]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun h => by simp only [Equiv.inv_apply, inv_inv])

end Gen

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_HSR2 =====
section

/-!
# S4-GOS-C, part HSR2: coinvariants of a lift

For `Λ → Λ'` onto with kernel `t Λ` and a lift `f : X → Y'` (onto, kernel in `t • X`, equivariant) of a
`Λ'`-representation `σ'` by a projective `Λ`-representation `ρ` on a free finite module (`Λ` local):
**`finrank_coinv_lift`**: `finrank Λ' (Coinvariants σ') = finrank Λ (Coinvariants ρ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings Representation

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {G : Type} [Group G]
  {X Y' : Type} [AddCommGroup X] [Module Λ X] [AddCommGroup Y'] [Module Λ' Y'] [Module Λ Y']
  [IsScalarTower Λ Λ' Y']

/-- **Coinvariants of a lift**: equal ranks at both levels. -/
theorem finrank_coinv_lift [Fintype G] [IsLocalRing Λ] [Nontrivial Λ'] [Module.Free Λ X] [Module.Finite Λ X]
    (t : Λ) (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' t = 0)
    {ρ : Representation Λ G X} (hρ : IsProj ρ) {σ' : Representation Λ' G Y'} {f : X →ₗ[Λ] Y'}
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → ∃ y, x = t • y) (hfρ : ∀ g x, f (ρ g x) = σ' g (f x)) :
    Module.finrank Λ' (Coinvariants σ') = Module.finrank Λ (Coinvariants ρ) := by
  obtain ⟨hfree, hfin⟩ := coinv_free_finite_of_proj hρ
  let K : Submodule Λ' Y' := Coinvariants.ker σ'
  have hinv : ∀ g : G, (K.mkQ.restrictScalars Λ ∘ₗ f) ∘ₗ ρ g = K.mkQ.restrictScalars Λ ∘ₗ f :=
    fun g => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply, hfρ]
      exact (Submodule.Quotient.eq K).mpr (Coinvariants.sub_mem_ker g (f x))
  let F : Coinvariants ρ →ₗ[Λ] Y' ⧸ K := Coinvariants.lift ρ (K.mkQ.restrictScalars Λ ∘ₗ f) hinv
  have hF : ∀ x, F (Coinvariants.mk ρ x) = Submodule.Quotient.mk (f x) := fun x =>
    Coinvariants.lift_mk ρ _ hinv x
  have hFs : Function.Surjective F := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Coinvariants.mk ρ x, hF x⟩
  have hFk : ∀ z, F z = 0 → ∃ w, z = t • w := fun z hz => by
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective ρ z
    rw [hF, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨x0, hx0, hfx0⟩ := exists_ker_lift hsurj hf hfρ hz
    obtain ⟨y, hy⟩ := hk (x - x0) (by rw [map_sub, hfx0, sub_self])
    refine ⟨Coinvariants.mk ρ y, ?_⟩
    have h0 : Coinvariants.mk ρ x0 = 0 := (Coinvariants.mk_eq_zero ρ).mpr hx0
    rw [← map_smul, ← hy, map_sub, h0, sub_zero]
  let e := PerfectCx.redEquiv t hsurj ht F hFs hFk
  show Module.finrank Λ' (Y' ⧸ K) = _
  rw [← e.finrank_eq, Module.finrank_baseChange]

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

variable {Fq k F ι1 ι2 : Type*} [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Field F] [Algebra Fq k]
  [Algebra k F] [Algebra Fq F] [IsScalarTower Fq k F] (d1 : Data Fq F ι1) (d2 : Data k F ι2) (e : ι2 ≃ ι1)
  (hv : ∀ i, d1.v (e i) = d2.v i)

include hv in
theorem ell_scl (D : ι1 →₀ ℤ) :
    d1.ell D = Module.finrank Fq k * d2.ell (D.equivMapDomain e.symm) := by
  have hsub : (d2.LD (D.equivMapDomain e.symm)).restrictScalars Fq = d1.LD D := by
    ext f
    rw [Submodule.restrictScalars_mem]
    exact (LD_scl d1 d2 e hv D f).symm
  rw [Data.ell, Data.ell, ← hsub, Module.finrank_mul_finrank Fq k]
  exact ((Submodule.restrictScalarsEquiv Fq k F (d2.LD (D.equivMapDomain e.symm))).restrictScalars Fq).finrank_eq

end Scl

end RamanujanPetersson.GOS


end


