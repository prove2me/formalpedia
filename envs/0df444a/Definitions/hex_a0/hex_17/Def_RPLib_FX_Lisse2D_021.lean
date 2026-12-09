-- Prove2me | Definitions.hex_a0.hex_17.Def_RPLib_FX_Lisse2D_021
-- name    : RPLib_FX_Lisse2D_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:57:31.212036+00:00
-- url     : https://prove2.me/theorems/a017c2f1-fe91-563b-8275-37422f9c1c84
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 021
-- statement:
--   File 021 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
--   * `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_CoreA_Tate`: S4-CoreA part S2b: the Tate module coordinates and the matrix of an endomorphism
--   * `S4.Def_RP_CoreA_Det`: S4-CoreA part S3: kernels of endomorphisms of the divisible group through the Tate matrix
--   * `S4.Def_RP_CoreA_Grow`: S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`
--   * `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
--   * `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_JacComplete_Sep`: The Jacobian (unit S4-JacComplete), part `Sep` (tools for separating elements; Mathlib only)
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
--   * `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
--   * `S4.Def_RP_IsogDegA_Fib3`: S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
--   * `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
--   * `S4.Def_RP_JacSymA_C`: S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacSymB_Poly`: S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`
--   * `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
--   * `S4.Def_RP_JacLaw_LinAlg`: S4-JacLaw, file O3: linear algebra for the negation step
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
--   * `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
--   * `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
--   * `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
--   * `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
--   * `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
--   * `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
--   * `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_JacDivisors_J`: S4-JacDivisors J (O12b: algebraic Hartogs at points with factorial stalks)
--   * `S4.Def_RP_JacDivisors_M`: S4-JacDivisors M (O14, step E1: rational maps into proper targets are defined in codimension one)
--   * `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
--   * `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
--   * `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
--   * `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
--   * `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
--   * `S4.Def_RP_IntersectA`: S4-IntersectA: intersection numbers at generic translates (L31-L32)
--   * `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
--   * `S4.Def_RP_IntersectB_Pen7`: S4-IntersectB, file Pen7: generic translates of a small configuration do not meet (L34, B4)
--   * `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
--   * `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
--   * `S4.Def_RP_IsogDegA_Mult`: S4-IsogDegA, file Mult: the degree is multiplicative (O4)
--   * `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Deg`: S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor
--   * `S4.Def_RP_JacSymB_Coord`: S4-JacSymB, file D: a coordinate that is étale at finitely many points
--   * `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
--   * `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
--   * `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
--   * `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
--   * `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
--   * `S4.Def_RP_Swan_LocQb`: S4-Swan (K2), part 9: the quotient formula `v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)`
--   * `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
--   * `S4.Def_RP_Cone_ResRad`: S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions
--   * `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
--   * `S4.Def_RP_GOS_C_MASCH`: S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order
--   * `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
--   * `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_ConeMapG`: S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients
--   * `S4.Def_RP_Lefschetz_BlockCone1`: S4-Lefschetz, L3e1a: the block decomposition of the perfect complex
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
--   * `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_Lefschetz_ZFin1`: S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part
--   * `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
--   * `S4.Def_RP_GOS_B_Lvl`: S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)
--   * `S4.Def_RP_GOS_B_Fer`: S4-GOS-B, part Fer: Fermat congruence for characters over `𝔽_l`
--   * `S4.Def_RP_GOS_C_TLIFT`: S4-GOS-C, part TLIFT: reductions, `1 ⊗ q = 0`, and tensor products of lifts
--   * `S4.Def_RP_GOS_C_B1c`: S4-GOS-C, part B1c: characters of projective modules vanish on `l`-singular elements
--   * `S4.Def_RP_EtPi1Geo_HConj`: S4-EtPi1Geo, part (2): reindexing `H¹_c` by conjugating the inertia family
--   * `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0b.hex_71.Def_RPLib_FX_Lisse2D_020

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 021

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
* `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_B1`: S4-PicDescent, part B1: coordinates for the constant field extension `L(x) / Fq(x)`
* `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_CoreA_Tate`: S4-CoreA part S2b: the Tate module coordinates and the matrix of an endomorphism
* `S4.Def_RP_CoreA_Det`: S4-CoreA part S3: kernels of endomorphisms of the divisible group through the Tate matrix
* `S4.Def_RP_CoreA_Grow`: S4-CoreA part S4: growth of `det (1 - X ^ (l ^ j))` for `X ≡ 1 mod l ^ 2`
* `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
* `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_JacComplete_Sep`: The Jacobian (unit S4-JacComplete), part `Sep` (tools for separating elements; Mathlib only)
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
* `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
* `S4.Def_RP_IsogDegA_Fib3`: S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
* `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
* `S4.Def_RP_JacSymA_C`: S4-JacSymA, file C: points of the chart are effective divisors (L8, divisor form)
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacSymB_Poly`: S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`
* `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
* `S4.Def_RP_JacLaw_LinAlg`: S4-JacLaw, file O3: linear algebra for the negation step
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
* `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
* `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
* `S4.Def_RP_JacSymB_Chart`: S4-JacSymB, file F1: the affine charts of a curve (L12)
* `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
* `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
* `S4.Def_RP_JacFrob_Setup`: S4-JacFrob, part Setup: the geometric function field `F-bar = F · k-bar` inside `Ω`
* `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_JacDivisors_J`: S4-JacDivisors J (O12b: algebraic Hartogs at points with factorial stalks)
* `S4.Def_RP_JacDivisors_M`: S4-JacDivisors M (O14, step E1: rational maps into proper targets are defined in codimension one)
* `S4.Def_RP_ThetaCube_Det`: S4-ThetaCube, file Det (D-B2, part 1): determinants of pulled-back rational functions
* `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
* `S4.Def_RP_IntersectA_Gen`: S4-IntersectA, file Gen: translates in general position (L31 existence)
* `S4.Def_RP_IntersectA_PwInst`: S4-IntersectA, file PwInst: the parameter space `A^n` and the family over it
* `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
* `S4.Def_RP_IntersectA`: S4-IntersectA: intersection numbers at generic translates (L31-L32)
* `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
* `S4.Def_RP_IntersectB_Pen7`: S4-IntersectB, file Pen7: generic translates of a small configuration do not meet (L34, B4)
* `S4.Def_RP_IsogDegA_QF`: S4-IsogDegA, file QF: a dominant endomorphism of a proper group variety is finite (O3)
* `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
* `S4.Def_RP_IsogDegA_Mult`: S4-IsogDegA, file Mult: the degree is multiplicative (O4)
* `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Deg`: S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor
* `S4.Def_RP_JacSymB_Coord`: S4-JacSymB, file D: a coordinate that is étale at finitely many points
* `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
* `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
* `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
* `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
* `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
* `S4.Def_RP_Swan_LocQb`: S4-Swan (K2), part 9: the quotient formula `v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)`
* `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
* `S4.Def_RP_Cone_ResRad`: S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions
* `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
* `S4.Def_RP_GOS_C_MASCH`: S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order
* `S4.Def_RP_Swan_GlobP`: S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level
* `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_ConeMapG`: S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients
* `S4.Def_RP_Lefschetz_BlockCone1`: S4-Lefschetz, L3e1a: the block decomposition of the perfect complex
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
* `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_Lefschetz_ZFin1`: S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part
* `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
* `S4.Def_RP_GOS_B_Lvl`: S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)
* `S4.Def_RP_GOS_B_Fer`: S4-GOS-B, part Fer: Fermat congruence for characters over `𝔽_l`
* `S4.Def_RP_GOS_C_TLIFT`: S4-GOS-C, part TLIFT: reductions, `1 ⊗ q = 0`, and tensor products of lifts
* `S4.Def_RP_GOS_C_B1c`: S4-GOS-C, part B1c: characters of projective modules vanish on `l`-singular elements
* `S4.Def_RP_EtPi1Geo_HConj`: S4-EtPi1Geo, part (2): reindexing `H¹_c` by conjugating the inertia family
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

instance : Algebra Fq (Oinf Fq) :=
  RingHom.toAlgebra ((algebraMap Fq (RatFunc Fq)).codRestrict (Oinf Fq) (algebraMap_mem_Oinf Fq))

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

/-! ## The maps of the exact sequence `0 → H⁰ → ⊕_s M^{I_s} → H¹_c → H¹_par → 0` -/

/-- Exactness at the right end: the image of `H¹_c → H¹` is `H¹_par`. -/
theorem range_h1cToH1 : LinearMap.range (h1cToH1 ρ Γ I) = H1par ρ Γ I := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ y
    refine ⟨z1cToZ1 ρ Γ I p, ⟨p.2.1, fun s => ⟨p.1.2 s, fun g hg => p.2.2 s g hg⟩⟩, rfl⟩
  · rintro ⟨c, ⟨hcZ, hc⟩, rfl⟩
    choose b hb using hc
    refine ⟨H1c.mk ρ Γ I ⟨((c : Γ → M), b), hcZ, fun s g hg => hb s g hg⟩, rfl⟩

/-! ## Frobenius operators -/

section Frob

variable [IsTopologicalGroup G] [hΓ : Γ.Normal]

variable {S : Type} (I : S → Subgroup G)

theorem twistc_mem_B1c (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h)
    {p : (Γ → M) × (S → M)} (hp : p ∈ B1c ρ Γ I) : twistc ρ Γ ψ τ h p ∈ B1c ρ Γ I := by
  obtain ⟨hpZ, m, hm1, hm2⟩ := hp
  refine ⟨twistc_mem_Z1c ρ Γ I ψ τ h hI hpZ, ρ ψ m, fun g => ?_, fun s => ?_⟩
  · rw [twistc_fst, twist_apply, hm1, map_sub, rho_conj]
  · rw [twistc_snd, hm2, hm1]
    simp

/-! ### Frobenius commutes with the exact sequence -/

theorem frobBdry_h0ToBdry (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h) (m : H0 ρ Γ) :
    frobBdry ρ Γ I ψ τ h hI (h0ToBdry ρ Γ I m) = h0ToBdry ρ Γ I (frobH0 ρ Γ ψ m) := by
  ext s
  show ρ ψ (ρ (h s) m.1) = ρ ψ m.1
  rw [(mem_H0 ρ Γ _).1 m.2]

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

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] {N : ℕ} [NeZero N]
  {Γ : Subgroup (E ≃ₐ[K] E)} [hΓ : Γ.Normal] {ζ : E} (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ)

/-- Frobenius on Kummer classes: if `ψ ζ = ζ ^ w'` and `w w' = 1` then `T_ψ [kchar α] = w • [kchar (ψ α)]`. -/
theorem frobH1_kclass (ψ : E ≃ₐ[K] E) {w w' : ZMod N} (hψ : ψ ζ = epow ζ w') (hww : w * w' = 1)
    {α : Eˣ} (hα : α ∈ rad Γ N) :
    frobH1 (triv K E N) Γ ψ (kclass hζ hζΓ hα) = w • kclass hζ hζΓ (rad_map ψ hα) := by
  rw [kclass, kclass, frobH1_mk, ← map_smul]
  congr 1
  apply Subtype.ext
  funext σ
  show (triv K E N) ψ (kchar hζ α (conjΓ Γ ψ σ)) = w * kchar hζ (Units.map (ψ : E →* E) α) σ
  rw [Representation.trivial_apply, kchar_conj hζ ψ (conj_mem_of_normal ψ) hψ hα (rad_map ψ hα) σ, ← mul_assoc,
    hww, one_mul]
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

/-- The stabilizer of one element of `K_U`. -/
def fixElt (x : maxUnram A K) : Subgroup (Pi1 A K) where
  carrier := {σ | σ x = x}
  one_mem' := rfl
  mul_mem' := fun {σ τ} (hσ : σ x = x) (hτ : τ x = x) => show σ (τ x) = x by rw [hτ, hσ]
  inv_mem' := fun {σ} (hσ : σ x = x) => show σ.symm x = x by rw [AlgEquiv.symm_apply_eq, hσ]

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

theorem degD_mono {D E : ι →₀ ℤ} (h : D ≤ E) : d.degD D ≤ d.degD E := by
  have := d.degD_nonneg (sub_nonneg.2 h)
  rw [degD_sub] at this; linarith

/-! #### Balls, adeles and Riemann-Roch spaces -/

@[simp] theorem mem_ball {i : ι} {n : ℤ} {f : F} : f ∈ d.ball i n ↔ d.v i f ≤ exp n := Iff.rfl

/-- The space `A(D)` of repartitions `α` with `v_i (α i) ≤ exp (D i)` for all `i`. -/
def AD (D : ι →₀ ℤ) : Submodule Fq (ι → F) := Submodule.pi Set.univ fun i => d.ball i (D i)

/-- The adeles (repartitions): `α : ι → F` with `v_i (α i) ≤ 1` for almost all `i`. -/
def adeles : Submodule Fq (ι → F) where
  carrier := {α | {i | 1 < d.v i (α i)}.Finite}
  add_mem' {a b} ha hb := (ha.union hb).subset fun i hi => by
    simp only [Set.mem_setOf_eq, Pi.add_apply] at hi
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at h
    exact absurd (((d.v i).map_add _ _).trans (max_le h.1 h.2)) (not_le.2 hi)
  zero_mem' := by simp
  smul_mem' c a ha := by
    by_cases hc : c = 0
    · simp [hc]
    · refine ha.subset fun i hi => ?_
      simp only [Set.mem_setOf_eq, Pi.smul_apply] at hi ⊢
      rwa [d.v_smul i hc] at hi

@[simp] theorem const_apply (f : F) (i : ι) : d.const f i = f := rfl

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

end Data

end RamanujanPetersson.RR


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

/-- Rational functions integral over the constants are constants. -/
theorem ratFunc_eq_of_isIntegral {r : RatFunc Fq} (h : IsIntegral Fq r) :
    ∃ a : Fq, algebraMap Fq (RatFunc Fq) a = r := by
  have h2 : IsIntegral Fq[X] r := h.tower_top
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  have h3 : IsIntegral Fq p := by
    rw [← hp] at h
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom Fq Fq[X] (RatFunc Fq))
      (IsFractionRing.injective Fq[X] (RatFunc Fq))).mp h
  refine ⟨p.coeff 0, ?_⟩
  rw [← hp, IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq), Polynomial.algebraMap_eq,
    ← eq_C_of_isIntegral h3]

end Generic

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

instance : FunctionField Fq (GalE0 Fq F) := inferInstanceAs (FiniteDimensional (RatFunc Fq) (GalE0 Fq F))

/-- `X ^ (q ^ (n+1)) - X` over `K`. -/
noncomputable abbrev frobPoly (n : ℕ) : (RatFunc Fq)[X] := X ^ (Fintype.card Fq ^ (n + 1)) - X

/-- The Galois closure with constants `F_{q^(n+1)}` adjoined. -/
abbrev GalE (n : ℕ) : Type _ :=
  SplittingField ((frobPoly Fq n).map (algebraMap (RatFunc Fq) (GalE0 Fq F)))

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

/-- **(b)** along an arithmetic progression `m = d * N + r`: the conclusion concerns the
grouped coefficients `∑_{w ∈ s, w ^ d = z ^ d} c w * w ^ r` (the ungrouped statement is false). -/
theorem norm_le_of_expSum_isBigO_ap (s : Finset ℂ) (c : ℂ → ℂ) {R : ℝ} (hR : 0 ≤ R) {d : ℕ}
    (hd : 0 < d) (r : ℕ)
    (h : (fun N : ℕ => ∑ z ∈ s, c z * z ^ (d * N + r)) =O[atTop] (fun N : ℕ => R ^ (d * N))) :
    ∀ z ∈ s, (∑ w ∈ s with w ^ d = z ^ d, c w * w ^ r) ≠ 0 → ‖z‖ ≤ R := by
  intro z₀ hz₀ hC
  have h' : (fun N : ℕ => ∑ v ∈ s.image (· ^ d), (∑ w ∈ s with w ^ d = v, c w * w ^ r) * v ^ N)
      =O[atTop] (fun N : ℕ => (R ^ d) ^ N) :=
    (h.congr_left fun N => expSum_ap_eq s c d r N).congr_right fun N => pow_mul R d N
  have := norm_le_of_expSum_isBigO (s.image (· ^ d))
    (fun v => ∑ w ∈ s with w ^ d = v, c w * w ^ r) (pow_nonneg hR d) h' (z₀ ^ d)
    (Finset.mem_image_of_mem _ hz₀) hC
  rw [norm_pow] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR hd.ne').1 this

/-! ### (d) Sign forms -/

/-! ### (c) Multisets and integer multiplicities -/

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

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {ι : Type*} [Fintype ι]

theorem ratMap_mem_Oinf {g : RatFunc Fq} (hg : g ∈ Oinf Fq) : ratMap Fq L g ∈ Oinf L := by
  by_cases h0 : g = 0
  · rw [h0, map_zero]; exact zero_mem _
  have hdeg : g.intDegree ≤ 0 := (mem_Oinf_iff' Fq h0).mp hg
  have e := RatFunc.num_div_denom g
  rw [← e, ratMap_div]
  apply mem_Oinf_div ((Polynomial.map_ne_zero_iff (algebraMap Fq L).injective).mpr (RatFunc.denom_ne_zero g))
  rw [natDegree_map, natDegree_map]
  unfold RatFunc.intDegree at hdeg
  omega

/-- `O_∞(L) = L ⊗ O_∞(Fq)` in coordinates. -/
theorem exists_Oinf_coord (c : Module.Basis ι Fq L) {a : RatFunc L} (ha : a ∈ Oinf L) :
    ∃ g : ι → RatFunc Fq, (∀ j, g j ∈ Oinf Fq) ∧
      a = ∑ j, ratMap Fq L (g j) * algebraMap L (RatFunc L) (c j) := by
  by_cases ha0 : a = 0
  · exact ⟨0, fun j => zero_mem _, by simp [ha0]⟩
  obtain ⟨d, hd0, r, hr⟩ := exists_map_dvd (Fq := Fq) (RatFunc.denom_ne_zero a)
  have hdm : d.map (algebraMap Fq L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap Fq L).injective).mpr hd0
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hdm hr
  have hP0 : a.num * r ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero ha0) hr0
  have haP : a = algebraMap L[X] (RatFunc L) (a.num * r) /
      algebraMap L[X] (RatFunc L) (d.map (algebraMap Fq L)) := by
    rw [hr, map_mul, map_mul, mul_div_mul_right _ _ (alg_ne_zero hr0), RatFunc.num_div_denom]
  have hdeg : (a.num * r).natDegree ≤ d.natDegree := by
    have := (mem_Oinf_iff' L ha0).mp ha
    rw [haP, intDegree_div_poly hP0 hdm, natDegree_map] at this
    omega
  refine ⟨fun j => algebraMap Fq[X] (RatFunc Fq) (polyCoord c (a.num * r) j) /
      algebraMap Fq[X] (RatFunc Fq) d,
    fun j => mem_Oinf_div hd0 ((natDegree_polyCoord_le c _ j).trans hdeg), ?_⟩
  conv_lhs => rw [haP, ← sum_polyCoord c (a.num * r)]
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ratMap_div, map_mul, div_mul_eq_mul_div, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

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

theorem compat_rat (hx : algebraMap F F' (xF Fq F) = xF L F') (g : RatFunc Fq) :
    algebraMap (RatFunc L) F' (ratMap Fq L g) = algebraMap F F' (algebraMap (RatFunc Fq) F g) :=
  RingHom.congr_fun (compat_rat_hom hx) g

end Compat

section Generic

end Generic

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

theorem conjR_fix (σ : Gal (GenBr.genPt A)) (y : κ0 A) :
    conjR A σ (algebraMap (κ0 A) (SeparableClosure (κ0 A)) y) = algebraMap (κ0 A) (SeparableClosure (κ0 A)) y := by
  obtain ⟨r, rfl⟩ : ∃ r, (ptResidueIso (GenBr.genPt A)).hom.hom r = y :=
    ⟨(ptResidueIso (GenBr.genPt A)).inv.hom y,
      congrArg (fun f => f.hom y) (ptResidueIso (GenBr.genPt A)).inv_hom_id⟩
  rw [conjR_apply, ← sepE_algebraMap, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- `conjR` as an `A`-algebra automorphism of `Ω_genS`. -/
def conj (σ : Gal (GenBr.genPt A)) : (genS A).Ω ≃ₐ[A] (genS A).Ω :=
  AlgEquiv.ofRingEquiv (f := conjR A σ) (fun a => conjR_fix A σ (algebraMap A (κ0 A) a))

theorem conj_apply (σ : Gal (GenBr.genPt A)) (x : (genS A).Ω) : conj A σ x = sepE A (σ ((sepE A).symm x)) := rfl

/-- `conj σ` as an endomorphism of `Over.mk genS.pt`. -/
abbrev conjH (σ : Gal (GenBr.genPt A)) :
    CategoryTheory.Over.mk (genS A).pt ⟶ CategoryTheory.Over.mk (genS A).pt :=
  Over.homMk (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)))
    (tau_w (genS A) (genS_pt A) (conj A σ))

end Conj

section Stab

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

end Nbd

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

/-- **Every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.** -/
theorem conj_surj (τ : SeparableClosure (κ0 A) ≃ₐ[κ0 A] SeparableClosure (κ0 A)) :
    ∃ σ : Gal (GenBr.genPt A), ∀ y, conjR A σ y = τ y := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (sepE A).trans (τ.toRingEquiv.trans (sepE A).symm)) (fun r => ?_),
    fun y => ?_⟩
  · change (sepE A).symm (τ (sepE A (algebraMap _ _ r))) = algebraMap _ _ r
    rw [sepE_algebraMap, AlgEquiv.commutes, ← sepE_algebraMap, RingEquiv.symm_apply_apply]
  · change sepE A ((sepE A).symm (τ (sepE A ((sepE A).symm y)))) = τ y
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end Conj

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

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

variable {A K}

/-- Elements of `K_U` fixed by `π₁^geo` lie in a constant level `K(𝔽_{q^k})`. -/
theorem exists_constLevel_of_fixed {e : ℕ} (he : 0 < e) {x : maxUnram A K}
    (hx : ∀ σ ∈ pi1geo A K (p ^ e), σ x = x) :
    ∃ k, 0 < k ∧ (x : AlgebraicClosure K) ∈ constLevel K p (e * k) := by
  have hmem : x ∈ IntermediateField.fixedField (constFieldU A K (p ^ e)).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [fixingSubgroup_constFieldU] at hσ
    exact hx σ hσ
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
  obtain ⟨T, hT, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hmem
  have hc : ∀ y ∈ T, IsConst (p ^ e) y := fun y hy => hT hy
  choose! n hn hpow using hc
  refine ⟨∏ y ∈ T, n y, Finset.prod_pos fun y hy => hn y hy, ?_⟩
  have hle : (IntermediateField.adjoin K (T : Set (maxUnram A K))).map (maxUnram A K).val ≤
      constLevel K p (e * ∏ y ∈ T, n y) := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    have hk : 0 < e * ∏ y ∈ T, n y := Nat.mul_pos he (Finset.prod_pos fun y hy => hn y hy)
    refine mem_constLevel hk ?_
    obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem n hy
    have h1 := pow_pow_mul_eq (hpow y hy) j
    rw [← hj, ← pow_mul] at h1
    show ((y : AlgebraicClosure K)) ^ p ^ (e * ∏ y ∈ T, n y) = y
    rw [← SubmonoidClass.coe_pow, h1]
  exact hle ⟨x, hxT, rfl⟩

end Fix

end

end Kummer
end RamanujanPetersson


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

theorem finrank_levelField {m : ℕ} (hm : 0 < m) {ζ : M} (hζ : IsPrimitiveRoot ζ (Fintype.card k0 ^ m - 1)) :
    Module.finrank k0 (levelField k0 M m) = m := by
  have hc := card_levelField hm hζ
  have : Finite (levelField k0 M m) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  let _ : Fintype (levelField k0 M m) := Fintype.ofFinite _
  have h2 := Module.card_eq_pow_finrank (K := k0) (V := levelField k0 M m)
  rw [← Nat.card_eq_fintype_card, hc] at h2
  exact (Nat.pow_right_injective (Fintype.one_lt_card (α := k0)) h2).symm

end Level

section Sres

end Sres

end

end RamanujanPetersson.CP4a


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

variable [Fact l.Prime]

theorem IsTateMat.pow {φ : AddMonoid.End G} {M : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ M) (n : ℕ) : IsTateMat hdiv b1 hb1 (φ ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using isTateMat_one hdiv b1 hb1
  | succ n ih => simpa [pow_succ] using ih.mul hdiv b1 hb1 h

theorem IsTateMat.one_sub_pow {φ : AddMonoid.End G} {M : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ M) (n : ℕ) : IsTateMat hdiv b1 hb1 (1 - φ ^ n) (1 - M ^ n) :=
  (isTateMat_one hdiv b1 hb1).sub hdiv b1 hb1 (h.pow hdiv b1 hb1 n)

end Tate

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_Det =====
section

/-!
# S4-CoreA part S3: kernels of endomorphisms of the divisible group through the Tate matrix

For `φ` with Tate matrix `B` (`IsTateMat`), on an `l`-primary divisible `G`:
* `det B ≠ 0` ⇒ the kernel of `φ` is killed by `l ^ v(det B)` and has `l ^ v(det B)` elements;
* a finite kernel forces `det B ≠ 0`.
-/

set_option autoImplicit false

open scoped Matrix

namespace RamanujanPetersson.CoreA

variable {G : Type*} [AddCommGroup G] {l : ℕ} [Fact l.Prime]

section Det

variable (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G) (hb1 : ∀ i, l • b1 i = 0)
  (h1inj : ∀ d : Fin s → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i)
  (h1span : ∀ x : G, l • x = 0 → ∃ d : Fin s → ℤ, ∑ i, d i • b1 i = x)

include h1inj h1span in
theorem IsTateMat.smul_eq_zero_of_map_eq_zero (htors : ∀ x : G, ∃ k, l ^ k • x = 0)
    {φ : AddMonoid.End G} {B : Matrix (Fin s) (Fin s) ℤ_[l]} (h : IsTateMat hdiv b1 hb1 φ B)
    (hdet : B.det ≠ 0) (x : G) (hx : φ x = 0) : l ^ B.det.valuation • x = 0 := by
  obtain ⟨K, hK⟩ := htors x
  obtain ⟨cb, rfl⟩ := exists_tateMap_eq hdiv b1 hb1 h1span K x hK
  have h0 : B.map (PadicInt.toZModPow K) *ᵥ cb = 0 := by
    apply tateMap_injective hdiv b1 hb1 h1inj K
    rw [← h K cb, hx, map_zero]
  have h1 : (B.map (PadicInt.toZModPow K)).det • cb = 0 := by
    have := congrArg (fun A => A *ᵥ cb) (Matrix.adjugate_mul (B.map (PadicInt.toZModPow K)))
    simp only [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact this.symm
  have hdB : (B.map (PadicInt.toZModPow K)).det = PadicInt.toZModPow K (PadicInt.unitCoeff hdet : ℤ_[l]) *
      ((l : ZMod (l ^ K)) ^ B.det.valuation) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    conv_lhs => rw [PadicInt.unitCoeff_spec hdet]
    rw [map_mul, map_pow, map_natCast]
  have hu : PadicInt.toZModPow K (↑(PadicInt.unitCoeff hdet)⁻¹ : ℤ_[l]) *
      PadicInt.toZModPow K (PadicInt.unitCoeff hdet : ℤ_[l]) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : ((l : ZMod (l ^ K)) ^ B.det.valuation) • cb = 0 := by
    rw [hdB, mul_smul] at h1
    have := congrArg (fun v => PadicInt.toZModPow K (↑(PadicInt.unitCoeff hdet)⁻¹ : ℤ_[l]) • v) h1
    simpa only [smul_zero, smul_smul, ← mul_assoc, hu, one_mul] using this
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ K)), Nat.cast_pow, h2, map_zero]

include h1inj in
/-- A finite kernel forces a nonzero determinant. -/
theorem IsTateMat.det_ne_zero {φ : AddMonoid.End G} {B : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ B) (hfin : Finite {x : G // φ x = 0}) : B.det ≠ 0 := by
  intro hdet
  haveI := hfin
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext hcon)
  have hHfin : Finite (AddMonoidHom.ker (φ : G →+ G)) :=
    Finite.of_equiv {x : G // φ x = 0}
      (Equiv.subtypeEquivRight (fun x => (AddMonoidHom.mem_ker (f := (φ : G →+ G))).symm))
  have hm0 : Nat.card (AddMonoidHom.ker (φ : G →+ G)) ≠ 0 := Nat.card_pos.ne'
  have hz : ((Nat.card (AddMonoidHom.ker (φ : G →+ G)) : ℤ_[l]) * v i0) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm0) hi0
  obtain ⟨N, hN⟩ : ∃ N, N = ((Nat.card (AddMonoidHom.ker (φ : G →+ G)) : ℤ_[l]) * v i0).valuation + 1 :=
    ⟨_, rfl⟩
  have hcb : B.map (PadicInt.toZModPow N) *ᵥ (PadicInt.toZModPow N ∘ v) = 0 := by
    ext i
    rw [← RingHom.map_mulVec, hv]
    simp
  have hx : φ (tateMap hdiv b1 hb1 N (PadicInt.toZModPow N ∘ v)) = 0 := by rw [h, hcb, map_zero]
  have hmx : Nat.card (AddMonoidHom.ker (φ : G →+ G)) • tateMap hdiv b1 hb1 N (PadicInt.toZModPow N ∘ v) = 0 := by
    have := congrArg Subtype.val
      (card_nsmul_eq_zero' (G := AddMonoidHom.ker (φ : G →+ G)) (x := ⟨_, AddMonoidHom.mem_ker.mpr hx⟩))
    exact this
  rw [← map_nsmul] at hmx
  have h3 := congrFun (tateMap_injective hdiv b1 hb1 h1inj N (hmx.trans (map_zero _).symm)) i0
  have h4 : PadicInt.toZModPow N ((Nat.card (AddMonoidHom.ker (φ : G →+ G)) : ℤ_[l]) * v i0) = 0 := by
    simpa [nsmul_eq_mul] using h3
  have h5 := (PadicInt.mem_span_pow_iff_le_valuation _ hz N).mp
    (by rw [← PadicInt.ker_toZModPow]; exact RingHom.mem_ker.mpr h4)
  omega

end Det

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

end Ring

section Matrix

variable (l : ℕ) [hl : Fact l.Prime] {s : ℕ}

/-- Growth along `l`-power multiples: `v det (1 - X^(l^j)) = v det (1 - X) + s j`. -/
theorem det_one_sub_pow_prime_pow {X F : Matrix (Fin s) (Fin s) ℤ_[l]} (hX : X = 1 + (l ^ 2) • F)
    (hdet : (1 - X).det ≠ 0) (j : ℕ) :
    (1 - X ^ (l ^ j)).det ≠ 0 ∧ (1 - X ^ (l ^ j)).det.valuation = (1 - X).det.valuation + s * j := by
  obtain ⟨U, hU, -⟩ := pow_prime_pow_sub_one l hX j
  have e : 1 - X ^ (l ^ j) = (((l ^ j : ℕ) : ℤ_[l]) • (1 + l • U)) * (1 - X) := by
    rw [Nat.cast_smul_eq_nsmul, ← neg_sub X 1, ← neg_sub (X ^ l ^ j) 1, hU, mul_neg]
  have hdet_e : (1 - X ^ (l ^ j)).det = ((l : ℤ_[l]) ^ j) ^ s * ((1 + l • U).det * (1 - X).det) := by
    rw [e, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Nat.cast_pow, mul_assoc]
  obtain ⟨hne, hv0⟩ := det_one_add_nsmul l U
  have hlj : ((l : ℤ_[l]) ^ j) ^ s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hl.out.ne_zero))
  refine ⟨?_, ?_⟩
  · rw [hdet_e]
    exact mul_ne_zero hlj (mul_ne_zero hne hdet)
  · rw [hdet_e, PadicInt.valuation_mul hlj (mul_ne_zero hne hdet), PadicInt.valuation_mul hne hdet, hv0,
      ← pow_mul, PadicInt.valuation_pow, PadicInt.valuation_p]
    ring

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

theorem fixVal_injective (pi : A →+ A) (n m : ℕ) : Function.Injective (fixVal pi n m) := by
  intro a b h
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h')

theorem card_fix_le (pi : A →+ A) (n m : ℕ) [Finite {x : A // pi^[m] x = x}] :
    Finite {x : (smulHom A n).range // (1 - endD pi n ^ m) x = 0} ∧
    Nat.card {x : (smulHom A n).range // (1 - endD pi n ^ m) x = 0} ≤ Nat.card {x : A // pi^[m] x = x} :=
  ⟨Finite.of_injective _ (fixVal_injective pi n m), Nat.card_le_card_of_injective _ (fixVal_injective pi n m)⟩

theorem fixSmul_val (pi : A →+ A) (n m : ℕ) (x : {y : A // pi^[m] y = y}) :
    ((fixSmul pi n m x).1 : A) = n • x.1 := rfl

theorem card_fix_le_mul (pi : A →+ A) (n m : ℕ)
    [Finite {x : (smulHom A n).range // (1 - endD pi n ^ m) x = 0}] [Finite {x : A // n • x = 0}] :
    Nat.card {x : A // pi^[m] x = x} ≤
      Nat.card {x : (smulHom A n).range // (1 - endD pi n ^ m) x = 0} * Nat.card {x : A // n • x = 0} := by
  have : Nonempty {x : A // pi^[m] x = x} := ⟨⟨0, Function.iterate_fixed (map_zero pi) m⟩⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : {y : (smulHom A n).range // (1 - endD pi n ^ m) y = 0} → {x : A // pi^[m] x = x},
      ∀ x, fixSmul pi n m (σ (fixSmul pi n m x)) = fixSmul pi n m x :=
    ⟨Function.invFun _, fun x => Function.invFun_eq ⟨x, rfl⟩⟩
  have hker : ∀ x : {x : A // pi^[m] x = x}, n • (x.1 - (σ (fixSmul pi n m x)).1) = 0 := by
    intro x
    have h := congrArg (fun y => ((y.1 : (smulHom A n).range) : A)) (hσ x)
    simp only [fixSmul_val] at h
    rw [smul_sub, h, sub_self]
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun x => (fixSmul pi n m x, (⟨x.1 - (σ (fixSmul pi n m x)).1, hker x⟩ : {x : A // n • x = 0}))) ?_
  intro x y hxy
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  rw [h1] at h2
  exact Subtype.ext (sub_left_inj.mp h2)

section Mat

variable {G : Type*} [AddCommGroup G] {l : ℕ} (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G)
  (hb1 : ∀ i, l • b1 i = 0) (h1inj : ∀ d : Fin s → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i) [Fact l.Prime]

include h1inj in
/-- If `φ` is the identity on `G[l^k]`, its Tate matrix is `1` modulo `l^k`. -/
theorem IsTateMat.map_eq_one {φ : AddMonoid.End G} {M : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ M) (k : ℕ) (hφ : ∀ x : G, l ^ k • x = 0 → φ x = x) :
    M.map (PadicInt.toZModPow k) = 1 := by
  have hc : ∀ cb : Fin s → ZMod (l ^ k), M.map (PadicInt.toZModPow k) *ᵥ cb = cb := fun cb =>
    tateMap_injective hdiv b1 hb1 h1inj k ((h k cb).symm.trans (hφ _ (tateMap_smul_eq_zero hdiv b1 hb1 k cb)))
  ext i j
  have := congrFun (hc (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply] using this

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

/-- On `D = n • A` every fixed point of `pi ^ m` on `A` is one on `D` when `D = A`. -/
theorem card_fix_eq_of_top (pi : A →+ A) (n m : ℕ) (htop : (smulHom A n).range = ⊤) :
    Nat.card {x : (smulHom A n).range // (1 - endD pi n ^ m) x = 0} = Nat.card {x : A // pi^[m] x = x} := by
  refine Nat.card_congr (Equiv.ofBijective _ ⟨fixVal_injective pi n m, fun y => ?_⟩)
  have hy : y.1 ∈ (smulHom A n).range := by rw [htop]; exact AddSubgroup.mem_top _
  exact ⟨⟨⟨y.1, hy⟩, (endD_fix_iff pi n m _).mpr y.2⟩, rfl⟩

section Top

end Top

end RamanujanPetersson.CoreA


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

theorem trace_frobBdry_triv [Fintype S] [DecidableEq S] (ψ : G) (τ : S → S) (h : S → Γ)
    (hI : BdryCompat Γ I ψ τ h) (m : ℕ) :
    LinearMap.trace k (bdryInv (Representation.trivial k G k) Γ I)
        (frobBdry (Representation.trivial k G k) Γ I ψ τ h hI ^ m) =
      ((Finset.univ.filter fun s => τ^[m] s = s).card : k) := by
  have he : (bdryTrivEquiv Γ I).conj (frobBdry (Representation.trivial k G k) Γ I ψ τ h hI) =
      LinearMap.funLeft k k τ := LinearMap.ext fun _ => rfl
  rw [← LinearMap.trace_conj' _ (bdryTrivEquiv Γ I), conj_pow_les, he, funLeft_pow, trace_funLeft]

end Pair

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacComplete_Sep =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Sep` (tools for separating elements; Mathlib only)

* `finiteDimensional_adjoin_of_transcendental`: if `F` is finite over `K⟮x⟯` and `h` is transcendental
  over `K`, then `F` is finite over `K⟮h⟯` (transcendence degree one);
* `eq_zero_of_sum_pow_mul`: if a valuation has `v h = exp (-1)`, the elements `1, h, ..., h^(p-1)`
  are linearly independent over the `p`-th powers.
-/

set_option autoImplicit false

open IntermediateField Polynomial Cardinal
open scoped WithZero

universe u

namespace RamanujanPetersson.JacComplete

section Fin

end Fin

section Val

variable {F : Type*} [Field F]

/-- **Independence over `p`-th powers.** If `v h = exp (-1)` then `Σ_{r < p} h^r c_r^p = 0` forces all
`c_r = 0`. -/
theorem eq_zero_of_sum_pow_mul (p : ℕ) [hp : Fact p.Prime] (v : Valuation F ℤᵐ⁰) {h : F}
    (hv : v h = WithZero.exp (-1 : ℤ)) (c : Fin p → F) (hc : ∑ r : Fin p, h ^ (r : ℕ) * c r ^ p = 0) :
    ∀ r, c r = 0 := by
  classical
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  by_contra hne
  push_neg at hne
  obtain ⟨r0, hr0⟩ := hne
  have hpos : (Finset.univ : Finset (Fin p)).Nonempty := ⟨r0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun r : Fin p => v (h ^ (r : ℕ) * c r ^ p)) hpos
  have hfne : ∀ r, c r ≠ 0 → v (h ^ (r : ℕ) * c r ^ p) ≠ 0 := fun r hr =>
    (Valuation.ne_zero_iff v).2 (mul_ne_zero (pow_ne_zero _ hh0) (pow_ne_zero _ hr))
  have hcj : c j ≠ 0 := by
    intro h0
    have hle := hj r0 (Finset.mem_univ _)
    rw [h0, zero_pow hp.out.ne_zero, mul_zero, map_zero] at hle
    exact hfne r0 hr0 (le_antisymm hle zero_le')
  have hlt : ∀ i ∈ (Finset.univ : Finset (Fin p)) \ {j},
      v (h ^ (i : ℕ) * c i ^ p) < v (h ^ (j : ℕ) * c j ^ p) := by
    intro i hi
    have hij : i ≠ j := by simpa using hi
    refine lt_of_le_of_ne (hj i (Finset.mem_univ _)) ?_
    by_cases hci : c i = 0
    · rw [hci, zero_pow hp.out.ne_zero, mul_zero, map_zero]
      exact (hfne j hcj).symm
    obtain ⟨a, ha⟩ := val_pow_mul_pow v hv hci (i : ℕ) p
    obtain ⟨b, hb⟩ := val_pow_mul_pow v hv hcj (j : ℕ) p
    rw [ha, hb, Ne, WithZero.exp_inj]
    intro heq
    have hd : (p : ℤ) ∣ (j : ℤ) - (i : ℤ) := ⟨b - a, by linear_combination heq⟩
    have hz := Int.eq_zero_of_abs_lt_dvd hd (by
      rw [abs_lt]
      have := i.isLt
      have := j.isLt
      constructor <;> omega)
    exact hij (Fin.ext (by omega))
  have hsum := Valuation.map_sum_eq_of_lt v (Finset.mem_univ j) hlt
  rw [hc, map_zero] at hsum
  exact hfne j hcj hsum.symm

end Val

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_Sep2 =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)

* `fp K F p`: the field of `p`-th powers of `F`, as an intermediate field over the perfect field `K`;
* `adjoin_fp_eq_top`, `finrank_fp_le`: `F = F^p⟮x⟯` and `[F : F^p] ≤ p` when `F / K⟮x⟯` is separable;
* `exists_sum_pow`: every `y` is `Σ_{r<p} h^r c_r^p` when a valuation has `v h = exp (-1)`;
* `mem_range_of_sum_pow`, `isSeparable_of_sum_pow`: then `F` is separable over `K⟮h⟯`;
* **`isSeparable_adjoin_of_val`**: `F / K⟮h⟯` is separable for every `h` of valuation `exp (-1)` (any
  characteristic, `K` perfect, `F` finite separable over `K⟮x⟯`, `h` transcendental).
-/

set_option autoImplicit false

open IntermediateField Polynomial Module
open scoped WithZero

universe u

namespace RamanujanPetersson.JacComplete

section Fp

variable (K : Type*) (F : Type u) [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
  [CharP K p] [PerfectRing K p] [CharP F p]

/-- `F = F^p⟮x⟯` when `F` is separable over `K⟮x⟯`. -/
theorem adjoin_fp_eq_top (x : F) [Algebra.IsSeparable K⟮x⟯ F] : (fp K F p)⟮x⟯ = ⊤ := by
  let L : IntermediateField K F := ((fp K F p)⟮x⟯).restrictScalars K
  have hle : K⟮x⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.2
    ((IntermediateField.mem_restrictScalars K).2 (IntermediateField.mem_adjoin_simple_self _ x))
  letI : Algebra K⟮x⟯ L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K⟮x⟯ L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable L F := Algebra.isSeparable_tower_top_of_isSeparable K⟮x⟯ L F
  have hmem : ∀ y : F, y ^ p ∈ L := fun y => (IntermediateField.mem_restrictScalars K).2
    (((fp K F p)⟮x⟯).algebraMap_mem ⟨y ^ p, (mem_fp K F p (y ^ p)).2 ⟨y, rfl⟩⟩)
  have : IsPurelyInseparable L F := (isPurelyInseparable_iff_pow_mem L p).2 fun y =>
    ⟨1, ⟨y ^ p ^ 1, by rw [pow_one]; exact hmem y⟩, rfl⟩
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨z, hz⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable L F y
  rw [← hz]
  exact (IntermediateField.mem_restrictScalars K).1 z.2

/-- The element `x ^ p` of `F^p`. -/
theorem aeval_fp (x : F) :
    aeval x (X ^ p - C (⟨x ^ p, (mem_fp K F p (x ^ p)).2 ⟨x, rfl⟩⟩ : fp K F p)) = 0 := by
  simp

end Fp

section Pinsep

end Pinsep

section Main

end Main

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacRRFam_A =====
section

/-!
# Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)

The abstract repartition calculus of `RamanujanPetersson.RR` (lib/S3/RR_A, RR_B) counts with
`AddSubgroup.relIndex` over a FINITE field.  Here the counting layer is redone over an ARBITRARY
field `K` (for instance a non-perfect function field `K = k(V)`) with the `ℕ∞`-valued codimension
`cd H H' = dim_K H' / (H ∩ H')`.  The definitions of part A of S3 (`Data`, `ball`, `AD`, `adeles`,
`Fs`, `LD`, `ell`, `div`, `degD`) are reused unchanged.

Main results: the codimension calculus (`cd_add`, `cd_split`, `cd_comap`, `cd_map_of_injective`,
`cd_eq_zero_iff`, `cd_of_le_fd`, `fd_of_cd`), the axioms `Data.AxiomsK0` / `Data.AxiomsK`
(local index `cd (ball i n) (ball i (n+1)) = deg i`), and the global index computation
`cd_AD_le`, `finite_LDK`, `ell_sub_leK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero Module

namespace RamanujanPetersson.RR

/-! ### The codimension of two subspaces -/

section Codim

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem cd_eq_map (H H' : Submodule K V) :
    cd H H' = Cardinal.toENat (Module.rank K (H'.map H.mkQ)) := by
  rw [← cd_ker, Submodule.ker_mkQ]

theorem cd_sup_left (H X : Submodule K V) : cd H (H ⊔ X) = cd H X := by
  rw [cd_eq_map, cd_eq_map, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]

theorem cd_comap {W : Type*} [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (B : Submodule K W)
    (H' : Submodule K V) : cd (B.comap f) H' = cd B (H'.map f) := by
  rw [cd_eq_map B, ← Submodule.map_comp, ← cd_ker, LinearMap.ker_comp, Submodule.ker_mkQ]

end Codim

/-! ### The axioms over an arbitrary field and the global index -/

namespace Data

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_G =====
section

/-!
# Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`

`ballK K P n = {f | v_P f ≤ exp n}` as a `K`-subspace, with codimension
`cd (ballK P n) (ballK P (n+1)) = deg P = dim_K S/P` (`cd_ballK`, the dimension version of
S3's `relIndex_ballG`). The data `ffDataK K F` of a function field `F / K(x)` over an arbitrary
field `K` satisfies the local axioms `AxiomsK0` (`ffDataK_axioms0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section LocalIndexK

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [IsScalarTower K S L]

variable {K}

theorem mem_ballK {P : HeightOneSpectrum S} {n : ℤ} {f : L} :
    f ∈ ballK K P n ↔ P.valuation L f ≤ exp n := Iff.rfl

end LocalIndexK

/-! ### The data of a function field over an arbitrary field -/

section FunctionFieldK

end FunctionFieldK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_IsogDegA_Fib3 =====
section

/-!
# S4-IsogDegA, file Fib3: generic fibre count, part 3 (choice of a generic primitive element)
-/

set_option autoImplicit false

open Polynomial IntermediateField

namespace RamanujanPetersson.IsogDegA

section Adjoin

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem minpoly_mul_eq {e : K} (he : e ≠ 0) {θ : L} (hθ : IsIntegral K θ) :
    minpoly K (algebraMap K L e * θ) = (minpoly K θ).scaleRoots e := by
  have hθ' : IsIntegral K (algebraMap K L e * θ) := isIntegral_algebraMap.mul hθ
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ')
    ((monic_scaleRoots_iff e).2 (minpoly.monic hθ)) ?_ ?_).symm
  · exact minpoly.dvd K _ (scaleRoots_aeval_eq_zero (minpoly.aeval K θ))
  · refine le_of_eq ?_
    rw [natDegree_scaleRoots, ← adjoin.finrank hθ, ← adjoin.finrank hθ', adjoin_simple_mul_eq he]

end Adjoin

section Lift

end Lift

section Generic

end Generic

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_JacSymA_A =====
section

/-!
# S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`

For a commutative `k`-algebra `B` (the coordinate ring of an affine chart `X = Spec B` of a curve), the coordinate
ring of `X^g` is the tensor power `XPow k B g = ⨂[k] _ : Fin g, B`. The symmetric group `S_g = Perm (Fin g)` acts by
permuting the tensor factors, and the affine chart of `Sym^g X` is `Spec (SymRing k B g)` with
`SymRing k B g = (⨂ B)^(S_g)`. A `g`-tuple of `k`-points of `B` is the same as a `k`-point of `XPow k B g`.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

variable (k : Type*) [CommRing k] (B : Type*) [CommRing B] [Algebra k B] (g : ℕ)

variable {k B g}

theorem permHom_one : permHom (1 : Equiv.Perm (Fin g)) = AlgHom.id k (XPow k B g) :=
  algHom_ext_tprod (fun b => by rw [permHom_tprod]; rfl)

theorem permHom_mul (σ τ : Equiv.Perm (Fin g)) :
    permHom (σ * τ) = (permHom σ).comp (permHom τ : XPow k B g →ₐ[k] XPow k B g) :=
  algHom_ext_tprod (fun b => by simp [Equiv.Perm.mul_def])

/-! ### `k`-points of `X^g` are `g`-tuples of `k`-points of `X` -/

end RamanujanPetersson.JacSym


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

theorem ptDivEquiv_asIdeal [IsAlgClosed k] [Algebra.FiniteType k B] [IsDedekindDomain B] (hB : ¬ IsField B)
    (φ : B →ₐ[k] k) : (ptDivEquiv hB φ).asIdeal = RingHom.ker φ := rfl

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

@[simp] theorem liftFam_tprod (f : Fin n → (B →ₐ[k] S)) (b : Fin n → B) :
    liftFam f (PiTensorProduct.tprod k b) = ∏ i, f i (b i) := by
  rw [liftFam, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod, famML_apply]

end liftFam

section cons

end cons

section domain

end domain

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Poly =====
section

/-!
# S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`

`X^g` for `X = A^1` is the polynomial ring in `g` variables (`polyEquiv`), `S_g`-equivariantly (`toMv_smul`), so
`Sym^g A^1 = Spec (k[X]^⊗g)^(S_g)` is the spectrum of the symmetric polynomials, which by the fundamental theorem of
symmetric polynomials is again a polynomial ring in `g` variables (`symPolyEquiv`).
-/

set_option autoImplicit false

open scoped TensorProduct
open Polynomial

namespace RamanujanPetersson.JacSym

section Poly

variable (k : Type*) [CommRing k] (g : ℕ)

/-- `k[X]^⊗g → k[X_1, ..., X_g]`, the `i`-th factor going to the `i`-th variable. -/
noncomputable def toMv : XPow k k[X] g →ₐ[k] MvPolynomial (Fin g) k :=
  liftFam (fun i => Polynomial.aeval (MvPolynomial.X i))

end Poly

end RamanujanPetersson.JacSym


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

theorem repr_permHom {ι : Type*} (b : Module.Basis ι k B) (σ : Equiv.Perm (Fin g)) (x : XPow k B g)
    (p : Fin g → ι) :
    (Basis.piTensorProduct (fun _ : Fin g => b)).repr (permHom σ x) p =
      (Basis.piTensorProduct (fun _ : Fin g => b)).repr x (p ∘ σ) := by
  classical
  set bT := Basis.piTensorProduct (fun _ : Fin g => b)
  have key : (Finsupp.lapply p).comp (bT.repr.toLinearMap.comp (permHom σ).toLinearMap) =
      (Finsupp.lapply (p ∘ σ)).comp bT.repr.toLinearMap := by
    refine bT.ext fun q => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, Finsupp.lapply_apply]
    have hq : permHom σ (bT q) = bT (q ∘ σ.symm) := by
      simp only [bT, Basis.piTensorProduct_apply, permHom_tprod, Function.comp_apply]
    rw [hq, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : q ∘ σ.symm = p ↔ q = p ∘ σ := by
      constructor
      · rintro rfl; funext i; simp
      · rintro rfl; funext i; simp
    simp only [hiff]
  exact LinearMap.congr_fun key x

end Span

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

end Cross

section Field

variable {K : Type*} [Field K] {m p : ℕ}

theorem finrank_ker_of_crossVec_ne_zero (M : Matrix (Fin m) (Fin (m + 1)) K) (hc : crossVec M ≠ 0) :
    Module.finrank K (LinearMap.ker M.mulVecLin) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [LinearMap.range_eq_top.mpr (surjective_of_crossVec_ne_zero M hc), finrank_top] at h
  simp only [Module.finrank_fin_fun] at h
  omega

theorem ker_eq_span_crossVec_self (M : Matrix (Fin m) (Fin (m + 1)) K) (hc : crossVec M ≠ 0) :
    LinearMap.ker M.mulVecLin = K ∙ crossVec M := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact mulVec_crossVec M
  · rw [finrank_span_singleton hc, finrank_ker_of_crossVec_ne_zero M hc]

end Field

section Block

end Block

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Uniq =====
section

/-!
# S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps

* `ptSet y`: the support of a `k`-point `y` of `Sym^n` (a finset); `symPt_eq_of_image_eq` (reduced points with the same
  support are equal).
* `padMap φ c hd : Sym^d → R` with points `x ↦ φ(x) + c` and `sumMap φ ψ : Sym^(n+m) → R` with points
  `x ↦ φ(x) + ψ(x)`, both by the morphism criterion `liftPts`.
* `span_h`: the basis `h` of a `NuData` spans `L(Hn) ∩ B`; `nu_unique`: the zero set of the kernel section does not
  depend on the choice data, only on `Hn` and on any `d` of its zeros; `nuSet_eq_of_sub`: `ν(A') = Z \ A'` whenever
  `A' ⊆ Z = Z(s)` for a good section `s` with the same pole divisor.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Pts

open Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}

theorem image_append {m : ℕ} {α : Type*} (a : Fin n → α) (b : Fin m → α) :
    Finset.univ.image (Fin.append a b) = Finset.univ.image a ∪ Finset.univ.image b := by
  have := image_cast_append a b (rfl : n + m = n + m)
  simpa only [Fin.cast_eq_self] using this

end Pts

section Morph

end Morph

section Uniq

namespace NuData

end NuData

end Uniq

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Step =====
section

/-!
# S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`

* `nuF D y = Z(sec y) \ A` for a point `y = A` of `Sym^d` (the negation `ν` as a finset); `card_nuF`,
  `zeroFin_eq_union`, `disjoint_nuF`.
* `swap_step`: if `A = P ⊔ Q` and `A' = P ∪ ν(A)` then `ν'(A') = Q` (any choice data with the same `Hn`): every law
  identity `r(a, m(a,b)) = b`, `m(a, r(a,c)) = c`, ... is two applications of it.
* `nuStep D ψ : Sym^g → T[1/ψ(good)]` for any `ψ : Sym^d → T` (`T` reduced f.g.): the composite of `ψ` and `ν`;
  `ptSet_nuStep` (its points are `nuF D (ψ x)`), `baseAway`, `exists_baseAway`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Away

variable {K : Type*} [Field K] {T : Type*} [CommRing T] [Algebra K T]

/-- The point of `T` below a point of `T[1/u]`. -/
noncomputable def baseAway (u : T) (x : Localization.Away u →ₐ[K] K) : T →ₐ[K] K :=
  x.comp (IsScalarTower.toAlgHom K T (Localization.Away u))

end Away

namespace NuData

end NuData

section Step

namespace NuData

end NuData

end Step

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

/-- The translation as a partial isomorphism of `X` (needs `i⁻¹Ω` nonempty and `X` irreducible). -/
noncomputable def TransData.partialIso [IrreducibleSpace X] (H : TransData Ω Φ m i π)
    (hne : ((i ⁻¹ᵁ Ω : X.Opens) : Set X).Nonempty) : X.PartialIso X where
  source := i ⁻¹ᵁ Ω
  dense_source := (i ⁻¹ᵁ Ω).isOpen.dense hne
  target := i ⁻¹ᵁ Φ.opensRange
  dense_target := (i ⁻¹ᵁ Φ.opensRange).isOpen.dense (by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, (H.fwdHom (⟨x, hx⟩ : (i ⁻¹ᵁ Ω))).2⟩)
  iso := H.iso

end Generic

section Chunk

namespace StrictChunk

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

end Pair

section Num

end Num

section Lift

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Extend `f : A → B` to `A[1/ω]` when `f ω` vanishes at no `K`-point of `B`. -/
noncomputable def liftPt {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (f : A →ₐ[K] B) (ω : A) (h : ∀ y : B →ₐ[K] K, y (f ω) ≠ 0) :
    Localization.Away ω →ₐ[K] B :=
  IsLocalization.Away.liftAlgHom (f := f) ω (isUnit_of_forall_ne_zero (k := K) (f ω) h)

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

/-- A partial `k`-isomorphism as a birational `k`-self-map. -/
noncomputable def toBir (f : X.PartialIso X)
    (hf : f.IsOver (X ↘ Spec (.of k)) (X ↘ Spec (.of k))) : Bir k X where
  val := toDom f hf
  inv := toDom f.symm hf.symm
  val_inv := Subtype.ext (pi_comp_symm f.symm hf.symm)
  inv_val := Subtype.ext (pi_comp_symm f hf)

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

lemma inv_apply_apply (σ : Bir k X) (x : X) (hx : x ∈ (rep σ).domain)
    (hx' : (rep σ).hom ⟨x, hx⟩ ∈ (rep σ⁻¹).domain) : (rep σ⁻¹).hom ⟨(rep σ).hom ⟨x, hx⟩, hx'⟩ = x := by
  obtain ⟨h, hv⟩ := rep_comp_apply σ σ⁻¹ 1 (inv_mul_cancel σ).symm x hx hx'
  obtain ⟨h', hv'⟩ := rep_eq_one (1 : Bir k X) rfl x
  exact hv.symm.trans hv'

lemma mem_W_one (x : X) : x ∈ W (1 : Bir k X) := by
  obtain ⟨h, hv⟩ := rep_eq_one (1 : Bir k X) rfl x
  obtain ⟨h', -⟩ := rep_eq_one ((1 : Bir k X)⁻¹) inv_one x
  exact mem_W.2 ⟨h, by rw [hv]; exact h'⟩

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

lemma W_one_eq : W (1 : Bir k X) = ⊤ := top_unique fun x _ => mem_W_one x

variable (H : Subgroup (Bir k X))

lemma VH_self (σ : H) : VH H σ σ = ⊤ := (congrArg W (inv_mul_cancel (σ : Bir k X))).trans W_one_eq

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

lemma Takes.comp {σ τ ρ : Bir k X} {x v w : X} (h1 : Takes σ x v) (h2 : Takes τ v w) (e : ρ = τ * σ) :
    Takes ρ x w := by
  obtain ⟨hx, rfl⟩ := h1
  obtain ⟨hv, rfl⟩ := h2
  exact rep_comp_apply σ τ ρ e x hx hv

namespace StrictChunk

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

lemma glueY_over : glueY sT sY P j φ hcov hφ hcomp ≫ sY = sT :=
  Scheme.Cover.hom_ext (coverOfClosed sT P j hcov) _ _ fun (i : J) =>
    (glueY_fac_assoc sT sY P j φ hcov hφ hcomp i sY).trans (hφ i)

lemma glueY_apply (i : J) (p : P i) : glueY sT sY P j φ hcov hφ hcomp (j i p) = φ i p :=
  congrArg (fun ψ => ψ p) (glueY_fac sT sY P j φ hcov hφ hcomp i)

end GlueY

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

theorem exists_pow_mul_mem_chartRing [DecidableEq k] (hx : Transcendental k x) {A A' : Finset k} {c0 : k} (hc0 : c0 ∈ A)
    {y : F} (hy : y ∈ chartRing x A') : ∃ n : ℕ, wt x c0 (A' \ A) ^ n * y ∈ chartRing x A :=
  exists_pow_mul_isIntegral (wt_mem hx hc0 _) (fun _ hz => exists_pow_mul_mem_polyA hx hc0 hz) (mem_chartRing.mp hy)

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

theorem fg_chartRing [DecidableEq k] (hx : Transcendental k x) {A : Finset k} {c0 : k} (hc0 : c0 ∈ A) :
    (chartRing x A).FG := by
  classical
  obtain ⟨t, ht⟩ := fg_chartRing_single hx c0
  refine ⟨insert (wt x c0 (A \ {c0}))⁻¹ t, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Finset.coe_insert] at hy
    rcases hy with rfl | hy
    · exact wt_inv_mem_chartRing hx Finset.sdiff_subset c0
    · refine chartRing_mono x (Finset.singleton_subset_iff.mpr hc0) ?_
      rw [← ht]
      exact Algebra.subset_adjoin hy
  · intro y hy
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_chartRing (A := {c0}) hx (Finset.mem_singleton_self c0) hy
    have hy' : y = ((wt x c0 (A \ {c0}))⁻¹) ^ n * (wt x c0 (A \ {c0}) ^ n * y) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (wt_ne_zero hx c0 _), one_pow, one_mul]
    rw [hy']
    refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _) ?_
    · rw [Finset.coe_insert]
      exact Set.mem_insert _ _
    · rw [← ht] at hn
      refine Algebra.adjoin_mono ?_ hn
      rw [Finset.coe_insert]
      exact Set.subset_insert _ _

end ChartDed

end RamanujanPetersson.JacSym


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

/-- **The chart ring `B_{c}` is the ring of `x'`-integers of `SynF K F c`.** -/
theorem mem_rfinSyn_iff (y : F) :
    synEquiv K F c y ∈ integralClosure K[X] (SynF K F c) ↔ y ∈ JacSym.chartRing (algebraMap K[X] F X) {c} := by
  rw [mem_integralClosure_iff, JacSym.mem_chartRing]
  constructor
  · intro h
    exact h.map_of_comp_eq (ucPoly (F := F) c).toRingHom (synEquiv K F c).symm.toRingEquiv.toRingHom
      (by rw [← synAlg_eq]; rfl)
  · rintro ⟨p, hp, hpy⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.mem_lifts_of_surjective (f := (ucPoly (F := F) c).toRingHom) (ucPoly_surjective c) p) hp
    refine ⟨q, hqm, ?_⟩
    show eval₂ (algebraMap K[X] (SynF K F c) : K[X] →+* F) y q = 0
    refine (congrArg (fun φ : K[X] →+* F => eval₂ φ y q) (synAlg_eq (F := F) c)).trans ?_
    show eval₂ ((algebraMap (JacSym.polyA (algebraMap K[X] F X) {c}) F).comp (ucPoly (F := F) c).toRingHom) y q = 0
    rw [← eval₂_map, hq, hpy]

theorem chartRing_map_synEquiv :
    (JacSym.chartRing (algebraMap K[X] F X) {c}).map (synEquiv K F c).toAlgHom =
      (integralClosure K[X] (SynF K F c)).restrictScalars K := by
  ext z
  rw [Subalgebra.mem_restrictScalars, Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_rfinSyn_iff c y).2 hy
  · intro hz
    exact ⟨(synEquiv K F c).symm z, (mem_rfinSyn_iff c _).1 (by simpa using hz), by simp⟩

end RfinSyn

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

/-- The inclusion `k-bar → F-bar`. -/
noncomputable def KtoF : kbar Fq Ω →+* Fbar Fq F Ω where
  toFun x := ⟨x, mem_Fbar_of_mem_kbar x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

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

theorem ratK_div (p d : Fq[X]) :
    ratK Fq Ω (algebraMap Fq[X] (RatFunc Fq) p / algebraMap Fq[X] (RatFunc Fq) d) =
      algebraMap (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) (p.map (algebraMap Fq (kbar Fq Ω))) /
        algebraMap (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) (d.map (algebraMap Fq (kbar Fq Ω))) :=
  RatFunc.map_apply_div _ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (Polynomial.map_injective _ (algebraMap Fq (kbar Fq Ω)).injective)) p d

/-- The images in `F-bar` of the standard `Fq(x)`-basis of `F`. -/
noncomputable abbrev bimg : Set (Fbar Fq F Ω) :=
  Set.range (fun j => algebraMap F (Fbar Fq F Ω) (Module.finBasis (RatFunc Fq) F j))

end FF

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

theorem ratFr_mem_Oinf (ρ : K →+* K) {g : RatFunc K} (hg : g ∈ Oinf K) : ratFr ρ g ∈ Oinf K := by
  by_cases h0 : g = 0
  · rw [h0, map_zero]; exact zero_mem _
  have hdeg : g.intDegree ≤ 0 := (mem_Oinf_iff' K h0).mp hg
  have e := RatFunc.num_div_denom g
  rw [← e, ratFr_div]
  apply mem_Oinf_div ((Polynomial.map_ne_zero_iff ρ.injective).mpr (RatFunc.denom_ne_zero g))
  rw [natDegree_map, natDegree_map]
  unfold RatFunc.intDegree at hdeg
  omega

end Generic

section Frob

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

theorem ratHom_mem_Oinf (ρ : K →+* K') {g : RatFunc K} (hg : g ∈ Oinf K) : ratHom ρ g ∈ Oinf K' := by
  by_cases h0 : g = 0
  · rw [h0, map_zero]; exact zero_mem _
  have hdeg : g.intDegree ≤ 0 := (mem_Oinf_iff' K h0).mp hg
  have e := RatFunc.num_div_denom g
  rw [← e, ratHom_div]
  apply mem_Oinf_div ((Polynomial.map_ne_zero_iff ρ.injective).mpr (RatFunc.denom_ne_zero g))
  rw [natDegree_map, natDegree_map]
  unfold RatFunc.intDegree at hdeg
  omega

end Gen

section Lev

end Lev

end RamanujanPetersson.JacFrob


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

set_option backward.isDefEq.respectTransparency.types false in
/-- Orders at a codimension-one point `w = fromSpec q` of elements of the stalk at `fromSpec y`, where
`q` is the contraction of a prime `Q` of that stalk. -/
lemma ord_stalk_chart {U : X.Opens} (hU : IsAffineOpen U) (y q : PrimeSpectrum Γ(X, U))
    (Q : Ideal (X.presheaf.stalk (hU.fromSpec y))) [hQ : Q.IsPrime]
    (hq : ∀ r : Γ(X, U), r ∈ q.asIdeal ↔ X.presheaf.germ U _ (fromSpec_mem hU y) r ∈ Q)
    (hw : coheight (hU.fromSpec q) = 1)
    {a : X.presheaf.stalk (hU.fromSpec y)} (ha : a ≠ 0) :
    (a ∈ Q → 0 < Scheme.ord (algebraMap _ X.functionField a) (hU.fromSpec q)) ∧
    (a ∉ Q → Scheme.ord (algebraMap _ X.functionField a) (hU.fromSpec q) = 0) := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, fromSpec_mem hU y⟩
  have : y.asIdeal.IsPrime := y.isPrime
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec y)) y.asIdeal :=
    hU.isLocalization_stalk' y (fromSpec_mem hU y)
  have : Nonempty U := ⟨⟨_, fromSpec_mem hU y⟩⟩
  have hg : ∀ t : Γ(X, U), algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) t =
      X.presheaf.germ U _ (fromSpec_mem hU y) t := fun _ => rfl
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq y.asIdeal.primeCompl a
  have hsu := IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec y)) s
  have hsQ : algebraMap Γ(X, U) _ (s : Γ(X, U)) ∉ Q :=
    fun h => hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h hsu)
  have hsq : (s : Γ(X, U)) ∉ q.asIdeal := fun h => hsQ ((hq _).mp h)
  have hr0 : r ≠ 0 := by rintro rfl; exact ha (IsLocalization.mk'_zero _)
  have hspec := IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec y)) r s
  have hK := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField) hspec
  rw [map_mul, hg, hg, Scheme.algebraMap_germ_eq_germToFunctionField X (fromSpec_mem hU y),
    Scheme.algebraMap_germ_eq_germToFunctionField X (fromSpec_mem hU y)] at hK
  have hA : algebraMap (X.presheaf.stalk (hU.fromSpec y)) X.functionField
      (IsLocalization.mk' _ r s) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha
  have hS : X.germToFunctionField U (s : Γ(X, U)) ≠ 0 := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X (fromSpec_mem hU y)]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (germ_ne_zero _ (fun h => hsq (h ▸ q.asIdeal.zero_mem)))
  have hmul := Scheme.ord_mul (x := hU.fromSpec q) hA hS
  rw [hK, ord_germ_eq_zero _ ((fromSpec_mem_basicOpen_iff hU _ q).mpr hsq), add_zero] at hmul
  have hiff : IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec y)) r s ∈ Q ↔ r ∈ q.asIdeal := by
    rw [hq, ← hg, ← hspec]
    exact ⟨fun h => Q.mul_mem_right _ h, fun h => (hQ.mem_or_mem h).resolve_right hsQ⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← hmul]
    refine ord_germ_pos (fromSpec_mem hU q) hw hr0 ?_
    rw [fromSpec_mem_basicOpen_iff]
    exact not_not.mpr (hiff.mp h)
  · rw [← hmul]
    exact ord_germ_eq_zero _ ((fromSpec_mem_basicOpen_iff hU _ q).mpr (fun h' => h (hiff.mpr h')))

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_M =====
section

/-!
# S4-JacDivisors M (O14, step E1: rational maps into proper targets are defined in codimension one)
* `fromSpecStalkOfMem_specializes`: the stalk maps of a partial map are compatible with specialization.
* `mem_domain_of_valuationRing`: if `Y ⟶ S` satisfies the existence part of the valuative criterion (e.g. it is
  proper) and is locally of finite type, an `S`-partial map from an integral `X` is defined at every point whose
  stalk is a valuation ring.
* `valuationRing_stalk`: a codimension-one point with factorial stalk has a discrete valuation ring as stalk.
* `mem_domain_of_coheight_eq_one`: hence rational maps from a locally factorial `X` to a proper `S`-scheme are
  defined at all codimension-one points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

section

end

section

end

section
variable {X Y S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)

/-- E1 at codimension-one points of a locally factorial `X`. -/
theorem mem_domain_of_coheight_eq_one [IsIntegral X] [IsLocallyNoetherian X] [LocallyOfFiniteType sY]
    (hY : ValuativeCriterion.Existence sY) (f : X.PartialMap Y) (hf : f.hom ≫ sY = f.domain.ι ≫ sX)
    {z : X} (hz : coheight z = 1) [UniqueFactorizationMonoid (X.presheaf.stalk z)] :
    z ∈ f.toRationalMap.domain := by
  have := isDiscreteValuationRing_stalk hz
  exact mem_domain_of_valuationRing sX sY hY f hf z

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

variable {C P X : Scheme.{u}} [IsIntegral C] [IsIntegral P] [IsIntegral X]

variable (ℓ : C ⟶ P)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem fpull_det_eq (z : κ → (P ⟶ X)) (g : κ → κ → X.functionField)
    (hg : ∀ a l, ∃ w : X.presheaf.stalk ((ℓ ≫ z a) (genericPoint C)), algebraMap _ X.functionField w = g a l) :
    fpull ℓ (Matrix.of fun a l => fpull (z a) (g a l)).det =
      (Matrix.of fun a l => fpull (ℓ ≫ z a) (g a l)).det := by
  obtain ⟨v, h1, h2⟩ := fpull_det ℓ z g hg
  rw [← h1, fpull_algebraMap, h2]

end Gen

section Av

end Av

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

/-- The inductive construction: after `j` cuts the intersection lies in `⋃ closure {η}` with
`height η + j ≤ g`. -/
theorem gp_aux {α : Type*} (g : ℕ) (H : ℕ → α → Set X) (hHc : ∀ i a, IsClosed (H i a))
    (hH : ∀ i (S : Finset X), ∃ a, ∀ η ∈ S, η ∉ H i a)
    (S0 : Finset X) (hS0 : ∀ η ∈ S0, Order.height η ≤ g) :
    ∀ j ≤ g, ∃ a : ℕ → α, ∃ S : Finset X,
      (⋃ η ∈ S0, closure {η}) ∩ (⋂ i < j, H i (a i)) ⊆ ⋃ η ∈ S, closure {η} ∧
        ∀ η ∈ S, Order.height η + (j : ℕ∞) ≤ g := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨a0, -⟩ := hH 0 ∅
    exact ⟨fun _ => a0, S0, Set.inter_subset_left, fun η hη => by simpa using hS0 η hη⟩
  | succ j ih =>
    intro hj
    obtain ⟨a, S, hsub, hht⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨b, hb⟩ := hH j S
    obtain ⟨S', hsub', hht'⟩ := height_step S (H j b) (hHc j b) hb j g hht
    refine ⟨Function.update a j b, S', ?_, hht'⟩
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_iInter] at hx
    obtain ⟨hx0, hxi⟩ := hx
    refine hsub' ⟨hsub ⟨hx0, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter]
      intro i hi
      have := hxi i (Nat.lt_succ_of_lt hi)
      rwa [Function.update_of_ne (Nat.ne_of_lt hi)] at this
    · have := hxi j (Nat.lt_succ_self j)
      rwa [Function.update_self] at this

end RamanujanPetersson.IntersectA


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

/-- One translation moves finitely many points off a proper closed set. -/
theorem exists_good [IrreducibleSpace A.left] (S : Finset A.left) (D : Set A.left) (hD : IsClosed D)
    (hne : D ≠ Set.univ) : ∃ a, ∀ y ∈ S, (transl A a).left y ∉ D := by
  choose U hUo hUn hU using fun y => exists_open_good A y D hD hne
  obtain ⟨a, ha⟩ := exists_pt_mem A (⋂ y ∈ S, U y)
    (isOpen_biInter_finset fun y _ => hUo y).isLocallyClosed
    (nonempty_biInter_finset S U (fun y _ => hUo y) fun y _ => hUn y)
  exact ⟨a, fun y hy => hU y a (Set.mem_iInter₂.1 ha y hy)⟩

end Generic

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

/-- The fibre of the family over the point with coordinates `a0` is finite when `Zid A D a0` is. -/
theorem finite_fibre {g : ℕ} (D : Fin g → A.left.IdealSheafData)
    (a0 : Fin g → (𝟙_ (Over (Spec (.of k))) ⟶ A)) (ha0 : ((Zid A D a0).support : Set A.left).Finite) :
    (famP A D ⁻¹' {pt (Pw A g) (ptOf A g a0)}).Finite := by
  have hJ : (famI A D).comap (sec A (ptOf A g a0)).left = Zid A D a0 := by
    rw [comap_famI]
    congr 1
    funext i
    exact ptOf_proj A g a0 i
  have h := isPullback_fibre A D (ptOf A g a0)
  have : Finite ((famI A D).comap (sec A (ptOf A g a0)).left).subscheme := by
    refine Set.finite_univ_iff.mp (Set.Finite.of_finite_image ?_
      ((famI A D).comap (sec A (ptOf A g a0)).left).subschemeι.isClosedEmbedding.injective.injOn)
    rw [Set.image_univ, Scheme.IdealSheafData.range_subschemeι, hJ]
    exact ha0
  refine (Set.finite_range
    (((famI A D).comapIso (sec A (ptOf A g a0)).left).hom ≫ pullback.snd _ _)).subset ?_
  intro z hz
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := famP A D)
    (g := (ptOf A g a0).left) z (pt0 k) hz
  refine ⟨h.isoPullback.inv w, ?_⟩
  rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, hw]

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

/-- Finite over an integral locally Noetherian base. -/
theorem goodNbhd_of_isFinite {W T : Scheme.{u}} (q : W ⟶ T) [IsFinite q] [IsIntegral T]
    [IsLocallyNoetherian T] : GoodNbhd q := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  obtain ⟨R, u, hu, y, -⟩ := T.exists_Spec_apply_eq t
  haveI := hu
  haveI : Nonempty (Spec R) := ⟨y⟩
  haveI : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion u
  haveI : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion u
  exact GoodNbhd.of_isPullback (IsPullback.of_hasPullback q u)
    (goodNbhd_of_isAffine (pullback.snd q u))

end RamanujanPetersson.IntersectA


end

-- ===== S4.Def_RP_IntersectA =====
section

/-!
# S4-IntersectA: intersection numbers at generic translates (L31-L32)

`A` is an integral group scheme, proper over an algebraically closed field `k`, all of whose points
have height `≤ g`; `D : Fin g → A.left.IdealSheafData` are proper closed subschemes. For a `k`-point
`c` of `A^g`, `Zid A D (c ≫ proj A g ·)` is the intersection of the translates `D i · cᵢ`.

* `exists_inum` (L31-L32): there are `n` and a nonempty open `U ⊆ A^g` such that for every `k`-point
  `c ∈ U` the intersection is finite and has length `n` (generic flatness of the family `famP`).
* `inum A g hdim D hD` is this `n`, the intersection number `(D_1 ⋯ D_g)`; `inum_spec` and
  `inum_unique` (any nonempty open with a constant length gives `inum`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectA

open RamanujanPetersson.IsogDegA

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- Over the open image of a good neighbourhood, every fibre is finite of length `n`. -/
theorem fibre_of_goodNbhd {g : ℕ} (D : Fin g → A.left.IdealSheafData) {T W : Scheme.{u}}
    (j : T ⟶ (Pw A g).left) [IsOpenImmersion j] (i0 : W ⟶ (famI A D).subscheme) (q : W ⟶ T)
    (hsq : IsPullback i0 q (famP A D) j) [Flat q] [IsFinite q] (n : ℕ)
    (hn : ∀ t, q.finrank t = n) (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g)
    (hc : pt (Pw A g) c ∈ Set.range j) :
    ((Zid A D (fun i => c ≫ proj A g i)).support : Set A.left).Finite ∧
      len A (Zid A D (fun i => c ≫ proj A g i)) = n := by
  have H : Set.range c.left ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim (α := Spec (.of k)) x (pt0 k)]
    exact hc
  have s : IsPullback (((famI A D).comapIso (sec A c).left).hom ≫ pullback.snd _ _)
      (((famI A D).comap (sec A c).left).subschemeι ≫ A.hom) (famP A D)
      (IsOpenImmersion.lift j c.left H ≫ j) := by
    rw [IsOpenImmersion.lift_fac]
    exact isPullback_fibre A D c
  have S := IsPullback.of_right' s hsq
  have : IsFinite (((famI A D).comap (sec A c).left).subschemeι ≫ A.hom) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) S inferInstance
  rw [← comap_famI]
  refine ⟨?_, ?_⟩
  · have hf := (((famI A D).comap (sec A c).left).subschemeι ≫ A.hom).finite_preimage_singleton
      (pt0 k)
    have hu : (((famI A D).comap (sec A c).left).subschemeι ≫ A.hom) ⁻¹' {pt0 k} = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact Subsingleton.elim _ _
    rw [hu] at hf
    have := Set.finite_univ_iff.mp hf
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.finite_range _
  · show Scheme.Hom.finrank _ (pt0 k) = n
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ S (pt0 k)]
    exact hn _

end RamanujanPetersson.IntersectA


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

variable (O : X.Opens)

/-- The same in the stalks of the open part `C ∩ O`. -/
lemma nzd_germ_CO (W : X.affineOpens) {h : Γ(X, W)}
    (hh : ∀ p ∈ associatedPrimes Γ(X, W) (Γ(X, W) ⧸ C.ideal W), h ∉ p)
    (x : (COo C O).toScheme) (hx : x ∈ ιCO C O ⁻¹ᵁ (W : X.Opens)) :
    ∀ b : (COo C O).toScheme.presheaf.stalk x,
      (COo C O).toScheme.presheaf.germ _ x hx ((ιCO C O).app W h) * b = 0 → b = 0 := by
  intro b hb
  have hz : (COo C O).ι x ∈ C.subschemeι ⁻¹ᵁ (W : X.Opens) := hx
  have e1 : (COo C O).toScheme.presheaf.germ _ x hx ((ιCO C O).app W h) =
      (COo C O).ι.stalkMap x (C.subscheme.presheaf.germ _ _ hz (C.subschemeι.app W h)) := by
    rw [Scheme.Hom.germ_stalkMap_apply]; rfl
  let ψ := (asIso ((COo C O).ι.stalkMap x)).commRingCatIsoToRingEquiv
  obtain ⟨b', rfl⟩ : ∃ b', ψ b' = b := ψ.surjective b
  rw [e1] at hb
  have hb' : C.subscheme.presheaf.germ _ _ hz (C.subschemeι.app W h) * b' = 0 := by
    apply ψ.injective
    rw [map_mul, map_zero]
    exact hb
  rw [nzd_germ_subscheme C W hh _ hz b' hb', map_zero]

end NZD

section Chart

end Chart

section Len

end Len

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen7 =====
section

/-!
# S4-IntersectB, file Pen7: generic translates of a small configuration do not meet (L34, B4)

* `exists_empty_inter`: one cut more than the height bound empties an intersection.
* `mem_range_famP_iff`: a parameter lies in the image of the family exactly when the translated
  intersection is nonempty.
* `exists_open_empty`: if the slot-`0` support has height `< n`, generic translates of
  `X0, E 0, …, E (n-1)` have empty intersection.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section EmptyTop

end EmptyTop

section Empty

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- A parameter lies in the image of the family iff the translated intersection is nonempty. -/
theorem mem_range_famP_iff {g : ℕ} (D : Fin g → A.left.IdealSheafData)
    (c : 𝟙_ (Over (Spec (.of k))) ⟶ Pw A g) :
    pt (Pw A g) c ∈ Set.range (famP A D) ↔
      ((Zid A D (fun i => c ≫ proj A g i)).support : Set A.left).Nonempty := by
  have hP := RamanujanPetersson.IntersectA.isPullback_fibre A D c
  rw [← comap_famI, ← Scheme.IdealSheafData.range_subschemeι]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := famP A D) (g := c.left)
      w (pt0 k) hw
    exact ⟨_, hP.isoPullback.inv z, rfl⟩
  · rintro ⟨_, z, rfl⟩
    refine ⟨((((famI A D).comapIso (sec A c).left).hom ≫ pullback.snd _ _) z), ?_⟩
    rw [← Scheme.Hom.comp_apply, hP.w, Scheme.Hom.comp_apply]
    show c.left _ = c.left (pt0 k)
    exact congrArg (fun p : Spec (.of k) => c.left p) (@Subsingleton.elim (Spec (.of k)) _ _ _)

end Empty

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

variable (φ : A ⟶ A) [IsMonHom φ]

variable [IsAlgClosed k] [IsProper A.hom]

/-- One quasi-finite point makes `φ` locally quasi-finite. -/
theorem locallyQuasiFinite_of_quasiFiniteAt (x₀ : A.left) (h₀ : φ.left.QuasiFiniteAt x₀) :
    LocallyQuasiFinite φ.left := by
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  have hQ : IsOpen {x | φ.left.QuasiFiniteAt x} := φ.left.isOpen_quasiFiniteAt
  obtain ⟨x₁, hx₁Q, hx₁⟩ := nonempty_inter_closedPoints ⟨x₀, h₀⟩ hQ.isLocallyClosed
  have hcl : ∀ z : A.left, IsClosed {z} → φ.left.QuasiFiniteAt z := fun z hz ↦ by
    obtain ⟨a, rfl⟩ := exists_transl_eq A x₁ z hx₁ hz
    exact (quasiFiniteAt_transl_iff A φ a x₁).2 hx₁Q
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  refine top_le_iff.1 fun x _ ↦ Scheme.Hom.mem_quasiFiniteLocus.2 ?_
  by_contra hx
  obtain ⟨z, hzQ, hz⟩ := nonempty_inter_closedPoints (Z := {x | ¬ φ.left.QuasiFiniteAt x}) ⟨x, hx⟩
    hQ.isClosed_compl.isLocallyClosed
  exact hzQ (hcl z hz)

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

/-- `K(A)` is finite over `φ^* K(A)`. -/
theorem ffMap_finite [IsIntegral A.left] [LocallyOfFiniteType A.hom] (φ : A ⟶ A)
    [IsDominant φ.left] : (ffMap φ.left).hom.Finite := by
  letI i : Algebra k A.left.functionField := (kMap A).toAlgebra
  haveI hE : Algebra.EssFiniteType k A.left.functionField := essFiniteType_kMap A
  have hT := @IsScalarTower.of_algebraMap_eq' k A.left.functionField A.left.functionField _ _ _
    i (ffAlgebra φ.left) i (ffMap_comp_kMap A φ).symm
  exact @finiteDimensional_of_algEquiv k _ _ _ _ _ i i (ffAlgebra φ.left) hT
    (AlgEquiv.refl) hE

end Variety

end RamanujanPetersson.IsogDegA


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

/-- Multiplicativity of the degree, including the non-dominant cases. -/
theorem degree_comp_of_lqf {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIntegral X]
    [IsIntegral Y] [IsIntegral Z] (hg : IsDominant g → LocallyQuasiFinite g) :
    degree (f ≫ g) = degree f * degree g := by
  by_cases hfg : IsDominant (f ≫ g)
  · have : IsDominant g := IsDominant.of_comp (f := f) (g := g)
    have := hg this
    have := isDominant_of_comp f g
    exact degree_comp f g
  · rw [degree_of_not_isDominant _ hfg]
    by_cases hgd : IsDominant g
    · have hf : ¬ IsDominant f := fun _ ↦ hfg inferInstance
      rw [degree_of_not_isDominant _ hf, zero_mul]
    · rw [degree_of_not_isDominant _ hgd, mul_zero]

section Variety

end Variety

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

/-- The tangent space of `A` at the identity. -/
noncomputable def Tan : Subgroup (DS k ⟶ A) := (resι A).ker

variable {A}

theorem tan_spec (t : Tan A) : ι0 k ≫ t.1 = 1 := MonoidHom.mem_ker.1 t.2

/-- The differential of a homomorphism at the identity. -/
noncomputable def dφ (φ : A ⟶ A) [IsMonHom φ] : Tan A →* Tan A where
  toFun t := ⟨t.1 ≫ φ, MonoidHom.mem_ker.2 (by
    show ι0 k ≫ t.1 ≫ φ = 1
    rw [← Category.assoc, tan_spec, MonObj.one_comp])⟩
  map_one' := Subtype.ext (MonObj.one_comp _)
  map_mul' t s := Subtype.ext (MonObj.mul_comp _ _ _)

theorem exists_tvec (t : Tan A) :
    ∃ g : A.left.presheaf.stalk (pt A 1) ⟶ CommRingCat.of (DualNumber k),
      IsLocalHom g.hom ∧ Spec.map g ≫ A.left.fromSpecStalk (pt A 1) = t.1.left :=
  exists_stalkLift (R := CommRingCat.of (DualNumber k)) t.1.left (left_closedPoint A t.1 (tan_spec t))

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

theorem homOfMap_comp (f : M →ₗ[k] N) (g : L →ₗ[k] M) :
    homOfMap k f ≫ homOfMap k g = homOfMap k (f ∘ₗ g) := by
  apply Over.OverMorphism.ext
  change Spec.map (mapC k f) ≫ Spec.map (mapC k g) = Spec.map (mapC k (f ∘ₗ g))
  rw [← Spec.map_comp]
  congr 1
  ext x <;> simp

theorem homOfMap_id : homOfMap k (LinearMap.id : M →ₗ[k] M) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (mapC k LinearMap.id) = 𝟙 _
  rw [← Spec.map_id]
  congr 1
  ext x <;> simp

theorem homOfMap_zero : homOfMap k (0 : k →ₗ[k] k) = toUnit (DS k) ≫ ι0 k := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, toUnit_left_DS]
  change Spec.map (mapC k 0) = Spec.map _ ≫ Spec.map (fstC k)
  rw [← Spec.map_comp]
  congr 1
  ext x <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

end Maps

section GroupLaw

end GroupLaw

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_ThetaCube_Proj =====
section

/-!
# S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)

For an abelian variety `A` (proper integral group object over an algebraically closed field) with
factorial stalks, an endomorphism `φ`, a point `b` and an effective Weil divisor `D` whose support
avoids the image of the generic point under `φ ≫ transl b`:
* `cpull_mem_weilDivisors`: the Cartier pull-back of a Weil divisor is a Weil divisor.
* `iform_cpull_comp`: `((φ ≫ τ_b)^* D)^g = deg φ · (D^g)` (projection formula, `deg φ = 0` if not dominant).
* `iform_cpull_transl`: `((τ_b)^* D)^g = (D^g)`.
* `iform_Theta_pos`: `0 < (Θ^g)` on the Jacobian.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB RamanujanPetersson.IntersectC RamanujanPetersson.ThetaSquare

universe u

section Weil

end Weil

section Proj

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left] [IsLocallyNoetherian A.left]
  [∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x)]

omit [IsAlgClosed k] [GrpObj A] [IsLocallyNoetherian A.left] [∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x)] in
lemma support_effI_ne_top_of_weil (D : AlgebraicCycle A.left ℤ) (hD : D ∈ weilDivisors A.left) :
    (effI D).support ≠ ⊤ := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  exact support_effI_ne_top D hD (support_finite_of_compact D)

end Proj

section Theta

open Polynomial
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

end Theta

end RamanujanPetersson.ThetaCube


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

theorem polyEnd_add (π : A ⟶ A) (F G : ℤ[X]) :
    polyEnd π (F + G) = polyEnd π F * polyEnd π G := by
  unfold polyEnd
  rw [Polynomial.toFinsupp_add, AddMonoidAlgebra.coeff_add]
  exact Finsupp.prod_add_index' (fun n ↦ zpow_zero _) (fun n a b ↦ zpow_add _ a b)

theorem polyEnd_monomial (π : A ⟶ A) (n : ℕ) (c : ℤ) :
    polyEnd π (monomial n c) = piter π n ^ c := by
  unfold polyEnd
  rw [Polynomial.toFinsupp_monomial, AddMonoidAlgebra.coeff_single]
  exact Finsupp.prod_single_index (zpow_zero _)

/-- `t ≫ π = 1` gives `t ≫ F(π) = t ^ F(0)`. -/
theorem comp_polyEnd {X : Over (Spec (.of k))} (π : A ⟶ A) [IsMonHom π] (t : X ⟶ A)
    (ht : t ≫ π = 1) (F : ℤ[X]) : t ≫ polyEnd π F = t ^ F.coeff 0 := by
  let P : (A ⟶ A) →* (X ⟶ A) := MonoidHom.mk' (fun g ↦ t ≫ g) (MonObj.comp_mul t)
  have e : t ≫ polyEnd π F = P (polyEnd π F) := rfl
  rw [e]
  unfold polyEnd Finsupp.prod
  rw [map_prod, Finset.prod_eq_single 0]
  · show t ≫ piter π 0 ^ F.toFinsupp.coeff 0 = _
    rw [GrpObj.comp_zpow, Polynomial.toFinsupp_apply]
    rfl
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    show t ≫ piter π (m + 1) ^ F.toFinsupp.coeff (m + 1) = 1
    rw [GrpObj.comp_zpow, comp_piter π t ht, one_zpow]
  · intro h0
    rw [Finsupp.notMem_support_iff.1 h0]
    exact (congrArg P (zpow_zero (piter π 0))).trans (map_one P)

end Poly

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_ThetaCube_Deg =====
section

/-!
# S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor

* `polyEnd_one`: `1(π) = 𝟙`.
* `exists_avoid`, `cTh P0 hg φ := (φ ≫ τ_b)^* Θ` for a translate `b` whose image avoids `Θ`.
* `iform_cTh`: `(cTh φ)^g = deg φ · (Θ^g)`.
* `formTh g hdim`: the intersection form as a multilinear map (`DegPoly.formOfAdd` of `iform`).
* `hD_Th`, `hproj_Th`: the hypotheses `hD` and `hproj` of `DegPoly.degreeDataOfQuad` for
  `c G := cTh (polyEnd π G)` and `deg G := degree (polyEnd π G).left`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Poly

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

theorem polyEnd_one (π : A ⟶ A) : IsogDegB.polyEnd π 1 = 𝟙 A := by
  rw [← Polynomial.monomial_zero_one, IsogDegB.polyEnd_monomial, zpow_one]
  rfl

end Poly

section Theta

end Theta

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

/-- Finitely many points: one `x` with `k[x] + P^n = B` at every point of `T`, for every `n`. -/
theorem exists_coord [Infinite k] (hB : ¬ IsField B) (T : Finset (B →ₐ[k] k)) :
    ∃ x : B, ∀ n : ℕ, ∀ b : B, ∃ p : k[X], ∀ φ ∈ T, b - aeval x p ∈ RingHom.ker φ ^ n := by
  classical
  let c : (B →ₐ[k] k) → k := fun φ =>
    if h : φ ∈ T then Infinite.natEmbedding k (T.equivFin ⟨φ, h⟩ : ℕ) else 0
  have hc : ∀ φ ∈ T, ∀ ψ ∈ T, c φ = c ψ → φ = ψ := by
    intro φ hφ ψ hψ h
    simp only [c, dif_pos hφ, dif_pos hψ] at h
    have h1 := T.equivFin.injective (Fin.ext ((Infinite.natEmbedding k).injective h))
    exact congrArg Subtype.val h1
  have hπ : ∀ φ : B →ₐ[k] k, ∃ π ∈ RingHom.ker φ, π ∉ RingHom.ker φ ^ 2 := by
    intro φ
    have hm := ker_isMaximal φ
    have hP : RingHom.ker φ ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm hB
    have hlt : RingHom.ker φ ^ 2 < RingHom.ker φ ^ 1 :=
      Ideal.pow_right_strictAnti _ hP hm.ne_top (by norm_num)
    rw [pow_one] at hlt
    obtain ⟨π, h1, h2⟩ := SetLike.exists_of_lt hlt
    exact ⟨π, h1, h2⟩
  choose π hπP hπ2 using hπ
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun φ => RingHom.ker φ) (fun _ => 2)
    (fun φ _ => Ideal.prime_of_isPrime (Ring.ne_bot_of_isMaximal_of_not_isField (ker_isMaximal φ) hB)
      (ker_isMaximal φ).isPrime)
    (fun φ _ ψ _ hne h => hne (algHom_eq_of_ker_eq h))
    (fun φ => algebraMap k B (c φ.1) + π φ.1)
  have hx' : ∀ φ ∈ T, x - (algebraMap k B (c φ) + π φ) ∈ RingHom.ker φ ^ 2 := fun φ hφ => hx φ hφ
  have hxφ : ∀ φ ∈ T, φ x = c φ := by
    intro φ hφ
    have h' : x - (algebraMap k B (c φ) + π φ) ∈ RingHom.ker φ := Ideal.pow_le_self (by norm_num) (hx' φ hφ)
    rw [RingHom.mem_ker, map_sub, map_add, AlgHom.commutes, (RingHom.mem_ker).1 (hπP φ)] at h'
    simpa [sub_eq_zero] using h'
  have hunif : ∀ φ ∈ T, x - algebraMap k B (φ x) ∉ RingHom.ker φ ^ 2 := by
    intro φ hφ hmem
    apply hπ2 φ
    have h1 := sub_mem hmem (hx' φ hφ)
    rw [hxφ φ hφ] at h1
    convert h1 using 1
    ring
  refine ⟨x, fun n b => ?_⟩
  choose p hp using fun φ : T => exists_poly_single φ.1 x (hunif φ.1 φ.2) n b
  have hcop : Pairwise (Function.onFun IsCoprime fun φ : T => Ideal.span {((X : k[X]) - C (c φ.1)) ^ n}) := by
    intro φ ψ hne
    rw [Function.onFun, Ideal.isCoprime_span_singleton_iff]
    apply IsCoprime.pow
    apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    intro h
    exact hne (Subtype.ext (hc _ φ.2 _ ψ.2 h))
  obtain ⟨q, hq⟩ := Ideal.exists_forall_sub_mem_ideal hcop p
  refine ⟨q, fun φ hφ => ?_⟩
  have h1 := hp ⟨φ, hφ⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hq ⟨φ, hφ⟩)
  have h2 : aeval x q - aeval x (p ⟨φ, hφ⟩) ∈ RingHom.ker φ ^ n := by
    rw [← map_sub, ← hr, map_mul, map_pow, map_sub, aeval_X, aeval_C, ← hxφ φ hφ]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (sub_algebraMap_mem_ker φ x) n)
  have h3 := sub_mem h1 h2
  convert h3 using 1
  ring

end Coord

end RamanujanPetersson.JacSym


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

theorem polar_self (hQ0 : Q 0 = 0)
    (hcube : ∀ a b e : R, Q (a + b + e) - Q (a + b) - Q (a + e) - Q (b + e) + Q a + Q b + Q e = 0)
    (hsym : ∀ a, Q (-a) = Q a) (a : R) : polar Q a a = (2 : ℤ) • Q a := by
  have h1 : polar Q (-a) a = -polar Q a a := (polarHom hQ0 hcube a).map_neg a
  have h2 : polar Q (-a) a = Q 0 - Q (-a) - Q a := by simp only [polar, neg_add_cancel]
  rw [hQ0, hsym] at h2
  have h3 : polar Q a a = -(0 - Q a - Q a) := by rw [← h2, h1, neg_neg]
  rw [h3, two_smul]
  abel

end Quad

end RamanujanPetersson.DegPoly


end

-- ===== S4.Def_RP_JacFrob_TanG =====
section

/-!
# S4-JacFrob, part TanG: the differential of `mor φ` (generic)

For `φ : S_g →ₐ S_g` with `φ u0 ≠ 0` and `W = jX0(D(φ u0)) ⊆ J`:
* `eJ_over`: `eJ φ` lies over `Spec K` via `Spec (algebraMap K BRing)`;
* `exists_lift_DS`: a `K[ε]`-point of `J` whose closed point lies in `W` comes from a `K`-algebra map `BRing φ → K[ε]`;
* `comp_mor_const`: if every `f : BRing φ →ₐ[K] K[ε]` kills the `ε`-part of `φ(S_g)`, such a point composed with
  `mor φ` is constant;
* `tan_eq_one_of_const`: a constant tangent vector is `1`;
* **`dφ_eq_one`**: then `dψ = 1` for `ψ = mor φ · (translation)` a homomorphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section TanG

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem tan_eq_one_of_const {A : Over (Spec (.of K))} [GrpObj A] (t : IsogDegB.Tan A)
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ A) (h : t.1 = toUnit _ ≫ e) : t = 1 := by
  have he : e = 1 := by
    rw [← IsogDegB.tan_spec t, h, ← Category.assoc, toUnit_unique (IsogDegB.ι0 K ≫ toUnit _) (𝟙 _),
      Category.id_comp]
  exact Subtype.ext (h.trans (by rw [he, MonObj.comp_one]; rfl))

end TanG

end RamanujanPetersson.JacFrob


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

theorem charPoly_coeff_top : D.charPoly.coeff (2 * g) = 1 := by
  set a : ℤ := 2 ^ (2 * g) with ha
  set T : ℚ[X] := D.polyOf (-X) (a : ℤ[X]) with hT
  have hTeval : ∀ b : ℤ, T.eval (b : ℚ) = (D.deg ((a : ℤ[X]) - (b : ℤ[X]) * X) : ℚ) := by
    intro b
    rw [hT, polyOf_eval]
    congr 2
    rw [zsmul_eq_mul]; ring
  have hTV : T = D.homPoly (a : ℚ) := by
    apply eq_of_degree_sub_lt_of_eval_finset_eq ((range (2 * g + 1)).image fun j => ((2 : ℚ) ^ j))
    · rw [Finset.card_image_of_injective _ (pow_right_injective₀ (by norm_num) (by norm_num))]
      rw [card_range]
      refine (degree_sub_le _ _).trans_lt ?_
      refine max_lt ?_ ?_
      · exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (D.polyOf_natDegree_le _ _))).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
      · exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (D.homPoly_natDegree_le _))).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' : j ≤ 2 * g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hab : a = 2 ^ j * 2 ^ (2 * g - j) := by rw [ha, ← pow_add, Nat.add_sub_cancel' hj']
      have h1 := hTeval (2 ^ j)
      have h2 := D.deg_mul_sub (2 ^ j) (2 ^ (2 * g - j))
      rw [← hab] at h2
      push_cast at h1 h2
      rw [h1, h2, show ((a : ℤ) : ℚ) = (2 : ℚ) ^ j * 2 ^ (2 * g - j) by rw [hab]; push_cast; ring,
        homPoly_eval_mul]
  have h0 := congrArg (fun P : ℚ[X] => P.eval 0) hTV
  rw [homPoly_eval_zero, show (0 : ℚ) = ((0 : ℤ) : ℚ) by simp, hTeval] at h0
  simp only [Int.cast_zero, zero_mul, sub_zero] at h0
  rw [D.deg_intCast, natAbs_pow_cast] at h0
  have hane : ((a : ℤ) : ℚ) ^ (2 * g) ≠ 0 := pow_ne_zero _ (by rw [ha]; positivity)
  have := mul_right_cancel₀ hane (h0.symm.trans (one_mul _).symm)
  exact this

section Roots

end Roots

end DegreeData

end RamanujanPetersson.JacAlg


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

theorem linearMap_det_aeval_eq_resultant {R : Type*} [CommRing R] [IsDomain R] {T : Type*}
    [AddCommGroup T] [Module R T] [Module.Free R T] [Module.Finite R T] (M : Module.End R T)
    (F : R[X]) :
    LinearMap.det (aeval M F) = resultant M.charpoly F (Module.finrank R T) F.natDegree := by
  let b := Module.Free.chooseBasis R T
  have hM : LinearMap.toMatrix b b (aeval M F) = aeval (LinearMap.toMatrix b b M) F := by
    have h := aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b) M F
    have he : ∀ f : Module.End R T, LinearMap.toMatrixAlgEquiv b f = LinearMap.toMatrix b b f :=
      fun f => Matrix.ext fun i j => by
        simp [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
    rw [he, he] at h
    exact h.symm
  rw [← LinearMap.det_toMatrix b, ← LinearMap.charpoly_toMatrix M b,
    Module.finrank_eq_card_chooseBasisIndex, hM, det_aeval_eq_resultant]

end Det

section Field

end Field

section Ultra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- **Milne Lemma 10.21 (resultant form).** Monic polynomials over an ultrametric nontrivially normed field
with `‖Res(P, G)‖ = ‖Res(Q, G)‖` for all `G` are equal. -/
theorem eq_of_norm_resultant_eq {P Q : K[X]} (hP : P.Monic) (hQ : Q.Monic)
    (H : ∀ G : K[X], ‖resultant P G‖ = ‖resultant Q G‖) : P = Q := by
  classical
  -- equal multiplicity of every monic irreducible factor
  have key : ∀ φ : K[X], φ.Monic → Irreducible φ → ∀ (d e : ℕ) (P₁ Q₁ : K[X]), P = φ ^ d * P₁ →
      ¬ φ ∣ P₁ → Q = φ ^ e * Q₁ → ¬ φ ∣ Q₁ → d = e := by
    intro φ hφ hirr d e P₁ Q₁ hPd hP₁ hQe hQ₁
    obtain ⟨A, hA, δ, hδ, hPn⟩ := exists_norm_resultant_add_C hP hφ hirr hPd hP₁
    obtain ⟨B, hB, δ', hδ', hQn⟩ := exists_norm_resultant_add_C hQ hφ hirr hQe hQ₁
    obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt K (lt_min (lt_min hδ hδ') one_pos)
    have hc1 : ‖c‖ < 1 := hc.trans_le (min_le_right _ _)
    have hcδ : ‖c‖ < δ := hc.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hcδ' : ‖c‖ < δ' := hc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hc2 : ‖c ^ 2‖ ≤ ‖c‖ := by
      rw [norm_pow, sq]; exact mul_le_of_le_one_left hc0.le hc1.le
    have h1 := H (φ + C c)
    rw [hPn c hcδ, hQn c hcδ'] at h1
    have h2 := H (φ + C (c ^ 2))
    rw [hPn _ (hc2.trans_lt hcδ), hQn _ (hc2.trans_lt hcδ'), norm_pow, ← pow_mul, ← pow_mul] at h2
    set x := ‖c‖
    set a := φ.natDegree * d
    set b := φ.natDegree * e
    -- h1 : x^a A = x^b B,  h2 : x^(2a) A = x^(2b) B
    have h3 : x ^ (2 * b) * B = x ^ (a + b) * B := by
      rw [← h2, two_mul, pow_add, mul_assoc, h1, ← mul_assoc, ← pow_add]
    have h4 : 2 * b = a + b := pow_right_injective₀ hc0 hc1.ne (mul_right_cancel₀ hB.ne' h3)
    have hab : a = b := by omega
    exact Nat.eq_of_mul_eq_mul_left (Irreducible.natDegree_pos hirr) hab
  -- equal normalized factors
  have hcount : ∀ φ ∈ normalizedFactors P ∪ normalizedFactors Q,
      (normalizedFactors P).count φ = (normalizedFactors Q).count φ := by
    intro φ hmem
    have hmem' : φ ∈ normalizedFactors P ∨ φ ∈ normalizedFactors Q := Multiset.mem_union.mp hmem
    have hirr : Irreducible φ := by
      rcases hmem' with h | h <;> exact irreducible_of_normalized_factor φ h
    have hnorm : normalize φ = φ := by
      rcases hmem' with h | h <;> exact normalize_normalized_factor φ h
    have hφ : φ.Monic := hnorm ▸ monic_normalize hirr.ne_zero
    have hfin : ∀ S : K[X], S ≠ 0 → FiniteMultiplicity φ S := fun S hS =>
      finiteMultiplicity_of_degree_pos_of_monic (degree_pos_of_irreducible hirr) hφ hS
    obtain ⟨P₁, hPd, hP₁⟩ := (hfin P hP.ne_zero).exists_eq_pow_mul_and_not_dvd
    obtain ⟨Q₁, hQe, hQ₁⟩ := (hfin Q hQ.ne_zero).exists_eq_pow_mul_and_not_dvd
    rw [count_normalizedFactors_of_decomp hirr hnorm hPd hP₁,
      count_normalizedFactors_of_decomp hirr hnorm hQe hQ₁]
    exact key φ hφ hirr _ _ P₁ Q₁ hPd hP₁ hQe hQ₁
  have hnf : normalizedFactors P = normalizedFactors Q := by
    ext φ
    by_cases hmem : φ ∈ normalizedFactors P ∪ normalizedFactors Q
    · exact hcount φ hmem
    · rw [Multiset.mem_union, not_or] at hmem
      rw [Multiset.count_eq_zero.mpr hmem.1, Multiset.count_eq_zero.mpr hmem.2]
  have hassoc : Associated P Q :=
    (prod_normalizedFactors hP.ne_zero).symm.trans (hnf ▸ prod_normalizedFactors hQ.ne_zero)
  exact eq_of_monic_of_associated hP hQ hassoc

end Ultra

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

theorem isTateMat_zero :
    IsTateMat hdiv b1 hb1 (0 : AddMonoid.End G) (0 : Matrix (Fin s) (Fin s) ℤ_[l]) := by
  have h := (isTateMat_one hdiv b1 hb1).sub hdiv b1 hb1 (isTateMat_one hdiv b1 hb1)
  rwa [sub_self, sub_self] at h

theorem h1span_of_card (hinj : Function.Injective (tateMap hdiv b1 hb1 1)) [Finite {x : G // l • x = 0}]
    (hcard : Nat.card {x : G // l • x = 0} ≤ l ^ s) :
    ∀ x : G, l • x = 0 → ∃ d : Fin s → ℤ, ∑ i, d i • b1 i = x := by
  let f : (Fin s → ZMod (l ^ 1)) → {x : G // l • x = 0} := fun cb =>
    ⟨tateMap hdiv b1 hb1 1 cb, by simpa using tateMap_smul_eq_zero hdiv b1 hb1 1 cb⟩
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  have hle : Nat.card {x : G // l • x = 0} ≤ Nat.card (Fin s → ZMod (l ^ 1)) := by
    simpa [Nat.card_fun, Nat.card_zmod] using hcard
  intro x hx
  obtain ⟨cb, hcb⟩ := (hf.bijective_of_nat_card_le hle).2 ⟨x, hx⟩
  obtain ⟨c, rfl⟩ := exists_intCast cb
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hcb
  simp only [f] at this
  rwa [tateMap_intCast, tateBasis_one] at this

end Gen

section Spec

end Spec

end RamanujanPetersson.CoreB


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

theorem intClEquiv_val (L : IntermediateField K (AlgebraicClosure K)) (x : integralClosure S L) :
    ((intClEquiv R S K L x : L)) = (x : L) := rfl

theorem intClEquiv_smul (L : IntermediateField K (AlgebraicClosure K)) (σ : L ≃ₐ[K] L)
    (y : integralClosure S L) : intClEquiv R S K L (σ • y) = σ • intClEquiv R S K L y :=
  Subtype.ext rfl

theorem isUnramifiedSub_iff_tower (L : IntermediateField K (AlgebraicClosure K)) :
    IsUnramifiedSub S K L ↔ IsUnramifiedSub R K L :=
  inertia_eq_bot_iff_of_equiv (intClEquiv R S K L) (intClEquiv_smul R S K L)

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

end Apps

end

end Lefschetz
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

theorem phi0_tmul (c : Z1 (regRep Λ π) Γ) (m : M) (g : Γ) :
    (phi0 π Γ τ (c ⊗ₜ m) : Γ → M) g = τ.asAlgebraHom ((c : Γ → MonoidAlgebra Λ Gf) g) m := rfl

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

theorem piRep_apply (g : G) (f : ι → MonoidAlgebra Λ Gf) (i : ι) :
    piRep Λ π ι g f i = regRep Λ π g (f i) := rfl

theorem isOpen_piRep_ker (hπ : IsOpen (π.ker : Set G)) : IsOpen ((piRep Λ π ι).ker : Set G) := by
  refine Subgroup.isOpen_mono (fun g hg => ?_) hπ
  rw [MonoidHom.mem_ker] at hg ⊢
  refine LinearMap.ext fun f => funext fun i => ?_
  show single (π g) 1 * f i = f i
  rw [hg, ← one_def, one_mul]

/-- The `i`-th coordinate of a cocycle with values in `ι → Λ[Gf]`. -/
def projZ1 (i : ι) : Z1 (piRep Λ π ι) Γ →ₗ[Λ] Z1 (regRep Λ π) Γ :=
  z1Map (piRep Λ π ι) (regRep Λ π) Γ
    (LinearMap.proj i : (ι → MonoidAlgebra Λ Gf) →ₗ[Λ] MonoidAlgebra Λ Gf) (fun _ _ => rfl)

theorem projZ1_apply (i : ι) (c : Z1 (piRep Λ π ι) Γ) (g : Γ) :
    (projZ1 π Γ ι i c : Γ → MonoidAlgebra Λ Gf) g = (c : Γ → ι → MonoidAlgebra Λ Gf) g i := rfl

theorem single_regRep [DecidableEq ι] (i : ι) (g : G) (a : MonoidAlgebra Λ Gf) :
    LinearMap.single Λ (fun _ : ι => MonoidAlgebra Λ Gf) i (regRep Λ π g a) =
      piRep Λ π ι g (LinearMap.single Λ (fun _ : ι => MonoidAlgebra Λ Gf) i a) := by
  refine funext fun j => ?_
  rw [piRep_apply, LinearMap.single_apply, LinearMap.single_apply]
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

end Pi

section QMap

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

/-- `(a_m)_m ↦ Σ_m a_m · m`. -/
def qMap [Fintype M] : (M → MonoidAlgebra Λ Gf) →ₗ[Λ] M :=
  ∑ m : M, ((LinearMap.applyₗ m).comp τ.asAlgebraHom.toLinearMap).comp
    (LinearMap.proj m : (M → MonoidAlgebra Λ Gf) →ₗ[Λ] MonoidAlgebra Λ Gf)

end QMap

section Comb

variable {ι ι' : Type} [Fintype ι]

/-- `(d_i)_i ↦ Σ_i d_i v_i` (left multiplication in each coordinate). -/
def combMap (v : ι → ι' → MonoidAlgebra Λ Gf) :
    (ι → MonoidAlgebra Λ Gf) →ₗ[Λ] (ι' → MonoidAlgebra Λ Gf) :=
  LinearMap.pi fun j => ∑ i, (LinearMap.mulRight Λ (v i j)).comp
    (LinearMap.proj i : (ι → MonoidAlgebra Λ Gf) →ₗ[Λ] MonoidAlgebra Λ Gf)

end Comb

section Iso

variable {M : Type} [AddCommGroup M] [Module Λ M]

variable (Λ M) in
/-- `(c_m)_m ↦ Σ_m c_m ⊗ m`. -/
def Theta [Fintype M] : (M → Z1 (regRep Λ π) Γ) →ₗ[Λ] Z1 (regRep Λ π) Γ ⊗[Λ] M :=
  ∑ m : M, (TensorProduct.mk Λ (Z1 (regRep Λ π) Γ) M).flip m ∘ₗ
    (LinearMap.proj m : (M → Z1 (regRep Λ π) Γ) →ₗ[Λ] Z1 (regRep Λ π) Γ)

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k G M) (σ : Representation k G N) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

variable (hρ : IsOpen (ρ.ker : Set G)) (hσ : IsOpen (σ.ker : Set G))

theorem cx1_apply (p : Z1 ρ Γ × (S → M)) (s : S) (g : ↥(Γ ⊓ I s)) :
    (cx1 ρ Γ I hρ p s : ↥(Γ ⊓ I s) → M) g = (p.1 : Γ → M) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ - (ρ g (p.2 s) - p.2 s) := rfl

theorem cx1_comp_cx0 : cx1 ρ Γ I hρ ∘ₗ cx0 ρ Γ S hρ = 0 :=
  LinearMap.ext fun _ => funext fun _ => Subtype.ext (funext fun _ => sub_self _)

variable (q : M →ₗ[k] N) (hq : ∀ (g : G) (m : M), q (ρ g m) = σ g (q m))

theorem cx1_natural : cx1 σ Γ I hσ ∘ₗ K1map ρ σ Γ q hq = K2map ρ σ Γ I q hq ∘ₗ cx1 ρ Γ I hρ :=
  LinearMap.ext fun p => funext fun s => Subtype.ext (funext fun g => by
    show q ((p.1 : Γ → M) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩) - (σ g (q (p.2 s)) - q (p.2 s)) =
      q ((p.1 : Γ → M) ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ - (ρ g (p.2 s) - p.2 s))
    rw [map_sub, map_sub, hq])

end Generic

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  (hπ : IsOpen (π.ker : Set G))

variable (Λ) in
/-- `d¹ : P¹ → P²`. -/
def d1 : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf) →ₗ[Λ] ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) :=
  cx1 (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)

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

instance instFiniteTri [Module.Finite R V0] [Module.Finite R V1] [Module.Finite R V2] :
    ∀ i, Module.Finite R (Tri V0 V1 V2 i)
  | 0 => inferInstanceAs (Module.Finite R V0)
  | 1 => inferInstanceAs (Module.Finite R V1)
  | 2 => inferInstanceAs (Module.Finite R V2)
  | _ + 3 => inferInstanceAs (Module.Finite R PUnit)

variable {G : Type} [Group G] {V0 V1 V2}

/-- The representation on `Tri V0 V1 V2` (trivial on the zero terms). -/
def triRep (ρ0 : Representation R G V0) (ρ1 : Representation R G V1) (ρ2 : Representation R G V2) :
    ∀ i, Representation R G (Tri V0 V1 V2 i)
  | 0 => ρ0
  | 1 => ρ1
  | 2 => ρ2
  | _ + 3 => Representation.trivial R G PUnit

variable [Fintype G]

theorem isProj_trivial_punit : IsProj (Representation.trivial R G PUnit) :=
  ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩

end Tri

section Local

end Local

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

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}

/-- **Relative Higman criterion.** If `P` is projective over `R[S]` and `[G : S]` is invertible
in `R`, then `P` is projective over `R[G]`, with Higman datum `[G : S]⁻¹ • E_S`. -/
theorem IsHigman.of_subgroup (S : Subgroup G) [Fintype S] {E : P →ₗ[R] P}
    (hE : IsHigman (ρ.comp S.subtype) E) {u : R} (hu : u * (S.index : R) = 1) :
    IsHigman ρ (u • E) := by
  classical
  have hE' : ∀ v : P, ∑ s : S, ρ s (E (ρ (s : G)⁻¹ v)) = v := fun v => by
    have h := LinearMap.congr_fun hE v
    simpa [LinearMap.sum_apply] using h
  let e : ∀ q : G ⧸ S, {g : G // (g : G ⧸ S) = q} ≃ S := fun q =>
    { toFun := fun g => ⟨q.out⁻¹ * g, by
        exact QuotientGroup.eq.1 ((QuotientGroup.out_eq' q).trans g.2.symm)⟩
      invFun := fun s => ⟨q.out * s, by
        rw [QuotientGroup.mk_mul_of_mem _ s.2, QuotientGroup.out_eq']⟩
      left_inv := fun g => Subtype.ext (by simp)
      right_inv := fun s => Subtype.ext (by simp) }
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    LinearMap.id_apply]
  rw [← Finset.smul_sum]
  have hsum : ∑ g : G, ρ g (E (ρ g⁻¹ v)) = (S.index : R) • v := by
    calc ∑ g : G, ρ g (E (ρ g⁻¹ v))
        = ∑ q : G ⧸ S, ∑ g : {g : G // (g : G ⧸ S) = q}, ρ (g : G) (E (ρ (g : G)⁻¹ v)) :=
          (Fintype.sum_fiberwise (fun g : G => (g : G ⧸ S)) (fun g => ρ g (E (ρ g⁻¹ v)))).symm
      _ = ∑ q : G ⧸ S, ∑ s : S, ρ (q.out * (s : G)) (E (ρ (q.out * (s : G))⁻¹ v)) := by
          refine Finset.sum_congr rfl fun q _ => Fintype.sum_equiv (e q) _ _ fun g => ?_
          simp [e]
      _ = ∑ _q : G ⧸ S, v := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have h1 : ∀ s : S, ρ (q.out * (s : G)) (E (ρ (q.out * (s : G))⁻¹ v)) =
              ρ q.out (ρ (s : G) (E (ρ (s : G)⁻¹ (ρ q.out⁻¹ v)))) := fun s => by
            rw [mul_inv_rev, ← rep_apply_apply ρ q.out (s : G),
              ← rep_apply_apply ρ (s : G)⁻¹ q.out⁻¹]
          rw [Finset.sum_congr rfl fun s _ => h1 s, ← map_sum (ρ q.out), hE', rep_apply_inv_apply]
      _ = (S.index : R) • v := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            ← Subgroup.index_eq_card, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, hu, one_smul]

end Relative

section Lift

end Lift

section Main

end Main

end RamanujanPetersson.HattoriStallings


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

theorem psi_surj [DecidableEq Gf] (ϖ : Λ) (w : MonoidAlgebra Λ Gf) (hw : w ∈ normSub S ϖ) :
    ∃ p, psi S ϖ p = w := by
  obtain ⟨b, hb⟩ := exists_norm_add S w hw
  exact ⟨(trunc S w, b), by rw [psi_apply, mul_nS]; exact hb.symm⟩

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

end Free

section Coinv

end Coinv

section Cob

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf)

/-- (F3) A cocycle of `Δ` with values in `Λ[Gf]` vanishing on `Δ ∩ ker π` is a coboundary. -/
theorem exists_cob_of_ker {Δ : Subgroup G} {e : Δ → MonoidAlgebra Λ Gf} (he : e ∈ Z1 (regRep Λ π) Δ)
    (hker : ∀ j : Δ, π j = 1 → e j = 0) :
    ∃ b : MonoidAlgebra Λ Gf, ∀ g : Δ, e g = regRep Λ π (g : G) b - b := by
  classical
  have hD : ∀ x : Gf, x * (rcRep (Δ.map π) x)⁻¹ ∈ Δ.map π := fun x => by
    simpa [mul_inv_rev] using (Δ.map π).inv_mem (rcRep_mul_inv_mem (Δ.map π) x)
  choose j hjΔ hj using fun x => Subgroup.mem_map.1 (hD x)
  obtain ⟨T, hb⟩ : ∃ T : MonoidAlgebra Λ Gf, ∀ z, T.coeff z = (e ⟨j z, hjΔ z⟩).coeff z :=
    ⟨∑ x : Gf, single x ((e ⟨j x, hjΔ x⟩).coeff x), fun z => by
      rw [coeff_sum, Finsupp.finsetSum_apply]
      simp [coeff_single, Finsupp.single_apply]⟩
  refine ⟨-T, fun g => ?_⟩
  ext y
  have hmem : (π g)⁻¹ ∈ Δ.map π := (Δ.map π).inv_mem (Subgroup.mem_map_of_mem π g.2)
  have hc : e ⟨j ((π g)⁻¹ * y), hjΔ _⟩ = e (g⁻¹ * ⟨j y, hjΔ y⟩) := by
    apply cocycle_eq_of_map_eq π he hker
    show π (j ((π g)⁻¹ * y)) = π ((g : G)⁻¹ * j y)
    rw [map_mul, map_inv, hj, hj, rcRep_mul _ _ _ hmem, mul_assoc]
  have h2 := he.2 g⁻¹ ⟨j y, hjΔ y⟩
  have h3 := Z1_inv (regRep Λ π) Δ he g
  simp only [regRep_apply, coeff_sub, coeff_neg, Finsupp.sub_apply, Finsupp.neg_apply, coeff_single_mul_apply,
    one_mul, hb]
  rw [hc, h2, h3]
  simp only [regRep_apply, coeff_add, coeff_neg, Finsupp.add_apply, Finsupp.neg_apply, coeff_single_mul_apply,
    one_mul, Subgroup.coe_inv, map_inv, inv_inv, mul_inv_cancel_left]
  abel

end Cob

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

theorem cokMk_apply (w : W) : cokMk f w = Submodule.Quotient.mk w := rfl

theorem cokMk_map (u : Coinvariants (σ.tprod τ)) :
    Coinvariants.map _ _ ((cokMk f).rTensor τ) (Coinvariants.map _ _ (f.rTensor τ) u) = 0 := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ u
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul v m =>
    rw [Coinvariants.map_mk, Coinvariants.map_mk, IntertwiningMap.rTensor_apply, IntertwiningMap.rTensor_apply]
    have h0 : cokMk f (f v) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2 ⟨v, rfl⟩)
    rw [h0, zero_tmul, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The bilinear map `W × M → (W ⊗ M)_G / im`, `(w, m) ↦ [w ⊗ m]`. -/
def cokB : W →ₗ[k] M →ₗ[k] (Coinvariants (ρ.tprod τ) ⧸ LinearMap.range (Coinvariants.map _ _ (f.rTensor τ))) :=
  (TensorProduct.mk k W M).compr₂ ((Submodule.mkQ _) ∘ₗ Coinvariants.mk (ρ.tprod τ))

end RExact

section Top

end Top

end

end PerfectCx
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

variable {K : Type} [Field K] [Algebra A K]

theorem abhy_ud {p : ℕ} [CharP K p] {N : ℕ} (hN : IsUnit (N : A)) (f : A) :
    ∀ y : AlgebraicClosure K, aeval y (abhy p N f) = 0 →
      y * aeval y (derivative (abhy p N f)) = algebraMap A (AlgebraicClosure K) ((-hN.unit : Aˣ) : A) := by
  intro y hy
  have : Nontrivial A := (algebraMap A (AlgebraicClosure K)).domain_nontrivial
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hN
    exact not_isUnit_zero hN
  have hp : (p : AlgebraicClosure K) = 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)), CharP.cast_eq_zero, map_zero]
  rw [abhy_ud_of_cast hp hN0 f hy, Units.val_neg, IsUnit.unit_spec, map_neg, map_natCast]

end Abhy

section Gen

end Gen

section Level

end Level

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_LocQb =====
section

/-!
# S4-Swan (K2), part 9: the quotient formula `v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)`

Serre, Local Fields IV §1 Prop 3, for `σ ∉ H` (`LocData.v_quot`), from the tools of part 7.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace Swan

noncomputable section

open Polynomial

namespace LocData

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : LocData G L)
  (H : Subgroup G) [Fintype H]

variable {D H}

/-- Serre IV §1 Prop 3 in valuation form: `v(σ ϖH - ϖH) = v(f^σ(ϖ))`. -/
theorem QData.v_quot' [H.Normal] {ϖH : L} (hq : D.QData H ϖH) {σ : G} (hσ : σ ∉ H) :
    D.v (σ • ϖH - ϖH) = D.v (((D.fpol H).map (MulSemiringAction.toRingHom G L σ)).eval D.ϖ) := by
  have he : 1 ≤ Fintype.card H := Fintype.card_pos
  have hf := D.fpol_monic H
  have hfT := D.fpol_coeffIn H
  have hϖH0 : 0 ≤ D.v ϖH := by rw [hq.v_eq]; exact_mod_cast Nat.zero_le _
  refine le_antisymm ?_ ?_
  · have h0 : ((D.fpol H).map (MulSemiringAction.toRingHom G L σ)).eval D.ϖ =
        ((D.fpol H).map (MulSemiringAction.toRingHom G L σ) - D.fpol H).eval D.ϖ := by
      rw [eval_sub, D.eval_fpol, sub_zero]
    rw [h0]
    refine D.le_v_eval _ fun k => ?_
    rw [D.v_mul_pow, coeff_sub, coeff_map, MulSemiringAction.toRingHom_apply]
    refine le_trans ?_ (le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le k))
    obtain ⟨hfix, hint⟩ := (D.mem_intSub).1 (hfT k)
    exact D.lb H _ he hq.fix hq.v_eq hq.resH σ hfix hint
  · obtain ⟨B, hB⟩ := WithTop.ne_top_iff_exists.1
      (fun h => D.eval_map_fpol_ne_zero H hσ ((D.v.top_iff).1 h))
    obtain ⟨g, hg, hvg⟩ := D.approx (B.toNat + 1) ϖH hϖH0
    have hgT : CoeffIn (D.intSub H) (g - C ϖH) := fun k => by
      rw [coeff_sub, coeff_C]
      refine (D.intSub H).sub_mem ?_ ?_
      · obtain ⟨h1, h2⟩ := (D.mem_intSub).1 (hg k)
        exact (D.mem_intSub).2 ⟨fun h _ => h1 h trivial, h2⟩
      · split_ifs
        · exact (D.mem_intSub).2 ⟨hq.fix, hϖH0⟩
        · exact (D.intSub H).zero_mem
    obtain ⟨hqT, hρT⟩ := coeffIn_div hf hgT hfT
    have hdiv := modByMonic_add_div (g - C ϖH) (D.fpol H)
    have hρdeg : ((g - C ϖH) %ₘ D.fpol H).natDegree < Fintype.card H := by
      rw [← D.natDegree_fpol H]
      refine natDegree_modByMonic_lt _ hf fun h1 => ?_
      have := D.natDegree_fpol H
      rw [h1, natDegree_one] at this
      omega
    have hρv : ((B.toNat + 1 : ℕ) : WithTop ℤ) ≤ D.v (((g - C ϖH) %ₘ D.fpol H).eval D.ϖ) := by
      have h2 := congrArg (eval D.ϖ) hdiv
      rw [eval_add, eval_mul, D.eval_fpol, zero_mul, add_zero, eval_sub, eval_C] at h2
      rw [h2, AddValuation.map_sub_swap]; exact hvg
    have hterm : ∀ k, ((B.toNat + 1 : ℕ) : WithTop ℤ) ≤
        D.v (((g - C ϖH) %ₘ D.fpol H).coeff k * D.ϖ ^ k) := by
      intro k
      by_cases hk : k < Fintype.card H
      · refine hρv.trans ?_
        rw [eval_eq_sum_range' hρdeg]
        refine D.v_sum_le_of_distinct _ _ (fun i hi j hj hij hi0 => ?_) k (Finset.mem_range.2 hk)
        exact hq.v_term_ne ((D.mem_intSub).1 (hρT i)).1 ((D.mem_intSub).1 (hρT j)).1
          (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij hi0
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, AddValuation.map_zero]
        exact le_top
    have hgσ : g.map (MulSemiringAction.toRingHom G L σ) = g := by
      ext k
      rw [coeff_map, MulSemiringAction.toRingHom_apply]
      exact ((D.mem_intSub).1 (hg k)).1 σ trivial
    have hdivσ := congrArg (fun p => (p.map (MulSemiringAction.toRingHom G L σ)).eval D.ϖ) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, hgσ, map_C, eval_add,
      eval_mul, eval_sub, eval_C, MulSemiringAction.toRingHom_apply] at hdivσ
    have hlt : D.v (((D.fpol H).map (MulSemiringAction.toRingHom G L σ)).eval D.ϖ) ≤
        ((B.toNat + 1 : ℕ) : WithTop ℤ) := by
      rw [← hB, ← WithTop.coe_natCast, WithTop.coe_le_coe]
      have := Int.self_le_toNat B
      push_cast; omega
    rw [AddValuation.map_sub_swap,
      show ϖH - σ • ϖH = (ϖH - g.eval D.ϖ) + ((g.eval D.ϖ) - σ • ϖH) by ring, ← hdivσ]
    refine D.v.map_le_add (hlt.trans hvg) (D.v.map_le_add ?_ ?_)
    · refine hlt.trans (D.le_v_eval _ fun k => ?_)
      rw [coeff_map, MulSemiringAction.toRingHom_apply, D.v_mul_pow, D.v_smul, ← D.v_mul_pow]
      exact hterm k
    · rw [AddValuation.map_mul]
      refine le_add_of_nonneg_right (D.le_v_eval _ fun k => ?_)
      rw [coeff_map, MulSemiringAction.toRingHom_apply, D.v_mul_pow, D.v_smul]
      exact add_nonneg ((D.mem_intSub).1 (hqT k)).2 (by exact_mod_cast Nat.zero_le k)

/-- **Quotient formula** (Serre IV §1 Prop 3): `v(σ ϖH - ϖH) = ∑_{h ∈ H} v(σ h ϖ - ϖ)` for `σ ∉ H`. -/
theorem QData.v_quot [H.Normal] {ϖH : L} (hq : D.QData H ϖH) {σ : G} (hσ : σ ∉ H) :
    D.v (σ • ϖH - ϖH) = ∑ h : H, D.v ((σ * h) • D.ϖ - D.ϖ) := by
  rw [hq.v_quot' hσ, D.v_eval_map_fpol H σ]

theorem QData.v_ne_top [H.Normal] {ϖH : L} (hq : D.QData H ϖH) {σ : G} (hσ : σ ∉ H) :
    D.v (σ • ϖH - ϖH) ≠ ⊤ := by
  rw [hq.v_quot' hσ]
  exact fun h => D.eval_map_fpol_ne_zero H hσ ((D.v.top_iff).1 h)

end LocData

end

end Swan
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

end AbsFrobFix

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-! ## Fixed levels of one element -/

/-- An element of `π₁(U)` fixing two levels fixes their compositum. -/
theorem mem_fix_sup {L C : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    (hCU : C ≤ maxUnram A K) {h : Pi1 A K} (hL : h ∈ (IntermediateField.restrict hLU).fixingSubgroup)
    (hC : h ∈ (IntermediateField.restrict hCU).fixingSubgroup) :
    h ∈ (IntermediateField.restrict (sup_le hLU hCU)).fixingSubgroup :=
  mem_fix_of_le _ (sup_le (le_fixF hLU hL) (le_fixF hCU hC))

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResRad =====
section

/-!
# S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions

* `exists_sup_constLevel_of_fixed`: an element of `K_U` fixed by `π₁^geo ∩ Gal(K_U/M)` lies in
  `M ⊔ K(𝔽_{p^(e k)})` for some `k > 0` (infinite Galois correspondence on `K_U / K`).
* `log_val_eq_of_inertia_fix`: if `M ≤ M'` are finite levels and every inertia element at `Q` fixing `M` fixes `M'`
  (e.g. `M'` a constant extension of `M`), valuations of elements of `M` agree at `Q ∩ B_M` and `Q ∩ B_M'`.
* `kchar_norm_of_le`: a tame generator normalised by the radicands of `M` is normalised by those of `M'`, once every
  valuation class of an `M'`-radicand is one of an `M`-radicand.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer TameInertia IsDedekindDomain

noncomputable section

section Rad

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- An element of `K_U` fixed by `π₁^geo ∩ Gal(K_U/M)` lies in `M ⊔ K(𝔽_{q^k})` for some `k > 0`. -/
theorem exists_sup_constLevel_of_fixed {e : ℕ} (he : 0 < e)
    {M : IntermediateField K (AlgebraicClosure K)} (hMU : M ≤ maxUnram A K) {x : maxUnram A K}
    (hx : ∀ σ ∈ pi1geo A K (p ^ e), σ ∈ (IntermediateField.restrict hMU).fixingSubgroup → σ x = x) :
    ∃ k, 0 < k ∧ (x : AlgebraicClosure K) ∈ M ⊔ constLevel K p (e * k) := by
  classical
  have hmem : x ∈ IntermediateField.fixedField
      (constFieldU A K (p ^ e) ⊔ IntermediateField.restrict hMU).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [IntermediateField.fixingSubgroup_sup, fixingSubgroup_constFieldU] at hσ
    exact hx σ (Subgroup.mem_inf.1 hσ).1 (Subgroup.mem_inf.1 hσ).2
  have hsup : constFieldU A K (p ^ e) ⊔ IntermediateField.restrict hMU =
      IntermediateField.adjoin K ({y | IsConst (p ^ e) y} ∪
        (IntermediateField.restrict hMU : Set (maxUnram A K))) := by
    rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self]
    rfl
  rw [InfiniteGalois.fixedField_fixingSubgroup, hsup] at hmem
  obtain ⟨T, hT, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hmem
  have hc : ∀ y ∈ T, ∃ n, 0 < n ∧ ((y : AlgebraicClosure K) ∈ M ∨ y ^ (p ^ e) ^ n = y) := by
    intro y hy
    rcases hT hy with hyc | hyM
    · obtain ⟨n, hn, hyn⟩ := hyc
      exact ⟨n, hn, Or.inr hyn⟩
    · exact ⟨1, one_pos, Or.inl ((IntermediateField.mem_restrict hMU _).1 hyM)⟩
  choose! n hn hpow using hc
  refine ⟨∏ y ∈ T, n y, Finset.prod_pos fun y hy => hn y hy, ?_⟩
  have hk : 0 < e * ∏ y ∈ T, n y := Nat.mul_pos he (Finset.prod_pos fun y hy => hn y hy)
  have hle : (IntermediateField.adjoin K (T : Set (maxUnram A K))).map (maxUnram A K).val ≤
      M ⊔ constLevel K p (e * ∏ y ∈ T, n y) := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rcases hpow y hy with hyM | hyc
    · exact le_sup_left (a := M) hyM
    · refine le_sup_right (a := M) (mem_constLevel hk ?_)
      obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem n hy
      have h1 := pow_pow_mul_eq hyc j
      rw [← hj, ← pow_mul] at h1
      show ((y : AlgebraicClosure K)) ^ p ^ (e * ∏ y ∈ T, n y) = y
      rw [← SubmonoidClass.coe_pow, h1]
  exact hle ⟨x, hxT, rfl⟩

end Rad

section Val

end Val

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

variable {π Γ I}

theorem cosX_map_mem (t : CosT π Γ I) : π (cosX π Γ I t) ∈ Γ.map π :=
  Subgroup.mem_map_of_mem π (cosX_mem t)

end Cos

section Act

end Act

end

end Residue
end RamanujanPetersson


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

/-- **Maschke-type dimension count**: `dim V_G = dim V^G` when `|G|` is invertible. -/
theorem finrank_coinvariants_eq_invariants [FiniteDimensional k V] [Invertible (Fintype.card G : k)] :
    finrank k (Coinvariants ρ) = finrank k ρ.invariants := by
  have h1 : finrank k (Coinvariants ρ) + finrank k (Coinvariants.ker ρ) = finrank k V :=
    Submodule.finrank_quotient_add_finrank _
  have h2 := LinearMap.finrank_range_add_finrank_ker ρ.averageMap
  rw [coinvariantsKer_eq_ker_averageMap] at h1
  rw [range_averageMap] at h2
  omega

end Masch

section Sub

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {G Gf : Type*} [Group G] [Group Gf]

/-- `dim (V|_H)_H = dim (V|_H)^H` for a subgroup of order invertible in `k`. -/
theorem finrank_coinv_subgroup [FiniteDimensional k V] (τ : Representation k Gf V) (H : Subgroup Gf)
    [Fintype H] (hH : (Fintype.card H : k) ≠ 0) :
    finrank k (Coinvariants (τ.comp H.subtype)) = finrank k (Representation.invariants (τ.comp H.subtype)) := by
  have := invertibleOfNonzero hH
  exact finrank_coinvariants_eq_invariants _

end Sub

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Swan_GlobP =====
section

/-!
# S4-Swan (K2), part 19: Swan conductors and breaks at `∞` do not depend on the level

For a morphism of Galois covers `f : CoverHom C C'` with function fields `L ⊆ L'` (compatible with `f`), the
infinity charts form a tower `O_∞ → infChart L → infChart L'` (`infChartAlg`), every place `Q'` of `L'` over `∞`
lies over the place `underInf Q'` of `L`, and the inertia local data at the two places form a `LocData.Tower`
along `f.grpHom` (`infTower`, from `GlobS.inertiaTower`). Hence (`swanInf_comp`, `allBrkInf_comp`):

* `Sw_{Q'}(ρ ∘ f) = Sw_{Q' ∩ L}(ρ)` for every representation `ρ` of the cover group of `C`;
* `ρ ∘ f` has all breaks `x` at `Q'` iff `ρ` has all breaks `x` at `Q' ∩ L` (Herbrand's theorem).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace Swan.LocData

end Swan.LocData

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ChartMap

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] (L L' : Type) [Field L] [Field L']
  [Algebra (RatFunc Fq) L] [Algebra (RatFunc Fq) L'] [Algebra L L'] [IsScalarTower (RatFunc Fq) L L']

/-- The map of infinity charts induced by `L → L'`. -/
def infChartMap : infChart Fq L →ₐ[Places.Oinf Fq] infChart Fq L' :=
  haveI := isScalarTower_Oinf Fq L L'
  ((IsScalarTower.toAlgHom (Places.Oinf Fq) L L').comp (infChart Fq L).val).codRestrict
    (infChart Fq L') fun x =>
      (show IsIntegral (Places.Oinf Fq) (x : L) from x.2).map (IsScalarTower.toAlgHom (Places.Oinf Fq) L L')

end ChartMap

section Action

end Action

section Level

end Level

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

theorem card_ker_conjInertia (τ : G) {Q Q' : Ideal S} (h : τ • Q = Q') [Fintype (conjInertia τ h).ker] :
    Fintype.card (conjInertia τ h).ker = 1 := by
  rw [← Nat.card_eq_fintype_card, Subgroup.card_eq_one, MonoidHom.ker_eq_bot_iff]
  exact conjInertia_injective τ h

end ConjInertia

section ConjTower

end ConjTower

section RepEquiv

namespace RamFn

end RamFn

end RepEquiv

section ConjRep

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

theorem unrIn_extendScalars (hM : UnrIn A K Ω M) : UnrIn A E Ω (IntermediateField.extendScalars h) := by
  obtain ⟨hfd, hgal, hun⟩ := hM
  have : FiniteDimensional K (IntermediateField.extendScalars h) := LinearEquiv.finiteDimensional (eExt h).toLinearEquiv
  have : IsGalois K (IntermediateField.extendScalars h) := IsGalois.of_algEquiv (eExt h)
  refine ⟨Module.Finite.of_restrictScalars_finite K E _, IsGalois.tower_top_of_isGalois K E _, ?_⟩
  exact inertia_eq_bot_of_injective (intClExt A h) (galExt h) (galExt_injective h) (fun _ _ => rfl) hun

end Ext

section Mem

end Mem

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ConeMapG =====
section

/-!
# S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients

Two ambients `A`, `B` (topological groups), `Γ ≤ A`, `Γ' ≤ B`, boundary subgroups `I`, `I'`, and continuous homs
`φ : Γ' → Γ`, `φs s : Γ' ⊓ I' s → Γ ⊓ I s`. A linear map `q : M → N` with `q (ρ (φ x) m) = σ x (q m)` induces
* `zPull`: `Z¹(Γ; M) → Z¹(Γ'; N)`, `c ↦ q ∘ c ∘ φ`; `K1pull`, `K2pull` on the cone terms;
* `cx0_pull`, `cx1_pull`: naturality with the cone differentials;
* `frob0_pull`, `frob1_pull`, `frob2_pull`: `Q ∘ (f ∘ Frob_ψ) = (f' ∘ Frob_ψ') ∘ Q'` when
  `q ∘ f ∘ ρ ψ = f' ∘ σ ψ' ∘ q'` on coefficients (and `φ` matches the conjugations and correcting elements);
* `zPull_comp` (rfl), `zPull_eq_id`, `zPull_sum` and the `K1`/`K2` versions, for block idempotents.
Same-ambient use: `A = B`, `φ = id` (block idempotents `e_ω`, only `Γ`-equivariant).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx

section Pull

variable {k : Type} [CommRing k] {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N]
  (ρ : Representation k A M) (σ : Representation k B N)

variable {Γ : Subgroup A} {Γ' : Subgroup B} {S : Type} (I : S → Subgroup A) (I' : S → Subgroup B)
  (φ : Γ' →* Γ) (hφ : Continuous φ)
  (φs : ∀ s, ↥(Γ' ⊓ I' s) →* ↥(Γ ⊓ I s)) (hφs : ∀ s, Continuous (φs s))

theorem K1pull_apply (q : M →ₗ[k] N) (hq : ∀ (x : Γ') (m : M), q (ρ (φ x : A) m) = σ (x : B) (q m))
    (p : Z1 ρ Γ × (S → M)) :
    K1pull ρ σ φ hφ q hq p = (zPull ρ σ φ hφ q hq p.1, fun s => q (p.2 s)) := rfl

theorem K2pull_apply (q : M →ₗ[k] N)
    (hqs : ∀ s (x : ↥(Γ' ⊓ I' s)) (m : M), q (ρ (φs s x : A) m) = σ (x : B) (q m))
    (e : (s : S) → Z1 ρ (Γ ⊓ I s)) (s : S) :
    K2pull ρ σ I I' φs hφs q hqs e s = zPull ρ σ (φs s) (hφs s) q (hqs s) (e s) := rfl

theorem K1pull_sum {ι : Type} (T : Finset ι) (q : ι → M →ₗ[k] N)
    (hq : ∀ i (x : Γ') (m : M), q i (ρ (φ x : A) m) = σ (x : B) (q i m))
    (hs : ∀ (x : Γ') (m : M), (∑ i ∈ T, q i) (ρ (φ x : A) m) = σ (x : B) ((∑ i ∈ T, q i) m)) :
    (∑ i ∈ T, K1pull ρ σ φ hφ (q i) (hq i) : Z1 ρ Γ × (S → M) →ₗ[k] Z1 σ Γ' × (S → N)) =
      K1pull ρ σ φ hφ (∑ i ∈ T, q i) hs :=
  LinearMap.ext fun p => Prod.ext (Subtype.ext (funext fun x => by
      simp only [LinearMap.sum_apply, Prod.fst_sum, Submodule.coe_sum, Finset.sum_apply, K1pull_apply,
        zPull_apply]))
    (funext fun s => by simp only [LinearMap.sum_apply, Prod.snd_sum, Finset.sum_apply, K1pull_apply])

theorem K2pull_sum {ι : Type} (T : Finset ι) (q : ι → M →ₗ[k] N)
    (hqs : ∀ i s (x : ↥(Γ' ⊓ I' s)) (m : M), q i (ρ (φs s x : A) m) = σ (x : B) (q i m))
    (hs : ∀ s (x : ↥(Γ' ⊓ I' s)) (m : M), (∑ i ∈ T, q i) (ρ (φs s x : A) m) = σ (x : B) ((∑ i ∈ T, q i) m)) :
    ∑ i ∈ T, K2pull ρ σ I I' φs hφs (q i) (hqs i) = K2pull ρ σ I I' φs hφs (∑ i ∈ T, q i) hs :=
  LinearMap.ext fun e => funext fun s => Subtype.ext (funext fun x => by
    simp only [LinearMap.sum_apply, Finset.sum_apply, Submodule.coe_sum, K2pull_apply, zPull_apply])

variable (q : M →ₗ[k] N) (hq : ∀ (x : Γ') (m : M), q (ρ (φ x : A) m) = σ (x : B) (q m))
  (hqs : ∀ s (x : ↥(Γ' ⊓ I' s)) (m : M), q (ρ (φs s x : A) m) = σ (x : B) (q m))

theorem cx1_pull (hρ : IsOpen (ρ.ker : Set A)) (hσ : IsOpen (σ.ker : Set B))
    (hφsc : ∀ s (x : ↥(Γ' ⊓ I' s)), (φs s x : A) = (φ ⟨x.1, (Subgroup.mem_inf.1 x.2).1⟩ : A)) :
    cx1 σ Γ' I' hσ ∘ₗ K1pull ρ σ φ hφ q hq = K2pull ρ σ I I' φs hφs q hqs ∘ₗ cx1 ρ Γ I hρ :=
  LinearMap.ext fun p => funext fun s => Subtype.ext (funext fun x => by
    have e : (⟨(φs s x : A), (Subgroup.mem_inf.1 (φs s x).2).1⟩ : Γ) = φ ⟨x.1, (Subgroup.mem_inf.1 x.2).1⟩ :=
      Subtype.ext (hφsc s x)
    show q ((p.1 : Γ → M) (φ ⟨x.1, (Subgroup.mem_inf.1 x.2).1⟩)) - (σ (x : B) (q (p.2 s)) - q (p.2 s)) =
      q ((p.1 : Γ → M) ⟨(φs s x : A), (Subgroup.mem_inf.1 (φs s x).2).1⟩ - (ρ (φs s x : A) (p.2 s) - p.2 s))
    rw [e, map_sub, map_sub, hqs])

end Pull

section Ids

end Ids

end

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

variable {k : Type*} [CommRing k] {Gf : Type} [Group Gf] {G : Type} [Group G]
  (π : G →* Gf) {Γ H G' : Subgroup G} (σH : Representation k (H.subgroupOf G') k)

theorem jB_left [Finite Gf] (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hσ : ∀ h, σH h = 1) (hΓ : Γ ≤ G') (a : Gf)
    (x : G') (hx : (x : G) ∈ Γ) (f : coindV (H.subgroupOf G').subtype σH) :
    jB π σH hΓ a (coind (H.subgroupOf G').subtype σH x f) = single (π x) 1 * jB π σH hΓ a f := by
  have hpx : π (x : G) ∈ Γ.map π := Subgroup.mem_map_of_mem π hx
  have e : ∀ z : Gf, a * ((π (x : G))⁻¹ * z)⁻¹ = a * z⁻¹ * π (x : G) := fun z => by group
  refine MonoidAlgebra.ext (Finsupp.ext fun z => ?_)
  rw [coeff_single_mul_apply, one_mul, coeff_jB, coeff_jB]
  by_cases hz : a * z⁻¹ ∈ Γ.map π
  · have hz' : a * ((π (x : G))⁻¹ * z)⁻¹ ∈ Γ.map π := by
      rw [e]
      exact (Γ.map π).mul_mem hz hpx
    rw [dif_pos hz, dif_pos hz']
    show (f : G' → k) (yOf π hΓ hz * x) = (f : G' → k) (yOf π hΓ hz')
    apply coindV_eq σH hσ f
    rw [Subgroup.coe_mul]
    refine (hHΓ _ (Γ.mul_mem (Γ.mul_mem (yOf_mem π hΓ hz) hx) (Γ.inv_mem (yOf_mem π hΓ hz')))).2 ?_
    rw [map_mul, map_mul, map_inv, yOf_map, yOf_map, e]
    group
  · have hz' : a * ((π (x : G))⁻¹ * z)⁻¹ ∉ Γ.map π := fun hh => hz (by
      rw [e] at hh
      simpa using (Γ.map π).mul_mem hh ((Γ.map π).inv_mem hpx))
    rw [dif_neg hz, dif_neg hz']

end JB

section SelfPull

variable {k : Type} [CommRing k] {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k A M) (Γ : Subgroup A) {S : Type}
  (I : S → Subgroup A)

/-- Degree-1 cone map of a `Γ`-equivariant coefficient endomorphism (same ambient, `φ = id`). -/
def K1self (q : M →ₗ[k] M) (hq : ∀ (x : Γ) (m : M), q (ρ (x : A) m) = ρ (x : A) (q m)) :
    Module.End k (Z1 ρ Γ × (S → M)) :=
  K1pull ρ ρ (MonoidHom.id Γ) continuous_id q hq

/-- Degree-2 cone map of a `Γ`-equivariant coefficient endomorphism. -/
def K2self (q : M →ₗ[k] M) (hqs : ∀ s (x : ↥(Γ ⊓ I s)) (m : M), q (ρ (x : A) m) = ρ (x : A) (q m)) :
    Module.End k ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  K2pull ρ ρ I I (fun s => MonoidHom.id ↥(Γ ⊓ I s)) (fun _ => continuous_id) q hqs

variable {ρ Γ I}

theorem K1self_mul_eq {q q' q'' : M →ₗ[k] M} (e : q * q' = q'')
    (hq : ∀ (x : Γ) (m : M), q (ρ (x : A) m) = ρ (x : A) (q m))
    (hq' : ∀ (x : Γ) (m : M), q' (ρ (x : A) m) = ρ (x : A) (q' m))
    (hq'' : ∀ (x : Γ) (m : M), q'' (ρ (x : A) m) = ρ (x : A) (q'' m)) :
    K1self ρ Γ (S := S) q hq * K1self ρ Γ q' hq' = K1self ρ Γ q'' hq'' := by
  subst e
  exact LinearMap.ext fun _ => rfl

theorem K1self_eq_zero {q : M →ₗ[k] M} (e : q = 0)
    (hq : ∀ (x : Γ) (m : M), q (ρ (x : A) m) = ρ (x : A) (q m)) : K1self ρ Γ (S := S) q hq = 0 := by
  subst e
  exact LinearMap.ext fun _ => rfl

theorem K1self_eq_one {q : M →ₗ[k] M} (e : q = 1)
    (hq : ∀ (x : Γ) (m : M), q (ρ (x : A) m) = ρ (x : A) (q m)) : K1self ρ Γ (S := S) q hq = 1 := by
  subst e
  exact LinearMap.ext fun _ => rfl

theorem K2self_mul_eq {q q' q'' : M →ₗ[k] M} (e : q * q' = q'')
    (hq : ∀ s (x : ↥(Γ ⊓ I s)) (m : M), q (ρ (x : A) m) = ρ (x : A) (q m))
    (hq' : ∀ s (x : ↥(Γ ⊓ I s)) (m : M), q' (ρ (x : A) m) = ρ (x : A) (q' m))
    (hq'' : ∀ s (x : ↥(Γ ⊓ I s)) (m : M), q'' (ρ (x : A) m) = ρ (x : A) (q'' m)) :
    K2self ρ Γ I q hq * K2self ρ Γ I q' hq' = K2self ρ Γ I q'' hq'' := by
  subst e
  exact LinearMap.ext fun _ => rfl

theorem K2self_eq_zero {q : M →ₗ[k] M} (e : q = 0)
    (hq : ∀ s (x : ↥(Γ ⊓ I s)) (m : M), q (ρ (x : A) m) = ρ (x : A) (q m)) : K2self ρ Γ I q hq = 0 := by
  subst e
  exact LinearMap.ext fun _ => rfl

theorem K2self_eq_one {q : M →ₗ[k] M} (e : q = 1)
    (hq : ∀ s (x : ↥(Γ ⊓ I s)) (m : M), q (ρ (x : A) m) = ρ (x : A) (q m)) : K2self ρ Γ I q hq = 1 := by
  subst e
  exact LinearMap.ext fun _ => rfl

end SelfPull

section Blocks

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

variable (Λ) in
/-- The block projection `PB ω` of the perfect complex (termwise `eB ω`). -/
def PB (ω : Blk (Γ.map π)) : ∀ i, Module.End Λ (PC Λ π Γ I i) :=
  triMap (eB (Γ.map π) ω) (K1self (regRep Λ π) Γ (eB (Γ.map π) ω) fun x m => eB_regRep π Γ ω x.2 m)
    (K2self (regRep Λ π) Γ I (eB (Γ.map π) ω) fun _ x m => eB_regRep π Γ ω (Subgroup.mem_inf.1 x.2).1 m)

end Blocks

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

theorem totC_eB_single (P : Subgroup Gf) (ω : Blk P) (x : Gf) (r : Λ) :
    totC Λ Gf (eB P ω (single x r)) = if blk P x = ω then r else 0 := by
  rw [eB_single]
  split_ifs
  · exact totC_single x r
  · exact map_zero _

end TotC

section Blocks

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] [Fintype (Γ.map π)]

variable (Λ) in
/-- The block sum `[F] ↦ Σ_{x ∈ ω} F_x` on `A_Γ`. -/
def qΓ (ω : Blk (Γ.map π)) : AΓ (Λ := Λ) π Γ →ₗ[Λ] Λ :=
  Coinvariants.lift _ (totC Λ Gf ∘ₗ eB (Γ.map π) ω) fun g => LinearMap.ext fun F => by
    show totC Λ Gf (eB (Γ.map π) ω (single (π (g : G)) 1 * F)) = totC Λ Gf (eB (Γ.map π) ω F)
    rw [eB_left (Γ.map π) (Subgroup.mem_map_of_mem π g.2) ω F, totC_single_mul]

theorem jΓ_apply (a : Gf) (r : Λ) : jΓ Λ π Γ a r = r • Coinvariants.mk _ (single a 1) := rfl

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

theorem h1Tr_mk (h : Intw ρ₁ ρ₂ e) (c : Z1 ρ₁ Δ₁) :
    h1Tr h (Submodule.Quotient.mk c) = Submodule.Quotient.mk (z1Tr h c) := rfl

/-! ## The compactly supported part -/

variable {S : Type} {I₁ : S → Subgroup G₁} {I₂ : S → Subgroup G₂}

theorem b1c_comp (h : Intw ρ₁ ρ₂ e) (hI : IntwI I₁ I₂ e) {p : (Δ₂ → M) × (S → M)} (hp : p ∈ B1c ρ₂ Δ₂ I₂) :
    (p.1 ∘ e, p.2) ∈ B1c ρ₁ Δ₁ I₁ := by
  obtain ⟨hz, m, hm, hm'⟩ := hp
  exact ⟨z1c_comp h hI hz, m, fun g => by simp only [Function.comp_apply, hm, h g], hm'⟩

theorem z1cTr_apply (h : Intw ρ₁ ρ₂ e) (hI : IntwI I₁ I₂ e) (p : Z1c ρ₁ Δ₁ I₁) :
    (z1cTr h hI p : (Δ₂ → M) × (S → M)) =
      ((p : (Δ₁ → M) × (S → M)).1 ∘ e.symm, (p : (Δ₁ → M) × (S → M)).2) := rfl

/-- `H¹_c` transported along `e`. -/
def h1cTr (h : Intw ρ₁ ρ₂ e) (hI : IntwI I₁ I₂ e) : H1c ρ₁ Δ₁ I₁ ≃ₗ[k] H1c ρ₂ Δ₂ I₂ :=
  Submodule.Quotient.equiv _ _ (z1cTr h hI) (by
    ext x
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap]
    constructor
    · intro hx
      have := b1c_comp h.symm hI.symm hx
      have key : (((x : (Δ₂ → M) × (S → M)).1 ∘ e) ∘ e.symm, (x : (Δ₂ → M) × (S → M)).2) =
          (x : (Δ₂ → M) × (S → M)) := Prod.ext (comp_symm_comp (e := e) _) rfl
      show (x : (Δ₂ → M) × (S → M)) ∈ B1c ρ₂ Δ₂ I₂
      rw [← key]
      exact this
    · exact b1c_comp h hI)

/-! ## The boundary groups and the cone `H²` -/

end Tr

end

end CupDuality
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

variable (Γ) in
theorem eGeoT_apply (hH : H ≤ G') (x : geoU (geoU Γ G') (H.subgroupOf G')) : eGeoT Γ hH x = downGeo x := rfl

variable (Γ) in
theorem eGeoT_coe (hH : H ≤ G') (x : geoU (geoU Γ G') (H.subgroupOf G')) :
    ((eGeoT Γ hH x : geoU Γ H) : H) = downH H G' (x : H.subgroupOf G') := by
  rw [eGeoT_apply, downGeo_coe]

variable (Γ) in
theorem intw_sub (σ : Representation k H M) (hH : H ≤ G') :
    Intw (σ.comp (downH H G')) σ (eGeoT Γ hH) := fun g => by
  rw [eGeoT_coe]
  rfl

variable (Γ J) in
theorem intwI_sub (hH : H ≤ G') :
    IntwI (fun t => (J t).comap (downH H G')) J (eGeoT Γ hH) := fun t g => by
  rw [eGeoT_coe]
  rfl

variable (Γ) in
theorem eGeoT_EH (hH : H ≤ G') (g : geoU (geoU Γ G') (H.subgroupOf G')) :
    ((eGeoT Γ hH g : geoU Γ H) : H) = EH hH (g : H.subgroupOf G') := by
  rw [eGeoT_coe, EH_apply]

end Top

end AmbSub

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

variable {W W' : Type} [AddCommGroup W] [Module Λ W] [AddCommGroup W'] [Module Λ W'] [Module Λ' W']
  [IsScalarTower Λ Λ' W']

/-- `redEquiv` intertwines `d ⊗ Λ'` with `d'` when `g ∘ d = d' ∘ f`. -/
theorem redEquiv_comm (f : V →ₗ[Λ] V') (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → ∃ y, x = t • y)
    (g : W →ₗ[Λ] W') (hg : Function.Surjective g) (hkg : ∀ x, g x = 0 → ∃ y, x = t • y)
    (d : V →ₗ[Λ] W) (d' : V' →ₗ[Λ'] W') (hd : ∀ x, g (d x) = d' (f x)) (u : Λ' ⊗[Λ] V) :
    redEquiv t hsurj ht g hg hkg (d.baseChange Λ' u) = d' (redEquiv t hsurj ht f hf hk u) := by
  obtain ⟨x, rfl⟩ := exists_one_tmul_of_surj hsurj u
  rw [LinearMap.baseChange_tmul, redEquiv_one_tmul, redEquiv_one_tmul, hd]

end BC

section RedA

end RedA

section RedZ1

end RedZ1

end

end PerfectCx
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

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] [TopologicalSpace G] {A : Type} [AddCommGroup A] [Module Λ A]

variable [Finite Λ] [IsTopologicalGroup G] {Gf : Type} [Group Gf] [Finite Gf]

/-- `Z¹(Δ, Λ[Gf])` is finite once `Hom_lc(Δ ∩ ker π, Λ)` is. -/
theorem finite_Z1_regRep (π : G →* Gf) (Δ K : Subgroup G) (hK : ∀ g, g ∈ K ↔ g ∈ Δ ∧ π g = 1)
    (hfin : Finite (HomLC K Λ)) : Finite (Z1 (regRep Λ π) Δ) := by
  classical
  haveI := hfin
  haveI := finite_A Λ Gf
  obtain ⟨R, hR⟩ := exists_reps π Δ
  let Φ : Z1 (regRep Λ π) Δ → (Gf → HomLC K Λ) × (Gf → MonoidAlgebra Λ Gf) := fun c =>
    (fun y => ⟨fun k => (resK π Δ K hK c k).coeff y,
      (resK_lc π Δ K hK c).comp (fun a : MonoidAlgebra Λ Gf => a.coeff y),
      fun a b => by beta_reduce; rw [resK_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]⟩,
      fun y => (c : Δ → MonoidAlgebra Λ Gf) (R y))
  refine Finite.of_injective Φ fun c1 c2 h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine z1_eq_of_reps (regRep Λ π) π Δ R hR c1 c2 (fun g hg => ?_) (fun y => congrFun h2 y)
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun y => ?_)
  exact congrArg (fun f : HomLC K Λ => f.1 ⟨g, (hK g).2 ⟨g.2, hg⟩⟩) (congrFun h1 y)

end Gen

section Triv

end Triv

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_ChB =====
section

/-!
# S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point

* `p1Chart_infPt`: the chart at `∞` is `chartA1'`; **`X_mem_p1Pt_infPt`**: `X ∈ p1Pt ∞` (else `p1Pt ∞` lies in
  `D(X) = range Spec(K[X] → K[X][1/X])`, and `chart_square` puts `∞` in the range of `chartA1`).
* `resA R x a`: the residue of `a : R` at a point `x` of `Spec R`; `resA_congr` (moving the point).
* **`trSep_resA`**: if `ψ : W ⟶ U'` hits `η` at `w`, a relation `a · b = b'` between residues read in `κ(w)` through
  `ψ ≫ j'` and `ψ ≫ i` holds for `trSep` (`subst`, `residueFieldMap_comp`, `sepO_algebraMap`).
* `sepE_symm_algebraMap`: `sepE⁻¹ (algebraMap A Ω a) = algebraMap (resA A η a)` at the generic point.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GenPt

section ChB

end ChB

section Res

end Res

section TS

end TS

section SpE

variable (A : Type) [CommRing A] [IsDomain A]

theorem sepE_symm_algebraMap (a : A) :
    (sepE A).symm (algebraMap A (SeparableClosure (κ0 A)) a) =
      algebraMap _ _ (resA A (GenBr.genPt A) a) := by
  rw [RingEquiv.symm_apply_eq, sepE_algebraMap, IsScalarTower.algebraMap_apply A (κ0 A)]
  congr 1

end SpE

end RamanujanPetersson.EtPi1Geo

end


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

theorem finite_levelField_alg [IsAlgClosed Ω] {m : ℕ} (hm : 0 < m) : Finite (levelField Fq Ω m) := by
  obtain ⟨ζ, hζ⟩ := exists_prim_level_alg (Fq := Fq) (Ω := Ω) hm
  have hc := card_levelField hm hζ
  exact Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ Fintype.card_ne_zero)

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

/-- **Fermat congruence for characters**: `χ(σ ^ l) = χ(σ)` over `ZMod l`. -/
theorem chi_pow_prime {G : Type*} [Group G] {P : ℕ → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Module (ZMod l) (P i)] [∀ i, Module.Free (ZMod l) (P i)] [∀ i, Module.Finite (ZMod l) (P i)]
    (ρ : ∀ i, Representation (ZMod l) G (P i)) (N : ℕ) (σ : G) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ZMod l) ^ i * LinearMap.trace (ZMod l) (P i) (ρ i (σ ^ l)) =
      ∑ i ∈ Finset.range (N + 1), (-1 : ZMod l) ^ i * LinearMap.trace (ZMod l) (P i) (ρ i σ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, trace_pow_prime]

end Fer

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_TLIFT =====
section

/-!
# S4-GOS-C, part TLIFT: reductions, `1 ⊗ q = 0`, and tensor products of lifts

For `Λ → Λ'` onto with kernel `t Λ`:
* **`ker_one_tmul`**: `1 ⊗ₜ q = 0` in `Λ' ⊗[Λ] Q` forces `q ∈ t • Q` (via `Λ' ≅ Λ ⧸ ker`, `quotTensorEquivQuotSMul`);
* **`exists_tensor_lift`**: if `fP : P → P'`, `fM : M → M'` are onto with kernels in `t •`, there is a `Λ`-linear
  `T : P ⊗[Λ] M → P' ⊗[Λ'] M'` with `T (p ⊗ m) = fP p ⊗ fM m`, onto, with kernel in `t •`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

open TensorProduct

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ']

variable {P P' M M' : Type} [AddCommGroup P] [Module Λ P] [AddCommGroup P'] [Module Λ' P'] [Module Λ P']
  [IsScalarTower Λ Λ' P'] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M'] [Module Λ M']
  [IsScalarTower Λ Λ' M']

/-- **Tensor products of lifts are lifts.** -/
theorem exists_tensor_lift (t : Λ) (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' t = 0)
    (hker : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s)
    (fP : P →ₗ[Λ] P') (hfP : Function.Surjective fP) (hkP : ∀ x, fP x = 0 → ∃ y, x = t • y)
    (fM : M →ₗ[Λ] M') (hfM : Function.Surjective fM) (hkM : ∀ x, fM x = 0 → ∃ y, x = t • y) :
    ∃ T : P ⊗[Λ] M →ₗ[Λ] P' ⊗[Λ'] M', (∀ p m, T (p ⊗ₜ m) = fP p ⊗ₜ fM m) ∧ Function.Surjective T ∧
      (∀ x, T x = 0 → ∃ y, x = t • y) := by
  let eP := PerfectCx.redEquiv t hsurj ht fP hfP hkP
  let eM := PerfectCx.redEquiv t hsurj ht fM hfM hkM
  let Ψ : Λ' ⊗[Λ] (P ⊗[Λ] M) ≃ₗ[Λ'] P' ⊗[Λ'] M' :=
    (AlgebraTensorModule.distribBaseChange Λ Λ' P M).trans (TensorProduct.congr eP eM)
  refine ⟨(Ψ.toLinearMap.restrictScalars Λ) ∘ₗ TensorProduct.mk Λ Λ' (P ⊗[Λ] M) 1, fun p m => ?_,
    fun y => ?_, fun x hx => ?_⟩
  · show Ψ (1 ⊗ₜ (p ⊗ₜ m)) = fP p ⊗ₜ fM m
    simp only [Ψ, LinearEquiv.trans_apply, AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.congr_tmul]
    rw [PerfectCx.redEquiv_one_tmul, PerfectCx.redEquiv_one_tmul]
  · obtain ⟨u, rfl⟩ := Ψ.surjective y
    obtain ⟨x, rfl⟩ := PerfectCx.exists_one_tmul_of_surj hsurj u
    exact ⟨x, rfl⟩
  · refine ker_one_tmul hsurj hker x ?_
    have hx' : Ψ (1 ⊗ₜ x) = 0 := hx
    exact (LinearEquiv.map_eq_zero_iff Ψ).mp hx'

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_B1c =====
section

/-!
# S4-GOS-C, part B1c: characters of projective modules vanish on `l`-singular elements

**`trace_eq_zero_of_dvd_orderOf`**: for a finite group `G`, a free finite `Λ`-module `Y` with `l ^ N = 0` in `Λ` and a
projective (Higman) representation `ρ`, `Tr(ρ g) = 0` whenever `l ∣ orderOf g`. Proof: restrict to `C = ⟨g⟩`
(`isHigman_res`), project onto the `l'`-part by `x ↦ x ^ t`, `t = (l ^ α) ^ φ(m)` (`trace_eq_zero_of_proj`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

variable {Λ : Type*} [CommRing Λ] {Y : Type*} [AddCommGroup Y] [Module Λ Y] [Module.Free Λ Y]
  [Module.Finite Λ Y] {G : Type*} [Group G] [Fintype G]

/-- **Characters of projective modules vanish on `l`-singular elements** (over `Λ` with `l ^ N = 0`). -/
theorem trace_eq_zero_of_dvd_orderOf {ρ : Representation Λ G Y} (hρ : IsProj ρ) {l N : ℕ} (hl : l.Prime)
    (hΛ : ((l ^ N : ℕ) : Λ) = 0) (g : G) (hg : l ∣ orderOf g) : LinearMap.trace Λ Y (ρ g) = 0 := by
  classical
  obtain ⟨E, hE⟩ := hρ
  set C := Subgroup.zpowers g with hCdef
  haveI : Fintype (G ⧸ C) := Fintype.ofFinite _
  have hC := zpowers_comm g
  set g' : C := ⟨g, Subgroup.mem_zpowers g⟩ with hg'
  have hyn : ∀ y : C, y ^ orderOf g = 1 := fun y => by
    rw [← Nat.card_zpowers]; exact pow_card_eq_one'
  obtain ⟨α, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' l hl.one_lt.ne'
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero l))
  set t := (l ^ α) ^ Nat.totient m with ht
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hl.ne_zero))
  have htm : m ∣ t - 1 := (Nat.modEq_iff_dvd' ht1).mp
    (Nat.ModEq.pow_totient (Nat.Coprime.pow_left α ((Nat.Prime.coprime_iff_not_dvd hl).mpr hm))).symm
  obtain ⟨q, hq⟩ := htm
  have htq : t = m * q + 1 := (Nat.sub_eq_iff_eq_add ht1).mp hq
  have hb : (g' ^ m) ^ (l ^ α) = 1 := by rw [← pow_mul, mul_comm m, ← hn, hyn]
  have hφ : ∀ x : C, ∃ j : ℕ, powHom hC t x = x * (g' ^ m) ^ j := by
    intro x
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.mpr x.2 : (x : G) ∈ Submonoid.powers g)
    have hx : x = g' ^ k := Subtype.ext (by rw [← hk, SubgroupClass.coe_pow])
    refine ⟨k * q, ?_⟩
    show x ^ t = _
    rw [hx, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    rw [htq]
    ring
  have hrange : g'⁻¹ ∉ Set.range (powHom hC t) := by
    rintro ⟨y, hy⟩
    have h1 : y ^ (t * m) = 1 := by
      obtain ⟨c, hc⟩ : orderOf g ∣ t * m := by
        rw [hn]; exact Nat.mul_dvd_mul_right (dvd_pow_self (l ^ α) (Nat.totient_pos.mpr hm0).ne') m
      rw [hc, pow_mul, hyn, one_pow]
    have h2 : (g'⁻¹) ^ m = 1 := by
      rw [← hy]
      show (y ^ t) ^ m = 1
      rw [← pow_mul, h1]
    have h3 : g' ^ m = 1 := by rw [← inv_eq_one, ← inv_pow]; exact h2
    have h4 := congrArg Subtype.val h3
    rw [SubgroupClass.coe_pow, OneMemClass.coe_one] at h4
    exact hm (hg.trans (orderOf_dvd_of_pow_eq_one h4))
  exact trace_eq_zero_of_proj hl hC (isHigman_res hE C) hΛ (powHom hC t) hb hφ g' hrange

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_HConj =====
section

/-!
# S4-EtPi1Geo, part (2): reindexing `H¹_c` by conjugating the inertia family

For `γ : S → Γ` and inertia families with `g ∈ J s ↔ γ_s⁻¹ g γ_s ∈ I s` on `Γ` (i.e. `J s = γ_s I_s γ_s⁻¹`),
**`h1cConj : H¹_c(Γ, I) ≃ₗ H¹_c(Γ, J)`** sends a relative cocycle `(c, b)` to `(c, (ρ γ_s b_s - c γ_s)_s)`
(`h1cConj_mk`); it commutes with `H¹_c → H¹` (`h1cToH1_h1cConj`) and with `mapH1c` (`h1cConj_mapH1c`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open CurveCoh

section Conj

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G)
  {S : Type} (γ : S → Γ)

variable (I J : S → Subgroup G) (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)

include hJ in
theorem ambConj_mem_B1c (p : (Γ → M) × (S → M)) :
    ambConj ρ Γ γ p ∈ B1c ρ Γ J ↔ p ∈ B1c ρ Γ I := by
  rw [mem_B1c, mem_B1c, ambConj_mem_Z1c ρ Γ γ I J hJ, ambConj_fst]
  refine and_congr_right fun hp => exists_congr fun m => and_congr_right fun hm => ?_
  refine ⟨fun h s => ?_, fun h s => ?_⟩
  · have h1 := h s
    rw [ambConj_snd, hm] at h1
    have h3 : ρ (γ s) (p.2 s) = ρ (γ s) m := by
      have h4 := congrArg (· + (ρ (γ s) m - m)) h1
      simp only [sub_add_cancel] at h4
      rw [h4]
      abel
    have h5 := congrArg (ρ ((γ s)⁻¹ : Γ)) h3
    simpa using h5
  · rw [ambConj_snd, h s, hm]
    abel

include hJ in
/-- **`H¹_c` reindexing by conjugation**: `H¹_c(Γ, I) ≃ₗ H¹_c(Γ, J)` for `J s = γ_s I_s γ_s⁻¹`. -/
def h1cConj : H1c ρ Γ I ≃ₗ[k] H1c ρ Γ J :=
  Submodule.Quotient.equiv _ _ (z1cConj ρ Γ γ I J hJ) (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext q
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.coe_subtype, ← ambConj_mem_B1c ρ Γ γ I J hJ]
    have h : ambConj ρ Γ γ ((z1cConj ρ Γ γ I J hJ).symm q : (Γ → M) × (S → M)) = q := by
      rw [← coe_z1cConj ρ Γ γ I J hJ, LinearEquiv.apply_symm_apply]
    exact Iff.of_eq (congrArg (· ∈ B1c ρ Γ J) h))

theorem h1cConj_mk (p : Z1c ρ Γ I) :
    h1cConj ρ Γ γ I J hJ (H1c.mk ρ Γ I p) = H1c.mk ρ Γ J (z1cConj ρ Γ γ I J hJ p) := rfl

end Conj

end RamanujanPetersson.EtPi1Geo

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
/-- **`H¹_c` transport.** -/
def h1cTr : H1c (ρ.comp φ) Γ' I' ≃ₗ[k] H1c ρ Γ I :=
  Submodule.Quotient.equiv _ _ (z1cTr ρ φ e he σ I I' hI) (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext q
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.coe_subtype, ← ambTr_mem_B1c ρ φ e he σ I I' hI]
    have h : ambTr k M e σ ((z1cTr ρ φ e he σ I I' hI).symm q : (Γ' → M) × (S' → M)) = q := by
      rw [← coe_z1cTr ρ φ e he σ I I' hI, LinearEquiv.apply_symm_apply]
    exact Iff.of_eq (congrArg (· ∈ B1c ρ Γ I) h))

end Tr

end RamanujanPetersson.EtPi1Geo

end


end


