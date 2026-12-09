-- Prove2me | Definitions.hex_0a.hex_3f.Def_RPLib_FX_Lisse2D_018
-- name    : RPLib_FX_Lisse2D_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:49:39.562754+00:00
-- url     : https://prove2.me/theorems/0a3f83ac-3e55-5351-a056-4bdb318855d2
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 018
-- statement:
--   File 018 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
--   * `S4.Def_RP_Kummer_Inf`: S4-Kummer K5c: Kummer classes at the boundary (generic core)
--   * `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
--   * `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
--   * `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
--   * `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
--   * `S4.Def_RP_JacAlg_Kernel`: Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)
--   * `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
--   * `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
--   * `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
--   * `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
--   * `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
--   * `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
--   * `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
--   * `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
--   * `S4.Def_RP_JacDivisors_I`: S4-JacDivisors I (O12 bridges: orders of sections at codimension-one points, affine charts)
--   * `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
--   * `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
--   * `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
--   * `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
--   * `S4.Def_RP_JacDivisors_C`: S4-JacDivisors C (O2 and helpers for Serre's hard direction)
--   * `S4.Def_RP_IntersectB_Fam1`: S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)
--   * `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
--   * `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
--   * `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
--   * `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
--   * `S4.Def_RP_IntersectC_Dense`: S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)
--   * `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
--   * `S4.Def_RP_JacSymB_Coord`: S4-JacSymB, file D: a coordinate that is étale at finitely many points
--   * `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
--   * `S4.Def_RP_ThetaCube_GrB`: S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
--   * `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
--   * `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
--   * `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
--   * `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_ArtinSchreier_Field`: S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
--   * `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
--   * `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
--   * `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
--   * `S4.Def_RP_Swan_GlobE`: S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations
--   * `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
--   * `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
--   * `S4.Def_RP_CupDuality_GysD`: S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`
--   * `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
--   * `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
--   * `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
--   * `S4.Def_RP_GOS_B_Loc`: S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)
--   * `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
--   * `S4.Def_RP_GOS_C_MASCH`: S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order
--   * `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
--   * `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
--   * `S4.Def_RP_Lefschetz_PtTorsor`: S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor
--   * `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
--   * `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
--   * `S4.Def_RP_Lefschetz_ConeMapG`: S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients
--   * `S4.Def_RP_Lefschetz_BlockTr`: S4-Lefschetz, L3b: traces over a block decomposition
--   * `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
--   * `S4.Def_RP_Lefschetz_BlockCone1`: S4-Lefschetz, L3e1a: the block decomposition of the perfect complex
--   * `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
--   * `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
--   * `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
--   * `S4.Def_RP_EtPi1Geo_IC`: S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map
--   * `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_GOS_C_B1b`: S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements
--   * `S4.Def_RP_EtPi1Geo_HConj`: S4-EtPi1Geo, part (2): reindexing `H¹_c` by conjugating the inertia family
--   * `S4.Def_RP_Lisse2D_Fam`: S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise
--   * `S4.Def_RP_Lisse2D_G2`: S4-Lisse2D, part 3: the G2 SUB-GATE (decision R27)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_9b.hex_ee.Def_RPLib_FX_Lisse2D_014
import Definitions.hex_db.hex_ba.Def_RPLib_FX_Lisse2D_015

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 018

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
* `S4.Def_RP_CurveCoh_Const`: S4-CurveCoh, part 1b: consequences of the exact sequence, and constant coefficients
* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S4.Def_RP_PicDescent_B2`: S4-PicDescent, part B2: a generic constant field extension in coordinates
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
* `S4.Def_RP_Kummer_Inf`: S4-Kummer K5c: Kummer classes at the boundary (generic core)
* `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
* `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
* `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
* `S4.Def_RP_CoreA_Div`: S4-CoreA part S1: the divisible part of an `l`-primary group with finite `A[l]`
* `S4.Def_RP_JacAlg_Kernel`: Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)
* `S4.Def_RP_PicDescent_H90`: S4-PicDescent, part D (H90): cyclic Hilbert 90 and norms of finite fields
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_FrobLift`: S4-CP4a, part f1 + f2: the constants and an arithmetic Frobenius lift exist
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
* `S4.Def_RP_JacLaw_Fam`: S4-JacLaw, file O6b: the Δ-ratio presentation in families
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacLaw_ShrinkA`: S4-JacLaw, file O10d-1: tools for shrinking a chunk
* `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
* `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
* `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacChunkB_Uniq`: Group chunk B6, part 1 (unit S4-JacChunkB): uniqueness of maps out of `G`
* `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
* `S4.Def_RP_DegPoly`: Degree polynomiality (unit S4-DegPoly, lemma L37 of `S4_COREB_ROUTE.md`)
* `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
* `S4.Def_RP_JacDivisors_I`: S4-JacDivisors I (O12 bridges: orders of sections at codimension-one points, affine charts)
* `S4.Def_RP_IntersectA_Top`: S4-IntersectA, file Top: general position by a dimension count (topology only)
* `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
* `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
* `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
* `S4.Def_RP_JacDivisors_C`: S4-JacDivisors C (O2 and helpers for Serre's hard direction)
* `S4.Def_RP_IntersectB_Fam1`: S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)
* `S4.Def_RP_IsogDegA_Trdeg`: S4-IsogDegA, file Trdeg: `K(A)` is finite over `φ^* K(A)` (O3 without the hypothesis)
* `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
* `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
* `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
* `S4.Def_RP_IntersectC_Dense`: S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)
* `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
* `S4.Def_RP_JacSymB_Coord`: S4-JacSymB, file D: a coordinate that is étale at finitely many points
* `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `S4.Def_RP_ThetaCube_GrB`: S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
* `S4.Def_RP_DegPoly_Cube`: Degree polynomiality, part 3: the quadratic relation from the cube relation (unit S4-DegPoly)
* `S4.Def_RP_JacAlg_Norm`: Core B algebra, part 2: `P_π` is monic of degree `2g` and `deg F = ∏ F(a)` (Milne 10.22, L5/L6)
* `S4.Def_RP_JacAlg_Res`: Core B algebra, part 7: resultants (unit S4-JacAlg, lemma L4 = Milne 10.21, steps R1 and R2)
* `S4.Def_RP_JacAlg_Charpoly`: Core B algebra, part 8: `P_π = charpoly(T_l π)` (unit S4-JacAlg, L4/L5 = Milne 10.20-10.22, steps C1, C2)
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_ArtinSchreier_Field`: S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
* `S4.Def_RP_PerfectCx_Cx`: S4-PD (5), E3: the cone complex and its free `Λ[Gf]` model
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
* `S4.Def_RP_Cone_E4SFree`: S4-PD E4S, part 1: a finite subgroup acting on `Λ[Gf]` by left multiplication
* `S4.Def_RP_Cone_E4SInd`: S4-PD E4S, part 4: sections and induction cocycles
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
* `S4.Def_RP_Swan_GlobE`: S4-Swan (K2), part 14: ramification index = order of the inertia group, for adic valuations
* `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
* `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
* `S4.Def_RP_CupDuality_GysD`: S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`
* `S4.Def_RP_CurveCoh_Shapiro`: S4-CurveCoh, part 4: Shapiro's lemma for a finite etale pushforward (K0c), degrees 0 and 1
* `S4.Def_RP_EtCompact_RelAlg`: S4-EtCompact, O9c assembly A1: the relative data of an extension (pure algebra)
* `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
* `S4.Def_RP_GOS_B_Loc`: S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)
* `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
* `S4.Def_RP_GOS_C_MASCH`: S4-GOS-C, part MASCH: coinvariants and invariants for groups of invertible order
* `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
* `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
* `S4.Def_RP_Lefschetz_PtTorsor`: S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor
* `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
* `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
* `S4.Def_RP_Lefschetz_ConeMapG`: S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients
* `S4.Def_RP_Lefschetz_BlockTr`: S4-Lefschetz, L3b: traces over a block decomposition
* `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
* `S4.Def_RP_Lefschetz_BlockCone1`: S4-Lefschetz, L3e1a: the block decomposition of the perfect complex
* `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
* `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_LisseDuality_Amb`: S4-CurveDuality O7d-P1d (T1): transport of the cohomology of a pair along a change of ambient group
* `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
* `S4.Def_RP_EtPi1Geo_IC`: S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map
* `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_GOS_C_B1b`: S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements
* `S4.Def_RP_EtPi1Geo_HConj`: S4-EtPi1Geo, part (2): reindexing `H¹_c` by conjugating the inertia family
* `S4.Def_RP_Lisse2D_Fam`: S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise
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

variable (R0 : Type) [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0] [Algebra R0 K]
  [IsFractionRing R0 K] [Algebra R0 L] [IsScalarTower R0 K L]

/-- The action of the cover group on the chart `integralClosure R0 L` (the cover over the base chart `Spec R0`). -/
noncomputable def chartAction : MulSemiringAction C.G (integralClosure R0 L) :=
  haveI := C.smulCommClass_chart K L R0
  inferInstance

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

variable {S : Type} (I : S → Subgroup G)

theorem twistc_fst (ψ : G) (τ : S → S) (h : S → Γ) (p : (Γ → M) × (S → M)) :
    (twistc ρ Γ ψ τ h p).1 = twist ρ Γ ψ p.1 := rfl

theorem twistc_snd (ψ : G) (τ : S → S) (h : S → Γ) (p : (Γ → M) × (S → M)) (s : S) :
    (twistc ρ Γ ψ τ h p).2 s = ρ ψ (ρ (h s) (p.2 (τ s)) - p.1 (h s)) := rfl

theorem twistc_mem_Z1c (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h)
    {p : (Γ → M) × (S → M)} (hp : p ∈ Z1c ρ Γ I) : twistc ρ Γ ψ τ h p ∈ Z1c ρ Γ I := by
  refine ⟨twist_mem_Z1 ρ Γ ψ hp.1, fun s g hg => ?_⟩
  have hg' := hp.2 (τ s) _ (bdryCompat_mem Γ I hI s g hg)
  have hc := Z1_conj ρ Γ hp.1 (h s) _ _ hg'
  have he : h s * ((h s)⁻¹ * conjΓ Γ ψ g * h s) * (h s)⁻¹ = conjΓ Γ ψ g := by group
  rw [he] at hc
  rw [twistc_fst, twistc_snd, twist_apply, hc, map_sub, rho_conj]

/-- Frobenius on `⊕_s M^{I_s}`: `b ↦ (s ↦ ρ(ψ) ρ(h_s) b_{τ s})`. -/
def frobBdry (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h) :
    bdryInv ρ Γ I →ₗ[k] bdryInv ρ Γ I where
  toFun b := ⟨fun s => ρ ψ (ρ (h s) (b.1 (τ s))), frobBdry_mem ρ Γ I ψ τ h hI b.2⟩
  map_add' b b' := by
    ext s
    simp
  map_smul' a b := by
    ext s
    simp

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

/-! ## Constant coefficients -/

section Constant

variable (s0 : S)

theorem bdryDiff_apply (b : bdryInv ρ Γ I) (s : {s // s ≠ s0}) :
    bdryDiff ρ Γ I s0 b s = (b : S → M) s - (b : S → M) s0 := rfl

theorem ker_bdryDiff (htriv : ∀ g : Γ, ρ g = 1) :
    LinearMap.ker (bdryDiff ρ Γ I s0) = LinearMap.range (h0ToBdry ρ Γ I) := by
  ext b
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hb
    refine ⟨⟨(b : S → M) s0, by rw [H0_eq_top_of_trivial ρ Γ htriv]; trivial⟩, ?_⟩
    apply Subtype.ext
    funext s
    by_cases hs : s = s0
    · subst hs
      rfl
    · have h := congrFun hb ⟨s, hs⟩
      rw [bdryDiff_apply, Pi.zero_apply, sub_eq_zero] at h
      exact h.symm
  · rintro ⟨m, rfl⟩
    funext s
    exact sub_self _

theorem bdryDiff_surjective (htriv : ∀ g : Γ, ρ g = 1) : Function.Surjective (bdryDiff ρ Γ I s0) := by
  classical
  intro f
  refine ⟨⟨fun s => if h : s = s0 then 0 else f ⟨s, h⟩, by
    rw [bdryInv_eq_top_of_trivial ρ Γ I htriv]; trivial⟩, ?_⟩
  funext s
  rw [bdryDiff_apply]
  simp [s.2]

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

theorem mem_pi1geo (σ : Pi1 A K) : σ ∈ pi1geo A K q ↔ ∀ x : maxUnram A K, IsConst q x → σ x = x := Iff.rfl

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

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {K : Type*} [Field K] [Algebra S K]
  [IsFractionRing S K]

theorem neg_log_nonneg_algebraMap (P : HeightOneSpectrum S) (a : S) :
    0 ≤ -WithZero.log (P.valuation K (algebraMap S K a)) :=
  neg_log_nonneg_of_valuation_le_one P (P.valuation_le_one a)

end Valuation

section NoPoles

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.Places

end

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

variable {Fq L}
variable {ι : Type*} [Fintype ι]

variable {F F'}
variable {c : Module.Basis ι Fq L}

theorem coordMap_apply (f : ι → F) : coordMap F F' c f = ∑ j, f j • algebraMap L F' (c j) := rfl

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

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

theorem mem_equiv_pow_iff (e : S ≃+* S) (P : HeightOneSpectrum S) (r : S) (n : ℕ) :
    e r ∈ (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal ^ n ↔ r ∈ P.asIdeal ^ n := by
  rw [equiv_asIdeal, ← Ideal.map_pow, ← Ideal.comap_symm, Ideal.mem_comap]
  simp

end Generic

section FF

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

instance : IsScalarTower Fq Fq[X] (GalE0 Fq F) :=
  isScalarTower_of_towers Fq Fq[X] (RatFunc Fq) (GalE0 Fq F)

instance : IsGalois (RatFunc Fq) (GalE0 Fq F) :=
  IsGalois.of_separable_splitting_field (Algebra.IsSeparable.isSeparable (RatFunc Fq) (primPB Fq F).gen)

end Closure

end RamanujanPetersson.ZetaSB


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

theorem compat_poly (hx : algebraMap F F' (xF Fq F) = xF L F') (p : Fq[X]) :
    algebraMap L[X] F' (p.map (algebraMap Fq L)) = algebraMap F F' (algebraMap Fq[X] F p) :=
  RingHom.congr_fun (compat_poly_hom hx) p

end Compat

section Generic

end Generic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

variable {x0 G}

theorem good_map {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} {T T' : X.Etale} (g : T ⟶ V)
    (k : T' ⟶ T) {y : G.obj.obj (op T)} (hy : Good x0 G μ g y) :
    Good x0 G μ (k ≫ g) ((G.obj.map k.op).hom y) := fun a => by
  have e : (geomPtAt x0).point.fiber.map (k ≫ g) a =
      (geomPtAt x0).point.fiber.map g ((geomPtAt x0).point.fiber.map k a) :=
    Functor.map_comp_apply (geomPtAt x0).point.fiber k g a
  exact (FullAbs.germ_map x0 G k a y).trans ((hy ((geomPtAt x0).point.fiber.map k a)).trans (congrArg μ e.symm))

/-- **Local existence** on a chart trivialising `G` with at most one point over `x0`. -/
theorem exists_good_chart {μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0} (hμ : Equi x0 G μ)
    {T : Scheme.{u}} (h : T ⟶ X) [Etale h] (M : ModuleCat.{u} Λ) (e : (pull h Λ).obj G ≅ constSh Λ T M)
    (huniq : ∀ w₁ w₂ : T, h w₁ = x0 → h w₂ = x0 → w₁ = w₂) (g : (etComp h).obj (etId T) ⟶ V) :
    ∃ y : G.obj.obj (op ((etComp h).obj (etId T))), Good x0 G μ g y := by
  by_cases hne : Nonempty ((geomPtAt x0).point.fiber.obj ((etComp h).obj (etId T)))
  swap
  · exact ⟨0, fun b => (hne ⟨b⟩).elim⟩
  obtain ⟨b0⟩ := hne
  have hc0 : h (((geomPtAt x0).liftOf b0).left
      (IsLocalRing.closedPoint (SeparableClosure (X.residueField x0)))) = (geomPtAt x0).center :=
    (LocalEx.centre_over_chart x0 h b0).trans (center_geomPtAt x0).symm
  obtain ⟨t, -, htx⟩ := exists_geomPt_lift (Y := T) h (geomPtAt x0) _ hc0
  have key : ∀ P : GeomPt X, t.map h = P → ∃ b' : P.point.fiber.obj ((etComp h).obj (etId T)),
      ∀ v : (P.stalkF Λ).obj G, ∃ y : G.obj.obj (op ((etComp h).obj (etId T))),
        (P.point.toPresheafFiber _ b' G.obj).hom y = v := by
    rintro P rfl
    exact ⟨liftX h t t.top, fun v => exists_germ_of_triv h G M e t v⟩
  obtain ⟨b', hb'⟩ := key _ htx
  obtain ⟨y, hy⟩ := hb' (μ ((geomPtAt x0).point.fiber.map g b'))
  refine ⟨y, fun b => ?_⟩
  have hab := huniq _ _ (LocalEx.centre_over_chart x0 h b') (LocalEx.centre_over_chart x0 h b)
  obtain ⟨σ, rfl⟩ := Trans.exists_galAct_eq x0 _ b' b hab
  have hnat := ConcreteCategory.congr_hom ((galAct x0 σ).naturality g) b'
  simp only [CategoryTheory.comp_apply] at hnat
  exact (Trans.galRep_germ x0 Λ G σ _ b' y).symm.trans ((congrArg (galRep Λ G x0 σ) hy).trans
    ((hμ σ _).symm.trans (congrArg μ hnat)))

end RamanujanPetersson.EtCompact.RelFull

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

/-- HEADLINE (C2a, decomposition = inertia): when `A → B ⧸ 𝔓` is onto, an automorphism preserving `𝔓` acts
trivially modulo `𝔓`. -/
theorem galB_sub_mem (hs : Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)))
    (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, b ∈ 𝔓 → galB σ b ∈ 𝔓) (b : integralClosure A Ω) :
    galB σ b - b ∈ 𝔓 := by
  obtain ⟨a, ha⟩ := exists_sub_mem 𝔓 hs b
  have h1 : galB σ b - b = galB σ (b - algebraMap A (integralClosure A Ω) a) -
      (b - algebraMap A (integralClosure A Ω) a) := by
    rw [map_sub, AlgHom.commutes]; ring
  rw [h1]
  exact 𝔓.sub_mem (hσ _ ha) ha

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

section Lift

variable (h : Function.Surjective (algebraMap K κ))

/-- `τ ∈ Gal(Ω/E_κ)` as an element of `Gal(Ω/κ)`. -/
abbrev resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) : Ω ≃ₐ[κ] Ω := τ.restrictScalars κ

theorem toPi1_resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) : toPi1 A K Ω κ (resκ A K Ω κ h τ) = 1 :=
  (toPi1_eq_one_iff A K Ω κ _).2 fun x => by
    have hx : emb A K Ω x ∈ Eκ A K Ω κ h := ⟨x, rfl⟩
    exact τ.commutes ⟨emb A K Ω x, hx⟩

end Lift

end RamanujanPetersson.EtCompact.InGal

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

theorem resTrIso_inv_gg (F : EtSh Λ X) (r : (etComp g).obj (etId U) ⟶ etId X) (z : F.obj.obj (op (etId X))) :
    (resTrIso g y Λ F).inv.hom (gg (geomPtAt (g y)) F z) =
      gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z) := by
  rw [← resTrIso_gg g y F r z]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ (gg (geomPtAt y) ((res g Λ).obj F) ((F.obj.map r.op).hom z)))
    (resTrIso g y Λ F).hom_inv_id

end Tr

end RamanujanPetersson.EtCompact.GGerm

end

end

-- ===== S4.Def_RP_Kummer_Inf =====
section

/-!
# S4-Kummer K5c: Kummer classes at the boundary (generic core)

`R0` is a chart of the boundary (for curves `R0 = Rinf`), `proChart A K R0` its integral closure in `K_U`.
* `mem_curveH1par_iff` (a): with trivial `ZMod N` coefficients, `kclass α ∈ H¹_par` iff `α` is fixed by the geometric
  boundary inertia `I_s ∩ π₁^geo`.
* `fixed_of_bdry_inertia` (b-core): an inertia element of the pro-chart fixing a finite level `M` fixes every `N`-th
  root of `a ∈ M` with `I^N (a) = 1` over `R0` (restriction to a finite level + `fixed_of_inertia`).
* `inertia_le_pi1geo`: boundary inertia fixes the constants (it lies in `π₁^geo`).
* `BdryLift` (explicit TRUE hypothesis: inertia groups surject under restriction) and `mem_maxUnram_of_fixed`
  (c-core): an element of `K_U` fixed by all boundary inertia lies in the maximal extension unramified over `R0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

theorem mem_Z1par_iff {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
    {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
    (I : S → Subgroup G) (c : Γ → M) :
    c ∈ Z1par ρ Γ I ↔ c ∈ Z1 ρ Γ ∧ ∀ s : S, ∃ b : M, ∀ g : Γ, (g : G) ∈ I s → c g = ρ g b - b := Iff.rfl

/-! ## (a) Parabolic Kummer classes -/

section Par

end Par

/-! ## Restriction of pro-chart inertia to finite levels -/

section Chart

end Chart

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

theorem IsConst.add' {x y : L} (hx : IsConst (p ^ e) x) (hy : IsConst (p ^ e) y) : IsConst (p ^ e) (x + y) := by
  obtain ⟨n, hn, h1, h2⟩ := isConst_common e hx hy
  exact ⟨n, hn, by rw [← pow_mul, add_pow_char_pow, h1, h2]⟩

theorem IsConst.sub' {x y : L} (hx : IsConst (p ^ e) x) (hy : IsConst (p ^ e) y) : IsConst (p ^ e) (x - y) := by
  obtain ⟨n, hn, h1, h2⟩ := isConst_common e hx hy
  exact ⟨n, hn, by rw [← pow_mul, sub_pow_char_pow, h1, h2]⟩

theorem IsConst.mul' {x y : L} (hx : IsConst (p ^ e) x) (hy : IsConst (p ^ e) y) : IsConst (p ^ e) (x * y) := by
  obtain ⟨n, hn, h1, h2⟩ := isConst_common e hx hy
  exact ⟨n, hn, by rw [← pow_mul, mul_pow, h1, h2]⟩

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

/-- **Matrix Newton identity** (log-derivative form): `C' = -C · Σ_k tr(A^(k+1)) X^k`, `C = charpolyRev A`. -/
theorem coe_derivative_charpolyRev (A : Matrix n n R) :
    ((derivative A.charpolyRev : R[X]) : PowerSeries R) =
      -(A.charpolyRev : PowerSeries R) * PowerSeries.mk fun k => trace (A ^ (k + 1)) := by
  set t : PowerSeries R := PowerSeries.X
  set AS : Matrix n n (PowerSeries R) := A.map PowerSeries.C
  set U : Matrix n n (PowerSeries R) := 1 - t • AS with hU
  set V : Matrix n n (PowerSeries R) := geomMat A
  have hUV : U * V = 1 := one_sub_X_smul_mul_geomMat A
  set M' : Matrix n n (PowerSeries R) := -(V * AS)
  have hUM : U * M' = -AS := by
    simp only [M', Matrix.mul_neg, ← Matrix.mul_assoc, hUV, Matrix.one_mul]
  let φ : R[X] →+* (PowerSeries R)[X] :=
    Polynomial.eval₂RingHom (Polynomial.C.comp PowerSeries.C) (X + Polynomial.C t)
  have hφ : ∀ p : R[X], φ p = taylor t (p.map PowerSeries.C) := by
    intro p
    simp [φ, taylor_apply, Polynomial.comp, Polynomial.eval₂_map]
  have h1 : φ A.charpolyRev =
      det (1 - (X + Polynomial.C t) • AS.map Polynomial.C) := by
    rw [charpolyRev, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [φ, AS, h] <;> ring
  have h2 : (1 : Matrix n n (PowerSeries R)[X]) - (X + Polynomial.C t) • AS.map Polynomial.C =
      U.map Polynomial.C * (1 + (X : (PowerSeries R)[X]) • M'.map Polynomial.C) := by
    have e1 : U.map Polynomial.C * M'.map Polynomial.C = -AS.map Polynomial.C := by
      rw [← Matrix.map_mul, hUM]
      ext i j
      simp
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, e1]
    ext i j
    by_cases h : i = j <;> simp [U, AS, h] <;> ring
  have h3 : (φ A.charpolyRev).coeff 1 = det U * trace M' := by
    rw [h1, h2, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Polynomial.coeff_C_mul,
      coeff_det_one_add_X_smul_one]
  have h4 : (φ A.charpolyRev).coeff 1 = ((derivative A.charpolyRev : R[X]) : PowerSeries R) := by
    rw [hφ, taylor_coeff_one, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval₂_C_X_eq_coe]
  rw [← h4, h3, coe_charpolyRev, Matrix.trace_neg, trace_geomMat_mul]
  ring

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

/-- RH equality: `‖c_i‖ ≤ B` and `‖Π c_i‖ = B^#c` force `‖c_i‖ = B`. -/
theorem norm_eq_of_norm_prod (c : Multiset ℂ) (B : ℝ) (hB : 0 < B) (hle : ∀ x ∈ c, ‖x‖ ≤ B)
    (hprod : ‖c.prod‖ = B ^ Multiset.card c) : ∀ x ∈ c, ‖x‖ = B := by
  have h := eq_of_prod_eq_pow B hB (c.map (‖·‖)) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg y)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx; exact hle y hy)
  rw [Multiset.card_map, ← norm_multiset_prod_eq] at h
  exact fun x hx => h.2.2 hprod ‖x‖ (Multiset.mem_map_of_mem _ hx)

variable {K : Type*} [Field K]

/-- Complex roots of a real (integer) polynomial `Π (1 - c_i X)` are conjugation-stable. -/
theorem conj_stable (c : Multiset ℂ) (L : ℤ[X])
    (hL : L.map (Int.castRingHom ℂ) = (c.map fun r => 1 - Polynomial.C r * X).prod) (h0 : (0 : ℂ) ∉ c) :
    c.map (starRingEnd ℂ) = c := by
  have h := congrArg (Polynomial.map (starRingEnd ℂ)) hL
  rw [Polynomial.map_map, RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ), hL,
    Polynomial.map_multiset_prod, Multiset.map_map] at h
  have h' : (c.map fun r => 1 - Polynomial.C r * X).prod =
      ((c.map (starRingEnd ℂ)).map fun r => 1 - Polynomial.C r * X).prod := by
    rw [h, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    simp
  refine (multiset_eq_of_prod_one_sub_eq c _ h0 ?_ h').symm
  intro hm
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp hm
  exact h0 ((map_eq_zero _).mp hy0 ▸ hy)

end Alg

section Mat

end Mat

section Concrete

open Places RR ZetaSB

end Concrete

end RamanujanPetersson.CP4a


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

/-- `D = l^k0 A` is divisible (by every `l^m`). -/
theorem divisible (m : ℕ) (y : A) (hy : y ∈ (smulHom A (l ^ k0)).range) :
    ∃ z ∈ (smulHom A (l ^ k0)).range, l ^ m • z = y := by
  obtain ⟨c, hc⟩ := range_subset_add hk0 htors m y (mem_range_smulHom.mp hy)
  exact ⟨l ^ k0 • c, mem_range_smulHom.mpr ⟨c, rfl⟩, by
    rw [← hc, smul_smul, ← pow_add, show m + k0 = k0 + m by ring]⟩

/-- `A = A[l^k0] + D`. -/
theorem decomp (x : A) : ∃ t d, l ^ k0 • t = 0 ∧ d ∈ (smulHom A (l ^ k0)).range ∧ x = t + d := by
  obtain ⟨c, hc⟩ := range_subset_add hk0 htors k0 (l ^ k0 • x) ⟨x, rfl⟩
  exact ⟨x - l ^ k0 • c, l ^ k0 • c, by rw [smul_sub, smul_smul, ← pow_add, hc, sub_self],
    mem_range_smulHom.mpr ⟨c, rfl⟩, (sub_add_cancel _ _).symm⟩

/-- `A ⧸ D` is finite. -/
theorem finite_quotient (hfin : {x : A | l • x = 0}.Finite) : Finite (A ⧸ (smulHom A (l ^ k0)).range) := by
  have : Finite {x : A | l ^ k0 • x = 0} := (finite_torsion_pow hfin k0).to_subtype
  refine Finite.of_surjective
    (fun t : {x : A | l ^ k0 • x = 0} => (QuotientAddGroup.mk (t : A) : A ⧸ (smulHom A (l ^ k0)).range)) ?_
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨t, d, ht, hd, rfl⟩ := decomp hk0 htors x
  exact ⟨⟨t, ht⟩, QuotientAddGroup.eq.mpr (by rwa [neg_add_cancel_left])⟩

end Stable

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_JacAlg_Kernel =====
section

/-!
# Core B algebra, part 6: the kernel count (unit S4-JacAlg, lemma L3 = route A2)

* `card_quotient_range` (K1): for `f` an endomorphism of a free finite `ℤ_l`-module with `det f ≠ 0`,
  `#(M ⧸ f M) = l ^ v_l(det f)` (Smith normal form over the PID `ℤ_l`).
* `card_ker_mod` (K2): for a matrix `B` over `ℤ_l` with `det B ≠ 0` and `N ≥ v_l(det B)`, the kernel of
  `B mod l^N` on `(ℤ/l^N)^n` has `l ^ v_l(det B)` elements. With `A[l^N] ≅ (ℤ/l^N)^n` this is
  `#Ker(b on A[l^∞]) = |det T_l b|_l⁻¹` (Milne p.52).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open Matrix Module

variable {l : ℕ} [hl : Fact l.Prime]

variable {M : Type*} [AddCommGroup M] [Module ℤ_[l] M] [Module.Free ℤ_[l] M] [Module.Finite ℤ_[l] M]

/-- K1: `#(M ⧸ f M) = l ^ v_l(det f)`. -/
theorem card_quotient_range (f : M →ₗ[ℤ_[l]] M) (hf : LinearMap.det f ≠ 0) :
    Nat.card (M ⧸ LinearMap.range f) = l ^ (LinearMap.det f).valuation := by
  classical
  set N := LinearMap.range f
  let b := Module.Free.chooseBasis ℤ_[l] M
  have hinj := injective_of_det_ne_zero f hf
  have h : Module.finrank ℤ_[l] N = Module.finrank ℤ_[l] M := LinearMap.finrank_range_of_inj hinj
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  have ab_eq := Submodule.smithNormalFormBotBasis_def b h
  let e' : M ≃ₗ[ℤ_[l]] N := b'.equiv ab (Equiv.refl _)
  have ha : ∀ i, (N.subtype ∘ₗ (e' : M →ₗ[ℤ_[l]] N)) (b' i) = a i • b' i := by
    intro i
    change (N.subtype (b'.equiv ab (Equiv.refl _) (b' i))) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdet' : LinearMap.det (N.subtype ∘ₗ (e' : M →ₗ[ℤ_[l]] N)) = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply, ha, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  have hassoc : Associated (LinearMap.det f) (∏ i, a i) := by
    rw [← hdet']
    have hf' : f = N.subtype ∘ₗ ((LinearEquiv.ofInjective f hinj : M ≃ₗ[ℤ_[l]] N) : M →ₗ[ℤ_[l]] N) := by
      ext x; rfl
    rw [hf']
    exact LinearMap.associated_det_comp_equiv N.subtype _ _
  have ha0 : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h
  have hp0 : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha0 i
  calc Nat.card (M ⧸ N) = ∏ i, Nat.card (ℤ_[l] ⧸ Ideal.span {a i}) := by
        rw [Nat.card_congr (Submodule.quotientEquivPiSpan N b h).toEquiv, Nat.card_pi]
    _ = ∏ i, l ^ (a i).valuation := Finset.prod_congr rfl fun i _ => card_quot_span _ (ha0 i)
    _ = l ^ (∑ i, (a i).valuation) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = l ^ (∏ i, a i).valuation := by rw [valuation_prod _ _ fun i _ => ha0 i]
    _ = l ^ (LinearMap.det f).valuation := by
        rw [← card_quot_span _ hp0, ← card_quot_span _ hf,
          Ideal.span_singleton_eq_span_singleton.mpr hassoc]

end RamanujanPetersson.JacAlg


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

end Hilbert90

section FiniteNorm

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

/-- **Norms of finite fields are surjective.** -/
theorem exists_pnorm_frob_eq (a : K) :
    ∃ b : L, pnorm (FiniteField.frobeniusAlgEquivOfAlgebraic K L) b (Module.finrank K L) = algebraMap K L a := by
  obtain ⟨b, hb⟩ := FiniteField.norm_surjective K L a
  exact ⟨b, by rw [pnorm_frob_eq_norm, hb]⟩

end FiniteNorm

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

/-- An `N`-th root (`N` prime to `r`) of a nonzero `c` with `c ^ (r ^ m) = c` is a constant. -/
theorem isConst_of_pow_eq {L : Type} [Field L] {r N m : ℕ} [NeZero N] (hr : 1 < r) (hm : 0 < m)
    (hrN : Nat.Coprime r N) {c u : L} (hc : c ^ (r ^ m) = c) (hc0 : c ≠ 0) (hu : u ^ N = c) : IsConst r u := by
  have hQ : 1 ≤ r ^ m := Nat.one_le_pow _ _ (by omega)
  have hM : u ^ (N * (r ^ m - 1)) = 1 := by rw [pow_mul, hu, pow_pred_eq_one hQ hc hc0]
  have hcop : Nat.Coprime r (N * (r ^ m - 1)) := Nat.Coprime.mul_right hrN (coprime_pow_sub_one (by omega) hm)
  have hpos : 0 < N * (r ^ m - 1) :=
    Nat.mul_pos (NeZero.pos N) (by have := Nat.one_lt_pow hm.ne' hr; omega)
  refine ⟨Nat.totient (N * (r ^ m - 1)), Nat.totient_pos.2 hpos, ?_⟩
  have h := Nat.ModEq.pow_totient hcop
  unfold Nat.ModEq at h
  rw [← pow_mod_eq_of_pow_eq_one hM, h, pow_mod_eq_of_pow_eq_one hM, pow_one]

end Generic

section Curve

section PsiMap

end PsiMap

end Curve

end

end Kummer
end RamanujanPetersson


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

theorem frobSet_mono (q a b : ℕ) : frobSet (A := A) (K := K) q (a * b) ⊆ frobSet q a := by
  intro σ hσ x hx
  exact hσ x (by rw [pow_mul]; exact pow_pow_iter hx b)

end FrobSet

section Exist

end Exist

end

end RamanujanPetersson.CP4a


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

theorem mem_fp (y : F) : y ∈ fp K F p ↔ ∃ z : F, z ^ p = y := by
  change y ∈ (frobenius F p).fieldRange ↔ _
  simp only [RingHom.mem_fieldRange, frobenius_def]

end Fp

section Pinsep

end Pinsep

section Main

end Main

end RamanujanPetersson.JacComplete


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

@[simp] theorem permHom_tprod (σ : Equiv.Perm (Fin g)) (b : Fin g → B) :
    permHom σ (PiTensorProduct.tprod k b) = PiTensorProduct.tprod k (fun i => b (σ.symm i)) := by
  simp [permHom, MultilinearMap.domDomCongr_apply]

/-! ### `k`-points of `X^g` are `g`-tuples of `k`-points of `X` -/

end RamanujanPetersson.JacSym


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

variable {a N : ℕ} (α : Basis (Fin a) k L') (β : Basis (Fin a ⊕ Fin N) k L)
variable {e : Fin N → B} (he : ∀ i, e i ∈ L)

theorem map_famPres (x : S →ₐ[k] k) :
    x (famPres c h hhL α β he) = presDet (secAt c h x) (secAt_mul_mem c h hhL x) α β he := by
  rw [presDet, Basis.det_apply, famPres, AlgHom.map_det]
  congr 1
  ext r (b | i)
  · have := congr_fun (congr_fun (map_famBlock c h hhL α β x) r) b
    simp only [Matrix.map_apply] at this
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, fromCols_apply_inl, this,
      Basis.toMatrix_apply, presFam, Sum.elim_inl]
  · simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, fromCols_apply_inr, Basis.toMatrix_apply,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, presFam, Sum.elim_inr]

variable (w : B) (hw : ∀ i, w * e i ∈ L)

theorem map_famDet (x : S →ₐ[k] k) :
    (famDet c h hhL α β he w hw).map x.toRingHom =
      (fromCols ((β.toMatrix fun b => (⟨secAt c h x * α b, secAt_mul_mem c h hhL x _ (α b).2⟩ : L)).map C)
        ((β.toMatrix fun i => (⟨e i, he i⟩ : L)).map C * scalar (Fin N) (X : k[X]) -
          (β.toMatrix fun i => (⟨w * e i, hw i⟩ : L)).map C)).det := by
  rw [famDet, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext r (b | i)
  · have := congr_fun (congr_fun (map_famBlock c h hhL α β x) r) b
    simp only [Matrix.map_apply] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, fromCols_apply_inl, Polynomial.coe_mapRingHom,
      Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, fromCols_apply_inr, Polynomial.coe_mapRingHom,
      Polynomial.map_map]
    have hx : (x : S →+* k).comp (algebraMap k S) = RingHom.id k := by
      ext t; simp
    rw [AlgHom.toRingHom_eq_coe, hx, Polynomial.map_id]

end Fam

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Good =====
section

/-!
# S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`

`NuData K F d` fixes, for `N = d + g`: an effective divisor `Hn` at infinity of degree `N`, a basis `h` of
`V_N = L(Hn) ∩ B`, test elements `χ`, an index `l0`, functionals `lam P'` killing `L(Hn - P')`, a divisor `H` at infinity
with elements `e_1..e_N ∈ L(H)`, and `w0 ∈ B`. The element `good ∈ Sym^d(B)` is the product of the
kernel coordinate `l0`, the `lam` values, `Δ_1` and the resultant of `Δ_{X - w0}` with its derivative.
At a point `y` of `Sym^d` with `y good ≠ 0`, the section `s = sec y` (the kernel line of `L(Hn - A)`)
has exact pole divisor `Hn` and `N` simple zeros, among them the `d` distinct points of `A`
(`zero_spec`, `map_det`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

theorem zeroFin_eq {k B : Type*} [Field k] [CommRing B] [Algebra k B] {s : B} {Z : Finset (B →ₐ[k] k)}
    (hZ : ∀ φ, φ ∈ Z ↔ φ s = 0) : zeroFin (k := k) s = Z := by
  have hf : {φ : B →ₐ[k] k | φ s = 0}.Finite := Z.finite_toSet.subset fun φ hφ => (hZ φ).2 hφ
  rw [zeroFin, dif_pos hf]
  ext φ
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hZ]

section Abs

/-! Abstract wrappers: over an abstract `B` the `Module.Free` instances on subspaces and quotients are found at once
(over `Places.Rfin K F` instance search fails or times out), so finiteness enters as an explicit argument. -/

end Abs

section Good

namespace NuData

end NuData

end Good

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

end Pts

section Morph

end Morph

section Uniq

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

theorem zeroFin_congr {s s' : B} (h : ∀ φ : B →ₐ[k] k, φ s = 0 ↔ φ s' = 0) :
    zeroFin (k := k) s = zeroFin (k := k) s' := by
  have e : {φ : B →ₐ[k] k | φ s = 0} = {φ | φ s' = 0} := Set.ext h
  unfold zeroFin
  rw [e]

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

instance (priority := high) finiteType_awayInst [Algebra.FiniteType K T] (u : T) :
    Algebra.FiniteType K (Localization.Away u) :=
  finiteType_away u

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

end Generic

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]

namespace StrictChunk

end StrictChunk

namespace StrictChunk

variable (C : StrictChunk sX)

lemma lam_ne (a : X) (ha : IsClosed {a}) : ((secL a ha ⁻¹ᵁ C.Ω : X.Opens) : Set X).Nonempty := by
  obtain ⟨z, hzΩ, hz, hza⟩ := C.fib_left a ha
  have hx := isClosed_snd z hz
  have e : secL a ha (pullback.snd sX sX z) = z :=
    closedPoint_pullback_ext sX sX _ _ (secL_isClosed a ha _ hx) hz
      (by rw [secL_apply_fst, hza]) (by rw [secL_apply_snd])
  exact ⟨_, (Scheme.Hom.mem_preimage _).2 (e ▸ hzΩ)⟩

lemma rho_ne (b : X) (hb : IsClosed {b}) : ((secR b hb ⁻¹ᵁ C.Ω : X.Opens) : Set X).Nonempty := by
  obtain ⟨z, hzΩ, hz, hzb⟩ := C.fib_right b hb
  have hx := isClosed_fst z hz
  have e : secR b hb (pullback.fst sX sX z) = z :=
    closedPoint_pullback_ext sX sX _ _ (secR_isClosed b hb _ hx) hz
      (by rw [secR_apply_fst]) (by rw [secR_apply_snd, hzb])
  exact ⟨_, (Scheme.Hom.mem_preimage _).2 (e ▸ hzΩ)⟩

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

theorem eq_pair (z : S ⊗[K] S →ₐ[K] K) : z = pair (z.comp includeLeft) (z.comp includeRight) :=
  tensor_ext (pair_incL _ _).symm (pair_incR _ _).symm

end Pair

section Num

end Num

section Lift

end Lift

section Ext

end Ext

end RamanujanPetersson.JacLaw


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

omit [IsAlgClosed k] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
instance rep_isOver (σ : Bir k X) : (rep σ).IsOver (Spec (.of k)) :=
  haveI := σ.1.2.2; inferInstanceAs (σ.1.1.toPartialMap.IsOver (Spec (.of k)))

/-- KL: a representative of `σ` defined at `x` shows that `rep σ` is defined at `x`, with the same value. -/
lemma rep_of_rep (f : X.PartialMap X) [f.IsOver (Spec (.of k))] (σ : Bir k X)
    (e : f.toRationalMap = σ.1.1) (x : X) (hx : x ∈ f.domain) :
    ∃ h : x ∈ (rep σ).domain, (rep σ).hom ⟨x, h⟩ = f.hom ⟨x, hx⟩ := by
  have h : x ∈ (rep σ).domain := by
    have := f.le_domain_toRationalMap hx
    rw [e] at this
    exact this
  exact ⟨h, apply_eq_of_toRationalMap_eq (k := k) ((rep_toRationalMap σ).trans e.symm) x h hx⟩

omit [IsAlgClosed k] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
lemma comp_rep_toRationalMap (σ τ : Bir k X) :
    ((rep σ).comp (rep τ)).toRationalMap = (τ * σ).1.1 := by
  rw [← Scheme.RationalMap.toRationalMap_comp]
  have key : ∀ (f f' g g' : X ⤏ X) [f.IsDominant] [f'.IsDominant], f = f' → g = g' →
      f.comp g = f'.comp g' := by
    intro f f' g g' _ _ h h'; subst h h'; rfl
  haveI := σ.1.2.1
  exact key _ σ.1.1 _ τ.1.1 (rep_toRationalMap σ) (rep_toRationalMap τ)

/-- The open where `σ` is defined and `σ⁻¹` is defined at the image. -/
noncomputable def W (σ : Bir k X) : X.Opens := ((rep σ).comp (rep σ⁻¹)).domain

omit [IsAlgClosed k] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
lemma mem_W {σ : Bir k X} {x : X} :
    x ∈ W σ ↔ ∃ hx : x ∈ (rep σ).domain, (rep σ).hom ⟨x, hx⟩ ∈ (rep σ⁻¹).domain :=
  mem_comp_domain _ _

omit [IsAlgClosed k] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
lemma W_le (σ : Bir k X) : W σ ≤ (rep σ).domain := fun _ hx => (mem_W.1 hx).1

omit [IsAlgClosed k] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
lemma dense_W (σ : Bir k X) : Dense ((W σ : X.Opens) : Set X) := ((rep σ).comp (rep σ⁻¹)).dense_domain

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

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
@[reassoc]
lemma t'_fst (i j l : D.J) :
    D.t' i j l ≫ pullback.fst _ _ ≫ (D.V j l).ι = pullback.fst _ _ ≫ D.t i j ≫ (D.V j i).ι := by
  unfold t'
  rw [pullback.lift_fst_assoc]
  exact liftO_ι _ _ _

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
lemma t'_snd (i j l : D.J) : D.t' i j l ≫ pullback.snd _ _ = pullback.fst _ _ ≫ D.t i j :=
  pullback.lift_snd _ _ _

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
lemma t'_fst_val (i j l : D.J) (p : (pullback (D.V i j).ι (D.V i l).ι : Scheme.{u})) :
    (pullback.fst (D.V j l).ι (D.V j i).ι (D.t' i j l p)).1 = (D.t i j (pullback.fst (D.V i j).ι (D.V i l).ι p)).1 :=
  congrArg (fun φ => φ p) (D.t'_fst i j l)

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
@[reassoc]
lemma t'_over (i j l : D.J) :
    D.t' i j l ≫ pullback.fst _ _ ≫ (D.V j l).ι ≫ X ↘ Spec (.of k) =
      pullback.fst _ _ ≫ (D.V i j).ι ≫ X ↘ Spec (.of k) := by
  rw [D.t'_fst_assoc, D.t_over]

end PtGlue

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

variable (H : Subgroup (Bir k X))

/-- Overlaps: `V σ τ := W (τ⁻¹ σ)`. -/
noncomputable def VH (σ τ : H) : X.Opens := W ((τ : Bir k X)⁻¹ * (σ : Bir k X))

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

lemma secL_eq_secR (x : X) (hx : IsClosed {x}) (z : X) (hz : IsClosed {z}) :
    secL (sX := X ↘ Spec (.of k)) x hx z = secR z hz x :=
  closedPoint_pullback_ext (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) _ _ (secL_isClosed x hx z hz)
    (secR_isClosed z hz x hx) ((secL_apply_fst x hx z).trans (secR_apply_fst z hz x).symm)
    ((secL_apply_snd x hx z).trans (secR_apply_snd z hz x).symm)

namespace StrictChunk

end StrictChunk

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

lemma isClosed_Ω (q : C.Ω) (hq : IsClosed {q.1}) : IsClosed ({q} : Set C.Ω) := isClosed_mk' C.Ω q.1 q.2 hq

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

/-- The open of the `x` with `(v, x)` in the range of `Ψ`. -/
noncomputable abbrev Uv (v : X) (hv : IsClosed {v}) : X.Opens :=
  secL (sX := X ↘ Spec (.of k)) v hv ⁻¹ᵁ C.Ψ.opensRange

/-- `x ↦ z ∈ Ω` with `Ψ z = (v, x)`. -/
noncomputable abbrev sv (v : X) (hv : IsClosed {v}) : (C.Uv v hv).toScheme ⟶ C.Ω.toScheme :=
  trS (secL (sX := X ↘ Spec (.of k)) v hv) C.Ψ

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

/-- Pointwise gluing of `k`-morphisms into a separated lft `k`-scheme `Y`. -/
noncomputable def glueY : T ⟶ Y :=
  (coverOfClosed sT P j hcov).glueMorphisms φ (glueY_compat sT sY P j φ hφ hcomp)

end GlueY

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_CommH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)

* `ChunkComm C`: the law of a strict group chunk is commutative at closed points, `m(a,b) = m(b,a)`.
* `lamB_eq_rhoB`, `H_comm_of_chunkComm`: then `λ_a = ρ_a` for every closed `a`, so the generators of `H` are central
  (every element of `H` commutes with every right translation, `H_comm_rhoB`) and `H` is commutative.
* `AffComm`, `chunkComm_toStrict`: commutativity of algebraic chunk data (`AffChunk`) at `K`-points passes to the
  strict chunk `toStrict`; `PreComm`, `affComm_toAff`: and from a `PreChunk` to its shrunken `toAff`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The law of a strict group chunk is commutative at closed points: `m(a,b) = m(b,a)`. -/
def ChunkComm {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (C : StrictChunk sX) : Prop :=
  ∀ z z' : C.Ω, IsClosed {z.1} → IsClosed {z'.1} →
    pullback.fst sX sX z'.1 = pullback.snd sX sX z.1 → pullback.snd sX sX z'.1 = pullback.fst sX sX z.1 →
    C.m z = C.m z'

end Strict

section Aff

end Aff

section Pre

end Pre

end RamanujanPetersson.JacComplete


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

/-- `ψ` is additive for the law of the chunk at closed points: `ψ (m(a,b)) = ψ a + ψ b`. -/
def ChunkAdd (C : StrictChunk (X ↘ Spec (.of k))) {A : Type*} [AddCommGroup A] (ψ : X → A) : Prop :=
  ∀ z : C.Ω, IsClosed {z.1} → ψ (C.m z) =
    ψ (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) z.1) +
      ψ (pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) z.1)

lemma exists_takes (σ : Bir k X) : ∃ x y : X, IsClosed {x} ∧ IsClosed {y} ∧ Takes σ x y := by
  obtain ⟨x, hx, hc⟩ := exists_closed_in k (rep σ).domain (rep σ).dense_domain.nonempty
  exact ⟨x, _, hc, isClosed_hom_apply (k := k) (rep σ) x hx hc, takes_self σ x hx⟩

/-- The class of `σ`: `ψ (σ x) - ψ x` at a chosen closed point. -/
noncomputable def Phi {A : Type*} [AddCommGroup A] (ψ : X → A) (σ : Bir k X) : A :=
  ψ (exists_takes σ).choose_spec.choose - ψ (exists_takes σ).choose

end PicH

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJVal =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values

* `specO K R`, `kptO x` (the `K`-point of `Spec R` at `x : R →ₐ[K] K`), `SpecMap_closedPoint`.
* `jMap φ : Spec R ⟶ J` (`Spec φ ≫ jX0`); its `K`-points have value `ψ(x ∘ φ)` (`jacPicEquiv_jMap`).
* `ajCls P0 Q = [Q] - [P0] ∈ Pic⁰`, `ajK P0 Q = jacPicEquiv⁻¹ (ajCls P0 Q)`, `ajPt P0 Q` (its point of `J`).
* **`ajMap P0 φ κ = const (κ - [Θ] - [P0]) * (jMap φ)⁻¹`** (group law on `Spec R ⟶ J`), with value
  `ajK P0 Q` at every `K`-point `x` with `ψ(x ∘ φ) = κ - [Θ] - [Q]` (`kptO_ajMap`, `ajMap_kpt`).
* **`ajPiece P0 c0 D c := ajMap P0 (lawMapP c0 D c) (kapP c0 D c)`** on the piece `Spec LocR`: value `ajPt P0 Q`
  (value lemmas for the piece: next file; see NOTES session 19).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section SpecPt

variable {K : Type u} [Field K]

/-- The `K`-point of `Spec R` at `x : R →ₐ[K] K`. -/
noncomputable def kptO {R : Type u} [CommRing R] [Algebra K R] (x : R →ₐ[K] K) :
    𝟙_ (Over (Spec (.of K))) ⟶ specO K R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (x : R →+* K))) (by
    refine (SpecMap_sR x).trans ?_
    show Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])

end SpecPt

section JMap

end JMap

section Piece

open Classical

end Piece

end RamanujanPetersson.JacComplete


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

/-- Numerically equivalent classes have the same self-intersection. -/
theorem self_eq_of_sub_mem {x y : M} (h : x - y ∈ numKer I) : I (fun _ => x) = I (fun _ => y) := by
  have := map_add_of_mem I h y
  rwa [sub_add_cancel] at this

end RamanujanPetersson.DegPoly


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

lemma finite_support_ord_inter {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (f : X.functionField) :
    ((U : Set X) ∩ Function.support (fun z => Scheme.ord f z)).Finite := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by rintro rfl; simp at hf
  refine ((finite_coheight_one_not_mem_basicOpen hU a ha).union
    (finite_coheight_one_not_mem_basicOpen hU b hb0)).subset ?_
  rintro z ⟨hzU, hz⟩
  have h1 : coheight z = 1 := by
    by_contra h; exact hz (Scheme.ord_eq_zero_of_coheight_neq_one h _)
  by_contra hmem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hmem
  apply hz
  have hA : algebraMap Γ(X, U) X.functionField a ≠ 0 := by
    rintro h; apply hf; rw [h, zero_div]
  have hB : algebraMap Γ(X, U) X.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Γ(X, U) X.functionField)).mpr hb0
  have hq : algebraMap Γ(X, U) X.functionField a / algebraMap Γ(X, U) X.functionField b ≠ 0 :=
    div_ne_zero hA hB
  have key := Scheme.ord_mul (x := z) hq hB
  rw [div_mul_cancel₀ _ hB] at key
  have e1 : Scheme.ord (algebraMap Γ(X, U) X.functionField a) z = 0 :=
    ord_germ_eq_zero a (hmem.1 hzU h1)
  have e2 : Scheme.ord (algebraMap Γ(X, U) X.functionField b) z = 0 :=
    ord_germ_eq_zero b (hmem.2 hzU h1)
  change Scheme.ord _ z = 0
  omega

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_I =====
section

/-!
# S4-JacDivisors I (O12 bridges: orders of sections at codimension-one points, affine charts)
* `ord_algebraMap_stalk`: `ord_z b = length (O_z ⧸ b)` for `b` in the stalk at a codimension-one point.
* `ord_germ_pos`: a nonzero section vanishing at `z` has positive order there.
* `ord_germ_eq_one`: a section whose germ generates the maximal ideal has order one.
* affine chart dictionary: `fromSpec_mem_basicOpen_iff`, `coheight_fromSpec`, `fromSpec_specializes_iff`,
  `fromSpec_mem`, `exists_fromSpec_eq`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

variable {X : Scheme.{u}}

section
variable [IsIntegral X] [IsLocallyNoetherian X]

/-- A nonzero section vanishing at a codimension-one point has positive order there. -/
lemma ord_germ_pos {U : X.Opens} [Nonempty U] {z : X} (hz : z ∈ U) (hz1 : coheight z = 1)
    {r : Γ(X, U)} (hr : r ≠ 0) (hzr : z ∉ X.basicOpen r) :
    0 < Scheme.ord (X.germToFunctionField U r) z := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hz r]
  refine ord_algebraMap_stalk_pos hz1 (germ_ne_zero hz hr) ?_
  rw [Scheme.mem_basicOpen X r z hz] at hzr
  exact (mem_maximalIdeal _).mpr hzr

/-- A section whose germ generates the maximal ideal at a codimension-one point has order one. -/
lemma ord_germ_eq_one {U : X.Opens} [Nonempty U] {z : X} (hz : z ∈ U) (hz1 : coheight z = 1)
    {r : Γ(X, U)} (hr : r ≠ 0)
    (hspan : Ideal.span {X.presheaf.germ U z hz r} = maximalIdeal (X.presheaf.stalk z)) :
    Scheme.ord (X.germToFunctionField U r) z = 1 := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hz r]
  exact ord_algebraMap_stalk_eq_one hz1 (germ_ne_zero hz hr) hspan

end

end RamanujanPetersson.JacDivisors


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

/-- The height bookkeeping of one cut: `height + j ≤ g` becomes `height + (j + 1) ≤ g`. -/
theorem height_step (S : Finset X) (H : Set X) (hH : IsClosed H) (hS : ∀ η ∈ S, η ∉ H) (j g : ℕ)
    (hht : ∀ η ∈ S, Order.height η + j ≤ g) :
    ∃ S' : Finset X, (⋃ η ∈ S, closure {η}) ∩ H ⊆ ⋃ ξ ∈ S', closure {ξ} ∧
      ∀ ξ ∈ S', Order.height ξ + ((j + 1 : ℕ) : ℕ∞) ≤ g := by
  obtain ⟨S', h1, h2⟩ := step S H hH hS
  refine ⟨S', h1, fun ξ hξ => ?_⟩
  obtain ⟨η, hη, hlt⟩ := h2 ξ hξ
  have hηfin : Order.height η < ⊤ :=
    lt_of_le_of_lt le_self_add (lt_of_le_of_lt (hht η hη) (ENat.natCast_lt_top g))
  have hξfin : Order.height ξ < ⊤ := lt_of_le_of_lt (Order.height_mono hlt.le) hηfin
  have h3 : Order.height ξ + 1 ≤ Order.height η :=
    Order.add_one_le_of_lt (Order.height_strictMono hlt hξfin)
  calc Order.height ξ + ((j + 1 : ℕ) : ℕ∞) = Order.height ξ + 1 + j := by push_cast; ring
    _ ≤ Order.height η + j := by gcongr
    _ ≤ g := hht η hη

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

/-- Finite over an affine integral locally Noetherian base. -/
theorem goodNbhd_of_isAffine {W T : Scheme.{u}} (q : W ⟶ T) [IsFinite q] [IsAffine T]
    [IsIntegral T] [IsLocallyNoetherian T] : GoodNbhd q := by
  haveI : IsAffine W := isAffine_of_isAffineHom q
  haveI : IsNoetherianRing Γ(T, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T⟩
  have hsq : IsPullback W.isoSpec.inv (Spec.map q.appTop) q T.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Iso.inv_comp_eq, ← Category.assoc,
      Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  exact GoodNbhd.of_isPullback hsq (goodNbhd_SpecMap q.appTop q.finite_appTop)

end RamanujanPetersson.IntersectA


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

theorem exists_gen (k : Type*) [Field k] [Infinite k] [Algebra k R] [IsDomain R] (I' : Ideal R)
    (S : Set (Ideal R)) (hS : S.Finite) (hmax : ∀ m ∈ S, m.IsMaximal)
    (hloc : ∀ m ∈ S, LocPrinAt I' m) :
    ∃ u ∈ I', ∃ s, (∀ m ∈ S, s ∉ m) ∧ ∀ y ∈ I', s * y ∈ span ({u} : Set R) := by
  by_cases hI : I' = ⊥
  · refine ⟨0, zero_mem _, 1, fun m hm h1 => (hmax m hm).ne_top ((eq_top_iff_one m).2 h1),
      fun y hy => ?_⟩
    rw [hI, mem_bot] at hy; simp [hy]
  have : Finite S := hS.to_subtype
  let M := I'.restrictScalars k
  let p : S → Submodule k M := fun m => ((m.1 * I').restrictScalars k).comap M.subtype
  have hp : ∀ m, p m ≠ ⊤ := by
    intro m htop
    apply mul_ne_self (hmax m.1 m.2) (hloc m.1 m.2) hI
    refine le_antisymm mul_le_right (fun y hy => ?_)
    have : (⟨y, hy⟩ : M) ∈ p m := htop ▸ Submodule.mem_top
    exact this
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  let Q : Ideal R := (span ({(x : R)} : Set R)).colon (I' : Set R)
  have hcol : ∀ m ∈ S, ∃ a ∉ m, a ∈ Q := by
    intro m hm
    obtain ⟨a, ham, ha⟩ := colon_of_notMem (hmax m hm) (hloc m hm) x.2 (hx ⟨m, hm⟩)
    exact ⟨a, ham, Submodule.mem_colon.2 (fun y hy => ha y hy)⟩
  have hnot : ¬ ((Q : Set R) ⊆ ⋃ i ∈ S, (((fun m : Ideal R => m) i : Ideal R) : Set R)) := by
    intro hsub
    obtain ⟨m, hm, hle⟩ := (subset_union_prime_finite hS (f := fun m : Ideal R => m) ⊤ ⊤
      (fun m hm _ _ => (hmax m hm).isPrime)).1 hsub
    obtain ⟨a, ham, ha⟩ := hcol m hm
    exact ham (hle ha)
  obtain ⟨s, hs, hsS⟩ := Set.not_subset.1 hnot
  exact ⟨x, x.2, s, fun m hm hsm => hsS (Set.mem_biUnion hm hsm),
    fun y hy => Submodule.mem_colon.1 hs y hy⟩

end Gen

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_JacDivisors_B =====
section

/-!
# S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
* `hasPDLT_restrict`: if `x` is `R`-regular and `E` is an `R ⧸ (x)`-module with `pd < n + 1`, then
  `pd_R E < n + 2`.
* `exists_hasPDLT_of_isRegularLocalRing`: over a regular local ring every finite module has finite
  projective dimension.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal
open scoped Pointwise

universe u

variable {R : Type u} [CommRing R]

/-- O3b: `pd_R E ≤ pd_{R/x} E + 1` for an `R ⧸ (x)`-module `E`, when `x` is `R`-regular. -/
theorem hasPDLT_restrict {x : R} (hx : IsSMulRegular R x) : ∀ (n : ℕ)
    (E : ModuleCat.{u} (R ⧸ span {x})), HasProjectiveDimensionLT E (n + 1) →
      HasProjectiveDimensionLT
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk (span {x}))).obj E) (n + 2) := by
  intro n
  induction n with
  | zero =>
    intro E hE
    have : Projective E := projective_iff_hasProjectiveDimensionLT_one.mpr hE
    let p : ModuleCat.of (R ⧸ span {x}) (E →₀ R ⧸ span {x}) ⟶ E :=
      ModuleCat.ofHom (Finsupp.linearCombination _ id)
    have : Epi p := (ModuleCat.epi_iff_surjective _).mpr
      (fun e => ⟨Finsupp.single e 1, by simp [p]⟩)
    let rt : Retract E (ModuleCat.of (R ⧸ span {x}) (E →₀ R ⧸ span {x})) :=
      ⟨Projective.factorThru (𝟙 E) p, p, Projective.factorThru_comp _ _⟩
    have := hasPDLT_restrict_finsupp hx E
    exact (rt.map (ModuleCat.restrictScalars (Ideal.Quotient.mk (span {x})))).hasProjectiveDimensionLT 2
  | succ n ih =>
    intro E hE
    let f : (E →₀ R ⧸ span {x}) →ₗ[R ⧸ span {x}] E := Finsupp.linearCombination _ id
    have surj : Function.Surjective f := fun e => ⟨Finsupp.single e 1, by simp [f]⟩
    have hS := LinearMap.shortExact_shortComplexKer surj
    have : Projective (ModuleCat.of (R ⧸ span {x}) (E →₀ R ⧸ span {x})) :=
      ModuleCat.projective_of_free Finsupp.basisSingleOne
    have hK := (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hE
    have hS' := hS.map_of_exact (ModuleCat.restrictScalars (Ideal.Quotient.mk (span {x})))
    have := hasPDLT_restrict_finsupp hx E
    exact hS'.hasProjectiveDimensionLT_X₃ (n + 2) (ih _ hK)
      (hasProjectiveDimensionLT_of_ge ((ModuleCat.restrictScalars (Ideal.Quotient.mk (span {x}))).obj
        (ModuleCat.of (R ⧸ span {x}) (E →₀ R ⧸ span {x}))) 2 (n + 3) (by omega))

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

/-- O2: over a local ring of depth zero, finite modules of finite projective dimension are free. -/
theorem free_of_depth_zero [IsLocalRing R] [IsNoetherianRing R] {s : R} (hs : s ≠ 0)
    (hsm : ∀ y ∈ maximalIdeal R, s * y = 0) : ∀ (n : ℕ) (M : ModuleCat.{u} R), Module.Finite R M →
      HasProjectiveDimensionLT M (n + 1) → Module.Free R M := by
  intro n
  induction n with
  | zero =>
    intro M _ hM
    have : Projective M := projective_iff_hasProjectiveDimensionLT_one.mpr hM
    have : Module.Projective R M := (IsProjective.iff_projective (R := R) M).mpr this
    exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    intro M _ hM
    classical
    obtain ⟨t, hcard, ht⟩ :=
      (Module.Finite.fg_top (R := R) (M := M)).exists_span_finset_card_eq_spanFinrank
    let f : (t →₀ R) →ₗ[R] M := Finsupp.linearCombination R (Subtype.val : t → M)
    have surj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
      simpa using ht
    have hmin : ∀ t' : Finset M, Submodule.span R (t' : Set M) = ⊤ → t.card ≤ t'.card := by
      intro t' ht'
      rw [hcard, ← ht']
      simpa using Submodule.spanFinrank_span_le_ncard_of_finite (R := R) t'.finite_toSet
    have hS := LinearMap.shortExact_shortComplexKer surj
    have : Projective (ModuleCat.of R (t →₀ R)) :=
      ModuleCat.projective_of_free Finsupp.basisSingleOne
    have hK := (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    have hKf : Module.Free R (LinearMap.ker f) := ih _ inferInstance hK
    have hsK : ∀ k : LinearMap.ker f, s • k = 0 := by
      intro k
      refine Subtype.ext (Finsupp.ext fun i => ?_)
      simp [hsm _ (coeff_mem_maximalIdeal_of_minimal t ht hmin _ (LinearMap.mem_ker.mp k.2) i)]
    have hK0 : Subsingleton (LinearMap.ker f) := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      let b := Module.Free.chooseBasis R (LinearMap.ker f)
      obtain ⟨i⟩ := b.index_nonempty
      apply hs
      simpa using congr_arg (fun v => b.repr v i) (hsK (b i))
    have inj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      fun c hc => congr_arg Subtype.val (Subsingleton.elim (⟨c, hc⟩ : LinearMap.ker f) 0))
    exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨inj, surj⟩)

end RamanujanPetersson.JacDivisors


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

variable {B M : Type u} [CommRing B] [CommRing M] [Algebra B M]

theorem exists_flat_basicOpen [IsNoetherianRing B] [Module.Finite B M] (𝔭 : Ideal B) [𝔭.IsPrime]
    (h : ∀ (𝔮 : Ideal M) [𝔮.IsPrime], 𝔮.comap (algebraMap B M) = 𝔭 →
      Module.Flat B (Localization.AtPrime 𝔮)) :
    ∃ b ∉ 𝔭, ∀ (𝔮 : Ideal M) [𝔮.IsPrime], algebraMap B M b ∉ 𝔮 →
      Module.Flat B (Localization.AtPrime 𝔮) := by
  set Sp := Algebra.algebraMapSubmonoid M 𝔭.primeCompl
  have := Module.finitePresentation_of_finite B M
  have := flat_semilocal 𝔭 h
  have : Module.Flat (Localization.AtPrime 𝔭) (Localization Sp) :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime 𝔭) 𝔭.primeCompl _).mpr
      inferInstance
  have : Module.Free (Localization.AtPrime 𝔭) (Localization Sp) :=
    Module.free_of_flat_of_isLocalRing
  have : IsLocalizedModule 𝔭.primeCompl
      (IsScalarTower.toAlgHom B M (Localization Sp)).toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr inferInstance
  have hmem : (⟨𝔭, inferInstance⟩ : PrimeSpectrum B) ∈ Module.freeLocus B M :=
    (Module.mem_freeLocus_of_isLocalization _ (Localization.AtPrime 𝔭) (Localization Sp)
      (IsScalarTower.toAlgHom B M (Localization Sp)).toLinearMap).mpr inferInstance
  obtain ⟨_, ⟨b, rfl⟩, hb, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem
      Module.isOpen_freeLocus
  have := Module.basicOpen_subset_freeLocus_iff.mp hsub
  exact ⟨b, hb, fun 𝔮 _ h𝔮 => flat_atPrime_of_flat_away b 𝔮 h𝔮 (flat_away_of_projective b)⟩

end Ring

section Scheme

end Scheme

section Const

end Const

end RamanujanPetersson.IntersectB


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

/-- `φ^*` is a `k`-algebra map. -/
theorem ffMap_comp_kMap [IsIntegral A.left] (φ : A ⟶ A) [IsDominant φ.left] :
    (ffMap φ.left).hom.comp (kMap A) = kMap A := by
  rw [kMap, ← CommRingCat.hom_comp, Category.assoc, Category.assoc, germ_ffMap,
    ← Category.assoc A.hom.appTop, ← Scheme.Hom.comp_appTop, Over.w φ]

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

omit [IsAlgClosed k] in
theorem kerMap_injective (χ : R →ₐ[k] k) : Function.Injective (kerMap χ (B := B)) := by
  intro ψ₁ ψ₂ h
  have hk : RingHom.ker ψ₁.1 = RingHom.ker ψ₂.1 := congrArg Subtype.val h
  refine Subtype.ext (AlgHom.ext fun b ↦ ?_)
  have hb : b - algebraMap k B (ψ₁.1 b) ∈ RingHom.ker ψ₂.1 := hk ▸ (by simp [RingHom.mem_ker])
  simp only [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at hb
  exact hb.symm

theorem kerMap_surjective [Algebra.IsIntegral R B] (χ : R →ₐ[k] k) :
    Function.Surjective (kerMap χ (B := B)) := by
  rintro ⟨P, hP, hPc⟩
  have hmax : (RingHom.ker χ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective χ fun c ↦ ⟨algebraMap k R c, by simp⟩
  haveI hPm : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P (hPc ▸ hmax)
  have hR : ∀ r : R, Ideal.Quotient.mk P (algebraMap R B r) = algebraMap k (B ⧸ P) (χ r) := by
    intro r
    have hmem : r - algebraMap k R (χ r) ∈ P.comap (algebraMap R B) := by
      rw [hPc, RingHom.mem_ker, map_sub, AlgHom.commutes]; simp
    rw [Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply] at hmem
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    exact hmem
  have hintk : Algebra.IsIntegral k (B ⧸ P) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) b
    refine ⟨p.map (χ : R →+* k), hpm.map _, ?_⟩
    rw [eval₂_map]
    have hc : (algebraMap k (B ⧸ P)).comp (χ : R →+* k) =
        (Ideal.Quotient.mk P).comp (algebraMap R B) := by
      ext r; exact (hR r).symm
    rw [hc, ← hom_eval₂, hp, map_zero]
  have hbij : Function.Bijective (algebraMap k (B ⧸ P)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] B ⧸ P := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ P)) hbij
  let ψ : B →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k P)
  have hψ : ∀ b : B, e (ψ b) = Ideal.Quotient.mk P b := fun b ↦ by simp [ψ]
  refine ⟨⟨ψ, AlgHom.ext fun r ↦ e.injective ?_⟩, Subtype.ext (Ideal.ext fun b ↦ ?_)⟩
  · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [hψ, hR]
    rfl
  · change b ∈ RingHom.ker ψ ↔ b ∈ P
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, ← hψ, map_eq_zero_iff e e.injective]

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

include halg in
theorem fiberPrimes_bijective : Function.Bijective (fiberPrimes f hV hU halg y hy) := by
  constructor
  · intro x₁ x₂ h
    have h' := primeIdealOf_injective hU (PrimeSpectrum.ext (congrArg Subtype.val h))
    exact Subtype.ext (by simpa using h')
  · rintro ⟨P, hP, hc⟩
    obtain ⟨⟨x, hxV⟩, hx⟩ := primeIdealOf_surjective hU ⟨P, hP⟩
    have h1 := IsAffineOpen.comap_primeIdealOf_appLE V hV (f ⁻¹ᵁ V) hU le_rfl hxV
    rw [Scheme.Hom.appLE_eq_app, ← halg, hx] at h1
    have h2 : hV.primeIdealOf ⟨f x, hxV⟩ = hV.primeIdealOf ⟨y, hy⟩ :=
      PrimeSpectrum.ext ((congrArg PrimeSpectrum.asIdeal h1).symm.trans hc)
    have hfx : f x = y := congrArg Subtype.val (primeIdealOf_injective hV h2)
    refine ⟨⟨x, hfx⟩, Subtype.ext ?_⟩
    change (hU.primeIdealOf ⟨x, _⟩).asIdeal = P
    rw [hx]

end SpecFib

section SelfField

end SelfField

end RamanujanPetersson.IsogDegA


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

/-- The `k`-algebra map `R → k[ε]` attached to a functional killing `(ker ev)²`. -/
def toDual (ev : R →ₐ[k] k) (l : R →ₗ[k] k)
    (hl : ∀ a b : R, ev a = 0 → ev b = 0 → l (a * b) = 0) : R →ₐ[k] DualNumber k :=
  AlgHom.ofLinearMap (toDualLin ev l)
    (by
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [toDualLin_fst, map_one, TrivSqZeroExt.fst_one]
      · rw [toDualLin_snd, TrivSqZeroExt.snd_one, ← map_one (algebraMap k R), dmap_algebraMap])
    (fun a b ↦ by
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [toDualLin_fst, map_mul, TrivSqZeroExt.fst_mul, toDualLin_fst, toDualLin_fst]
      · rw [toDualLin_snd, TrivSqZeroExt.snd_mul, toDualLin_fst, toDualLin_fst, toDualLin_snd,
          toDualLin_snd, dmap_mul ev l hl, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          smul_eq_mul, mul_comm (dmap ev l a)])

end Der

section Lambda

end Lambda

end RamanujanPetersson.IsogDegB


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

theorem left_closedPoint (t : DS k ⟶ A) (ht : ι0 k ≫ t = 1) :
    t.left (closedPoint (DualNumber k)) = pt A 1 := by
  rw [← ht, pt_comp]
  congr 1
  exact (DS_eq_closedPoint k _).symm

/-- Restriction along `ι0`. -/
noncomputable def resι : (DS k ⟶ A) →* (𝟙_ (Over (Spec (.of k))) ⟶ A) where
  toFun t := ι0 k ≫ t
  map_one' := MonObj.comp_one _
  map_mul' _ _ := MonObj.comp_mul _ _ _

end Tangent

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

variable {X : Scheme.{u}} (f : X ⟶ X)

/-- **Dom-1.** A locally quasi-finite endomorphism of an irreducible scheme with Noetherian
underlying space is dominant. -/
theorem isDominant_of_lqf [IrreducibleSpace X] [NoetherianSpace X] [LocallyQuasiFinite f] :
    IsDominant f := by
  have hη : genericPoint X ⤳ f (genericPoint X) :=
    (genericPoint_spec X).specializes (Set.mem_univ _)
  have hx : ∀ n, iter f n (genericPoint X) ⤳ iter f (n + 1) (genericPoint X) := fun n ↦ by
    rw [iter_succ_apply]; exact hη.map (iter f n).continuous
  let U : ℕ →o Opens X :=
    ⟨fun n ↦ ⟨(closure {iter f n (genericPoint X)})ᶜ, isClosed_closure.isOpen_compl⟩,
      monotone_nat_of_le_succ fun n ↦ by
        show (closure {iter f n (genericPoint X)})ᶜ ⊆ (closure {iter f (n + 1) (genericPoint X)})ᶜ
        exact Set.compl_subset_compl.2 (specializes_iff_closure_subset.1 (hx n))⟩
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.1 inferInstance U
  have hc : closure {iter f n (genericPoint X)} = closure {iter f (n + 1) (genericPoint X)} :=
    compl_injective (congrArg (fun V : Opens X ↦ (V : Set X)) (hn (n + 1) (Nat.le_succ n)))
  have he : iter f (n + 1) (genericPoint X) = iter f n (genericPoint X) :=
    ((specializes_iff_closure_subset.2 hc.le).antisymm (hx n)).eq
  rw [iter_succ_apply] at he
  have := lqf_iter f n
  exact isDominant_of_map_genericPoint f
    (((iter f n).isDiscrete_preimage_singleton (iter f n (genericPoint X))).eq_of_specializes
      hη rfl he).symm

end Iterate

section Variety

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IntersectC_Dense =====
section

/-!
# S4-IntersectC, file Dense: translates of a separating divisor are dense (L36, O7)

* `mem_support_effI_of_pos`: a point with positive coefficient lies in `supp (effI D)`.
* `coheight_iso`: isomorphisms of schemes keep the codimension of points.
* `finite_coheight_one`: a proper closed subset of an irreducible Noetherian scheme has finitely many
  points of codimension one.
* `transl_dense`: if the right translates of `supp D` separate `k`-points, the left translates of
  `supp D` by any infinite set of `k`-points are dense.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

section Top

end Top

section Dense

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- **TranslDense** (L36 a): if the right translates of `supp D` separate `k`-points, the left
translates of `supp D` by an infinite set of `k`-points are dense. -/
theorem transl_dense {D : AlgebraicCycle A.left ℤ} (hW : D ∈ weilDivisors A.left)
    (hsep : ∀ b b' : 𝟙_ (Over (Spec (.of k))) ⟶ A, b ≠ b' → ∃ a,
      pt A (b * a) ∈ ((effI D).support : Set A.left) ∧
        pt A (b' * a) ∉ ((effI D).support : Set A.left))
    (Z : Set (𝟙_ (Over (Spec (.of k))) ⟶ A)) (hZ : Z.Infinite) :
    closure (⋃ w ∈ Z, (ltransl A w).left ⁻¹' ((effI D).support : Set A.left)) = Set.univ := by
  classical
  have := noetherianSpace_left A
  have hfin : (Function.support D).Finite := support_finite_of_compact D
  by_contra hne
  have hS := isClosed_closure (s := ⋃ w ∈ Z, (ltransl A w).left ⁻¹' ((effI D).support : Set A.left))
  have hPfin : {z : A.left | 0 < D z}.Finite := hfin.subset fun z (hz : 0 < D z) => hz.ne'
  have : Finite {z : A.left | 0 < D z} := hPfin.to_subtype
  have hmaps : Set.MapsTo (fun w (z : {z : A.left | 0 < D z}) => (ltransl A w⁻¹).left z) Z
      (Set.pi Set.univ fun _ => {p | p ∈ closure (⋃ w ∈ Z, (ltransl A w).left ⁻¹'
        ((effI D).support : Set A.left)) ∧ Order.coheight p = 1}) := by
    intro w hw z _
    refine ⟨subset_closure (Set.mem_biUnion hw ?_), ?_⟩
    · show (ltransl A w).left ((ltransl A w⁻¹).left z) ∈ ((effI D).support : Set A.left)
      rw [ltransl_inv_apply]
      exact mem_support_effI_of_pos D hfin z.2
    · have := isIso_ltransl_left A w⁻¹
      show Order.coheight ((ltransl A w⁻¹).left z) = 1
      rw [coheight_iso]
      exact hW z.1 (show 0 < D z.1 from z.2).ne'
  obtain ⟨w, -, w', -, hww, heq⟩ := hZ.exists_ne_map_eq_of_mapsTo hmaps
    (Set.Finite.pi fun _ => finite_coheight_one hS hne)
  have hc : ∀ z, 0 < D z → (ltransl A (w * w'⁻¹)).left z = z := fun z hz => by
    have h : (ltransl A w⁻¹).left z = (ltransl A w'⁻¹).left z := congrFun heq ⟨z, hz⟩
    rw [← ltransl_comp_ltransl, Over.comp_left, Scheme.Hom.comp_apply, ← h, ltransl_inv_apply]
  obtain ⟨a, ha, hca⟩ := hsep 1 (w * w'⁻¹) fun h => hww (_root_.mul_inv_eq_one.mp h.symm)
  rw [_root_.one_mul] at ha
  apply hca
  rw [← ltransl_pt]
  obtain ⟨z, hz, hza⟩ := mem_support_effI D hfin ha
  have h := (specializes_iff_mem_closure.mpr hza).map (ltransl A (w * w'⁻¹)).left.continuous
  rw [hc z hz] at h
  exact h.mem_closed (effI D).support.isClosed (mem_support_effI_of_pos D hfin hz)

end Dense

end RamanujanPetersson.IntersectC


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

/-- **Every point of `W ⊗ C` over the `K`-point `w` lies on the line through `w`.** -/
lemma mem_range_cline (W C : Over (Spec (.of K))) (w : 𝟙_ (Over (Spec (.of K))) ⟶ W) {z : (W ⊗ C).left}
    (s : Spec (.of K)) (hz : (fst W C).left z = w.left s) : z ∈ Set.range (cline W C w).left := by
  obtain ⟨c, hc, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_cline W C w) z s hz
  exact ⟨c, hc⟩

end CLine

section Lines

open Classical

end Lines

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

/-- One point: `k[x] + P^m = B` when `x - φ x` is a uniformiser at `P = ker φ`. -/
theorem exists_poly_single (φ : B →ₐ[k] k) (x : B) (hx : x - algebraMap k B (φ x) ∉ RingHom.ker φ ^ 2)
    (m : ℕ) (b : B) : ∃ p : k[X], b - aeval x p ∈ RingHom.ker φ ^ m := by
  have : (RingHom.ker φ).IsMaximal := ker_isMaximal φ
  have hy := sub_algebraMap_mem_ker φ x
  have hPy := eq_span_sup_sq hy hx
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (pow_le_span_sup hy hPy m hp)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hu
    refine ⟨p + C (φ r) * (X - C (φ x)) ^ m, ?_⟩
    have he : b - aeval x (p + C (φ r) * (X - C (φ x)) ^ m) =
        (r - algebraMap k B (φ r)) * (x - algebraMap k B (φ x)) ^ m + v := by
      simp only [map_add, map_mul, aeval_C, map_pow, map_sub, aeval_X]
      linear_combination (-1 : B) * huv
    rw [he]
    refine add_mem ?_ hv
    rw [pow_succ']
    exact Ideal.mul_mem_mul (sub_algebraMap_mem_ker φ r) (Ideal.pow_mem_pow hy m)

end Coord

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaCube_Bas =====
section

/-!
# S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `b3 g : Fin (3g) → Fin 3`, three blocks of size `g` (`card_blk3`);
* `HS_apply_ne`, `deg_HS`: `H_S` lives at `P0`;
* `exists_fR`: a `K`-basis of `L(H)` inside `Rfin` when `H` has no finite part;
* **`exists_fR_HS`**: for an infinite `P0` and `r ≥ g`, a basis `h^S` of `L(H_S)` indexed by `Fin |S-block| ⊕ Fin r`.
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

theorem card_blk3 (g : ℕ) (b : Fin 3) : (blk (3 * g) (b3 g) {b}).card = g := by
  refine Finset.card_eq_of_equiv_fin
    { toFun := fun k => (finProdFinEquiv.symm k.1).2
      invFun := fun j => ⟨finProdFinEquiv (b, j), by
        simp only [blk, b3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Equiv.symm_apply_apply]⟩
      left_inv := fun k => Subtype.ext ?_
      right_inv := fun j => by simp }
  have hk : (finProdFinEquiv.symm k.1).1 = b := Finset.mem_singleton.mp (Finset.mem_filter.mp k.2).2
  show finProdFinEquiv (b, (finProdFinEquiv.symm k.1).2) = k.1
  rw [show (b, (finProdFinEquiv.symm k.1).2) = finProdFinEquiv.symm k.1 from Prod.ext hk.symm rfl,
    Equiv.apply_symm_apply]

section Bas

end Bas

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_GrB =====
section

/-!
# S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
* `sum_blk_tauS`, `sum_blk_fiber`: block sums;
* `grJ d S m fR`: `Σ_{b ∈ S} q_b^# trJ d (f_l f_l') + Σ_i f_l(m_i) f_l'(m_i)` on `J^3`;
* **`ffMap_det_grJ`**: `Φ3^# det (grJ) = (det_k)^2` (`det M^2 = det (Mᵀ M)`).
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

theorem sum_blk_tauS {M : Type*} [AddCommMonoid M] (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3))
    (φ : Fin n → M) : ∑ k ∈ blk n β S, φ k = ∑ j, φ (tauS n β S j) := by
  rw [blk, ← Finset.sum_coe_sort (Finset.univ.filter (fun k => β k ∈ S)),
    ← (Finset.univ.filter (fun k => β k ∈ S)).equivFin.symm.sum_comp]
  rfl

theorem sum_blk_fiber {M : Type*} [AddCommMonoid M] (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3))
    (φ : Fin n → M) : ∑ b ∈ S, ∑ k ∈ blk n β {b}, φ k = ∑ k ∈ blk n β S, φ k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := blk n β S) (t := S) (g := β)
    (fun k hk => (Finset.mem_filter.mp hk).2)]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => ⟨h ▸ hb, h⟩, fun h => h.2⟩

section GrB

end GrB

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

/-- `a ↦ B a b` as an additive map. -/
def polarHom (hQ0 : Q 0 = 0)
    (hcube : ∀ a b e : R, Q (a + b + e) - Q (a + b) - Q (a + e) - Q (b + e) + Q a + Q b + Q e = 0)
    (b : R) : R →+ N where
  toFun a := polar Q a b
  map_zero' := by simp [polar, hQ0]
  map_add' a e := polar_add_left hcube a e b

end Quad

end RamanujanPetersson.DegPoly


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

theorem homPoly_eval (a b : ℚ) :
    (D.homPoly a).eval b = ∑ k ∈ range (2 * g + 1), D.charPoly.coeff k * a ^ k * b ^ (2 * g - k) := by
  simp [homPoly, eval_finsetSum]

theorem homPoly_natDegree_le (a : ℚ) : (D.homPoly a).natDegree ≤ 2 * g := by
  unfold homPoly
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem homPoly_eval_zero (a : ℚ) : (D.homPoly a).eval 0 = D.charPoly.coeff (2 * g) * a ^ (2 * g) := by
  rw [homPoly_eval, Finset.sum_eq_single (2 * g)]
  · simp
  · intro k hk hne
    have : 2 * g - k ≠ 0 := by
      have := Finset.mem_range.mp hk; omega
    simp [zero_pow this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem homPoly_eval_mul (b n : ℚ) :
    (D.homPoly (b * n)).eval b = b ^ (2 * g) * D.charPoly.eval n := by
  rw [homPoly_eval, eval_eq_sum_range' (n := 2 * g + 1) (Nat.lt_succ_of_le D.charPoly_natDegree_le),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have : b ^ (2 * g) = b ^ k * b ^ (2 * g - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [this, mul_pow]; ring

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

theorem det_aeval_eq_resultant {R : Type*} [CommRing R] [IsDomain R] (A : Matrix n n R) (F : R[X]) :
    (aeval A F).det = resultant A.charpoly F (Fintype.card n) F.natDegree := by
  let L := AlgebraicClosure (FractionRing R)
  let φ : R →+* L := (algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R (FractionRing R))
  apply hφ
  have hmap : φ.mapMatrix (aeval A F) = aeval (φ.mapMatrix A) (F.map φ) := by
    refine map_aeval_eq_aeval_map ?_ F A
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  rw [RingHom.map_det, hmap, det_aeval_eq_resultant_of_isAlgClosed, ← resultant_map_map,
    RingHom.mapMatrix_apply, Matrix.charpoly_map, natDegree_map_eq_of_injective hφ]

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

/-- **C1 over `ℤ_l`.** -/
theorem norm_resultant_eq_of_int {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) {P Q : ℤ_[l][X]} (hP : P.Monic)
    (hQ : Q.Monic) (H : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
      ‖resultant P (F.map (Int.castRingHom ℤ_[l]))‖ = ‖resultant Q (F.map (Int.castRingHom ℤ_[l]))‖)
    (G : ℤ_[l][X]) : ‖resultant P G‖ = ‖resultant Q G‖ :=
  le_antisymm (norm_resultant_le_of_int hp hpl hP hQ H G)
    (norm_resultant_le_of_int hp hpl hQ hP (fun F hF => (H F hF).symm) G)

namespace DegreeData

end DegreeData

end RamanujanPetersson.JacAlg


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

variable {G B B' : Type} [Group G] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G B']

theorem inertia_eq_bot_iff_of_equiv (f : B ≃+* B') (hf : ∀ (σ : G) (b : B), f (σ • b) = σ • f b) :
    (∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) ↔
      (∀ Q' : Ideal B', Q'.IsPrime → Q'.inertia G = ⊥) := by
  refine ⟨inertia_eq_bot_of_equiv f hf, inertia_eq_bot_of_equiv f.symm ?_⟩
  intro σ b
  apply f.injective
  rw [hf, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end InertiaTransport

/-! ### Integral towers `R → S → K` give the same `K_U` -/

section Tower

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

end Apps

end

end Lefschetz
end RamanujanPetersson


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

theorem unramSet_eq_unrIn : unramSet A K = {L | UnrIn A K (AlgebraicClosure K) L} := rfl

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

/-- The integral closures of `A` in `L` and in its image under `e`. -/
def intClMap {L₁ : IntermediateField K Ω₁} {L₂ : IntermediateField K Ω₂} (e : L₁ ≃ₐ[K] L₂) :
    integralClosure A L₁ ≃+* integralClosure A L₂ where
  toFun x := ⟨e x, x.2.map (e.toAlgHom.restrictScalars A)⟩
  invFun x := ⟨e.symm x, x.2.map (e.symm.toAlgHom.restrictScalars A)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul e _ _)
  map_add' x y := Subtype.ext (map_add e _ _)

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

theorem root_pow_card {f : A} {y : AlgebraicClosure K}
    (hy : y ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K)) :
    y ^ Fintype.card Fq = y - algebraMap A (AlgebraicClosure K) f := by
  rw [mem_rootSet] at hy
  have h := hy.2
  simp only [asPoly, map_add, map_sub, map_pow, aeval_X, aeval_C] at h
  rw [IsScalarTower.algebraMap_apply A K (AlgebraicClosure K)]
  linear_combination h

theorem mem_rootSet_of_pow_card {f : A} {y : AlgebraicClosure K}
    (hy : y ^ Fintype.card Fq = y - algebraMap A (AlgebraicClosure K) f) :
    y ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K) := by
  rw [mem_rootSet]
  refine ⟨asPoly_ne_zero Fq A K f, ?_⟩
  simp only [asPoly, map_add, map_sub, map_pow, aeval_X, aeval_C]
  rw [← IsScalarTower.algebraMap_apply A K (AlgebraicClosure K), hy]
  ring

theorem asPolyA_monic (f : A) : (X ^ Fintype.card Fq - X + C f : A[X]).Monic := by
  have h1 : (1 : WithBot ℕ) < (Fintype.card Fq : WithBot ℕ) := by exact_mod_cast one_lt_card Fq
  have h0 : (0 : WithBot ℕ) < (Fintype.card Fq : WithBot ℕ) :=
    by exact_mod_cast Nat.zero_lt_of_lt (one_lt_card Fq)
  have he : (X ^ Fintype.card Fq - X + C f : A[X]) = X ^ Fintype.card Fq + (C f - X) := by ring
  rw [he]
  exact monic_X_pow_add ((degree_sub_le _ _).trans_lt
    (max_lt (degree_C_le.trans_lt h0) (degree_X_le.trans_lt h1)))

end Field

end ArtinSchreier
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

theorem cob_apply (hρ : IsOpen (ρ.ker : Set G)) (Γ' : Subgroup G) (m : M) (g : Γ') :
    (cob ρ hρ Γ' m : Γ' → M) g = ρ g m - m := rfl

theorem res_apply {Γ' : Subgroup G} (h : Γ' ≤ Γ) (c : Z1 ρ Γ) (g : Γ') :
    (res ρ Γ h c : Γ' → M) g = (c : Γ → M) ⟨g.1, h g.2⟩ := rfl

variable (hρ : IsOpen (ρ.ker : Set G))

variable (S) in
/-- `d⁰ m = (dm, (m)_s)`. -/
def cx0 : M →ₗ[k] Z1 ρ Γ × (S → M) := (cob ρ hρ Γ).prod (LinearMap.pi fun _ => LinearMap.id)

/-- `d¹ (c, b) = (c|_{Γ ⊓ I s} - d b_s)_s`. -/
def cx1 : Z1 ρ Γ × (S → M) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  LinearMap.pi fun s => res ρ Γ inf_le_left ∘ₗ LinearMap.fst k _ _ -
    cob ρ hρ (Γ ⊓ I s) ∘ₗ LinearMap.proj s ∘ₗ LinearMap.snd k _ _

end Generic

section Model

end Model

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

end Norm

section Cocycles

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf)

variable [Finite Gf] (S : Subgroup Gf) [Fintype S]

/-- `normSub` as a subrepresentation of `regRep` (left multiplication commutes with right multiplication). -/
def normRep (ϖ : Λ) : Subrepresentation (regRep Λ π) where
  toSubmodule := normSub S ϖ
  apply_mem_toSubmodule g v hv := (mem_normSub S ϖ _).2 fun s => by
    obtain ⟨z, hz⟩ := (mem_normSub S ϖ _).1 hv s
    exact ⟨regRep Λ π g z, by rw [regRep_apply, regRep_apply, mul_assoc, ← mul_sub, hz, mul_smul_comm]⟩

end Cocycles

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

theorem fixEquiv_apply (E₀ : IntermediateField K (maxUnram A K)) (Δ : Subgroup (Pi1 A K))
    (h : E₀.fixingSubgroup = Δ) (σ : Δ) (x : maxUnram A K) :
    fixEquiv A E₀ Δ h σ x = (σ : Pi1 A K) x := rfl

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

theorem rcRep_rcRep (x : Gf) : rcRep D (rcRep D x) = rcRep D x :=
  rcRep_eq_of_mem D (rcRep_mul_inv_mem D x)

variable [Fintype D]

/-- (F1) `D`-invariants of `Λ[Gf]` are norms. -/
theorem eq_nrmS_mul_of_inv [DecidableEq Gf] (a : MonoidAlgebra Λ Gf) (ha : ∀ d ∈ D, single d (1 : Λ) * a = a) :
    a = nrmS Λ D * ofCoeff (a.coeff.filter fun x => rcRep D x = x) := by
  ext y
  rw [coeff_nrmS_mul]
  have hy : y * (rcRep D y)⁻¹ ∈ D := by simpa [mul_inv_rev] using D.inv_mem (rcRep_mul_inv_mem D y)
  rw [Finset.sum_eq_single ⟨y * (rcRep D y)⁻¹, hy⟩]
  · have hc := rcRep_mul_inv_mem D y
    have h := congrArg (fun b : MonoidAlgebra Λ Gf => b.coeff (rcRep D y)) (ha _ hc)
    simp only [coeff_single_mul_apply, one_mul, mul_inv_rev, inv_inv, inv_mul_cancel_right] at h
    simp only [Finsupp.filter_apply, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    rw [if_pos (rcRep_rcRep D y)]
    exact h
  · intro d _ hd
    simp only [Finsupp.filter_apply]
    split_ifs with h
    · exfalso
      rw [rcRep_mul D _ y (D.inv_mem d.2)] at h
      exact hd (Subtype.ext (by show (d : Gf) = y * (rcRep D y)⁻¹; rw [h]; group))
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mapDomain_rcRep_eq [DecidableEq Gf] (U : MonoidAlgebra Λ Gf) :
    mapDomain (rcRep D) U = ofCoeff ((nrmS Λ D * U).coeff.filter fun x => rcRep D x = x) := by
  induction U using MonoidAlgebra.induction_linear with
  | zero => ext; simp [mapDomain_zero, Finsupp.filter_zero]
  | add a b ha hb => rw [mapDomain_add, ha, hb, mul_add, coeff_add, Finsupp.filter_add, ofCoeff_add]
  | single x r =>
    rw [mapDomain_single]
    ext y
    simp only [Finsupp.filter_apply, coeff_nrmS_mul, coeff_single, Finsupp.single_apply]
    by_cases hy : rcRep D y = y
    · by_cases hxy : y * x⁻¹ ∈ D
      · have hx : rcRep D x = y := by rw [← hy]; exact (rcRep_eq_of_mem D hxy).symm
        rw [if_pos hx, if_pos hy, Finset.sum_eq_single ⟨y * x⁻¹, hxy⟩]
        · rw [if_pos (by simp)]
        · intro d _ hd
          rw [if_neg]
          intro h
          exact hd (Subtype.ext (by show (d : Gf) = y * x⁻¹; rw [h]; group))
        · intro h
          exact absurd (Finset.mem_univ _) h
      · have hx : rcRep D x ≠ y := fun h => hxy (by rw [← h]; exact rcRep_mul_inv_mem D x)
        rw [if_neg hx, if_pos hy]
        refine (Finset.sum_eq_zero fun d _ => if_neg fun h => hxy ?_).symm
        rw [h]
        simp [mul_inv_rev]
    · have hx : rcRep D x ≠ y := fun h => hy (by rw [← h]; exact rcRep_rcRep D x)
      rw [if_neg hx, if_neg hy]

end Free

section Coinv

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf)

/-- `e(g σ g⁻¹) = g · e(σ)` for a cocycle `e` and `π σ = 1`. -/
theorem cocycle_conj {Δ : Subgroup G} (e : Z1 (regRep Λ π) Δ) (g σ : Δ) (hσ : π σ = 1) :
    (e : Δ → MonoidAlgebra Λ Gf) (g * σ * g⁻¹) = regRep Λ π (g : G) ((e : Δ → MonoidAlgebra Λ Gf) σ) := by
  have hc := ((mem_Z1 _ _ _).1 e.2).2
  have h1 : (e : Δ → MonoidAlgebra Λ Gf) 1 = 0 := Z1_one (regRep Λ π) Δ e.2
  have hσa : ∀ a, regRep Λ π (σ : G) a = a := fun a => by rw [regRep_apply, hσ, ← one_def, one_mul]
  have h2 := hc g g⁻¹
  rw [mul_inv_cancel, h1] at h2
  rw [hc (g * σ) g⁻¹, hc g σ]
  simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hσa]
  rw [add_right_comm, ← h2, zero_add]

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

end Ind

section Norm

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf]

open Classical in
/-- `Σ_{p ∈ P} [p q ∈ D] p = N_D · q⁻¹` for `D ≤ P`, `q ∈ P`. -/
theorem sum_single_ind (P D : Subgroup Gf) [Fintype P] [Fintype D] (hDP : D ≤ P) (q : Gf) (hq : q ∈ P) :
    ∑ p : P, single (p : Gf) (if (p : Gf) * q ∈ D then (1 : Λ) else 0) = nrmS Λ D * single q⁻¹ 1 := by
  ext y
  rw [coeff_mul_single_apply, coeff_nrmS, inv_inv, mul_one, coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  by_cases hy : y ∈ P
  · rw [Finset.sum_eq_single ⟨y, hy⟩ (fun p _ hp => if_neg fun h => hp (Subtype.ext h))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  · have hyq : ¬ y * q ∈ D := fun h => hy (by simpa using P.mul_mem (hDP h) (P.inv_mem hq))
    rw [Finset.sum_eq_zero fun (p : P) _ => if_neg fun h : (p : Gf) = y => hy (h ▸ p.2), if_neg hyq]

end Norm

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

/-- `W → coker f` as an intertwining map. -/
def cokMk : IntertwiningMap ρ (cokRep f) :=
  ⟨(LinearMap.range f.toLinearMap).mkQ, fun _ => LinearMap.ext fun _ => rfl⟩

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

/-- In characteristic `p`, the Abhyankar polynomial has the unit-derivative property `z · G'(z) = -N`. -/
theorem abhy_ud_of_cast {R : Type*} [CommRing R] [Algebra A R] {p : ℕ} (hp : (p : R) = 0) {N : ℕ}
    (hN : N ≠ 0) (f : A) {y : R} (hy : aeval y (abhy p N f) = 0) :
    y * aeval y (derivative (abhy p N f)) = -(N : R) := by
  rw [aeval_derivative_abhy p hN f y, pow_mul]
  rw [aeval_abhy] at hy
  push_cast
  linear_combination (N : R) * hy + ((N : R) * (y ^ N) ^ (p + 1)) * hp

variable {K : Type} [Field K] [Algebra A K]

/-- The roots of `g = abhy p 1 f` are `N`-th powers of roots of `abhy p N f`. -/
theorem udField_abhy_one_le [Nontrivial A] {p : ℕ} (hp : 0 < p) {N : ℕ} (hN : 0 < N) (f : A) :
    udField A K (abhy p 1 f) ≤ udField A K (abhy p N f) := by
  rw [IntermediateField.adjoin_le_iff]
  intro y hy
  have hy0 := (mem_rootSet.1 hy).2
  rw [aeval_map_algebraMap, aeval_abhy, pow_one] at hy0
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y hN
  have hzr : z ∈ ((abhy p N f).map (algebraMap A K)).rootSet (AlgebraicClosure K) := by
    rw [mem_rootSet]
    refine ⟨((abhy_monic hp hN f).map (algebraMap A K)).ne_zero, ?_⟩
    rw [aeval_map_algebraMap, aeval_abhy, hz]
    exact hy0
  rw [← hz]
  exact pow_mem (IntermediateField.subset_adjoin K _ hzr) N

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

theorem intValuation_algebraMap_eq_pow (c : A) :
    Q.intValuation (algebraMap A S c) =
      (Q.under A).intValuation c ^ Nat.card (Q.asIdeal.inertia H) := by
  have := liesOver_under (A := A) Q
  rw [← ramificationIdx'_under_eq_card (A := A) H Q]
  exact (HeightOneSpectrum.intValuation_liesOver (Q.under A) Q c).symm

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]

variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A S L]

/-- Additive form on `K = Frac A`: `v_Q(x) = |I| · v_p(x)`. -/
theorem adicAdd_algebraMap_eq (x : K) (m : ℤ) (hm : adicAdd (Q.under A) x = m) :
    adicAdd Q (algebraMap K L x) =
      (((Nat.card (Q.asIdeal.inertia H) : ℤ) * m : ℤ) : WithTop ℤ) := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hm
    exact WithTop.top_ne_coe hm
  have hx' : algebraMap K L x ≠ 0 := (map_ne_zero _).2 hx
  have := liesOver_under (A := A) Q
  rw [adicAdd_apply, negLogV_of_ne (L := K) _ hx] at hm
  have hm' : -log ((Q.under A).valuation K x) = m := WithTop.coe_inj.1 hm
  rw [adicAdd_apply, negLogV_of_ne Q hx', ← HeightOneSpectrum.valuation_liesOver L (Q.under A) Q x,
    ramificationIdx'_under_eq_card (A := A) H Q, log_pow, nsmul_eq_mul, ← hm']
  congr 1
  ring

end Core

end RamanujanPetersson.Swan

end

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

theorem le_fixF {X : IntermediateField K (AlgebraicClosure K)} (hXU : X ≤ maxUnram A K) {h : Pi1 A K}
    (hX : h ∈ (IntermediateField.restrict hXU).fixingSubgroup) : X ≤ fixF A h := fun y hy =>
  mem_fixF ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hX ⟨y, hXU hy⟩
    ((IntermediateField.mem_restrict hXU _).2 hy))

theorem mem_fix_of_le {X : IntermediateField K (AlgebraicClosure K)} (hXU : X ≤ maxUnram A K) {h : Pi1 A K}
    (hX : X ≤ fixF A h) : h ∈ (IntermediateField.restrict hXU).fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    fix_of_mem_fixF (hX ((IntermediateField.mem_restrict hXU _).1 hx))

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

variable {π Γ I}

theorem cosX_mem (t : CosT π Γ I) : cosX π Γ I t ∈ Γ := by
  unfold cosX
  split_ifs with h
  · exact Γ.one_mem
  · exact (Classical.choose_spec (Subgroup.mem_map.1 (Quotient.out t.2).2)).1

theorem cosX_base (s : S) :
    cosX π Γ I ⟨s, ((1 : Γ.map π) : (Γ.map π) ⧸ cosD π Γ I s)⟩ = 1 := by
  unfold cosX
  rw [if_pos rfl]

end Cos

section Act

end Act

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_CupDuality_GysD =====
section

/-!
# S4-CurveDuality O4G-4: `π₁(U) = φ^ℕ · π₁^geo · N` for every open `N`

Route G (session 44). `Γ_L` (`fixLev`) fixes the constants of level `L`; these sets are closed, directed, and
`⋂ Γ_L = π₁^geo`, so by compactness some `Γ_L` lies in the open set `π₁^geo · N` (`exists_fixLev_sub`). Any `ψ`
acts on `𝔽_{q^L} ⊆ K_U` as a power `x ↦ x^{q^j}` (`exists_pow_lev`, CP4a's `exists_frob_pow_of_finite`), as does `φ^j`
for a Frobenius lift `φ`; hence `(φ^j)⁻¹ ψ ∈ Γ_L` and `ψ = φ^j γ n` (`exists_frobPow_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace CupDuality

open Places PicDescent CurveCoh Kummer GalCover CP4a
open scoped Pointwise Polynomial

noncomputable section

section Gen

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem fixLev_mono (q a b : ℕ) : fixLev (A := A) (K := K) q (a * b) ⊆ fixLev q a := by
  intro σ hσ x hx
  exact hσ x (by rw [pow_mul]; exact pow_pow_iter hx b)

end Gen

section S3

end S3

end

end CupDuality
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

theorem coindOf_apply (φ : Γ → M) (hφ : EquivOnΓ Γ H σ φ) (y : Γ) :
    ((coindOf Γ H σ hcov φ hφ : coindV H.subtype σ) : G → M) y = φ y :=
  coindExt_apply Γ H σ hcov φ hφ y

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

section Phi

variable {I₀ : Type} [AddCommGroup I₀] [Module Λ I₀]

variable {E₁ E₂ : Type} [AddCommGroup E₁] [Module Λ E₁] [AddCommGroup E₂] [Module Λ E₂]
  {ρE₁ : Representation Λ P E₁} {ρE₂ : Representation Λ P E₂} {i₁ : M →ₗ[Λ] E₁} {i₂ : M →ₗ[Λ] E₂}
  {p₁ : E₁ →ₗ[Λ] Λ} {p₂ : E₂ →ₗ[Λ] Λ}

/-- **Additivity of the relative data**, when the lifts add up in `I₀`. -/
theorem relPair_add (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (h₁ : IsRepExt ρ ρE₁ i₁ p₁) (w₁ : E₁) (w₁' : S → E₁) (hp₁ : ∀ s, p₁ (w₁' s) = p₁ w₁)
    (h₂ : IsRepExt ρ ρE₂ i₂ p₂) (w₂ : E₂) (w₂' : S → E₂) (hp₂ : ∀ s, p₂ (w₂' s) = p₂ w₂)
    (ι : M →ₗ[Λ] I₀) (hι : Function.Injective ι) (T : P → I₀ →ₗ[Λ] I₀)
    (φ : E →ₗ[Λ] I₀) (hφ : ∀ m, φ (i m) = ι m) (hT : ∀ τ v, φ (ρE τ v) = T τ (φ v))
    (φ₁ : E₁ →ₗ[Λ] I₀) (hφ₁ : ∀ m, φ₁ (i₁ m) = ι m) (hT₁ : ∀ τ v, φ₁ (ρE₁ τ v) = T τ (φ₁ v))
    (φ₂ : E₂ →ₗ[Λ] I₀) (hφ₂ : ∀ m, φ₂ (i₂ m) = ι m) (hT₂ : ∀ τ v, φ₂ (ρE₂ τ v) = T τ (φ₂ v))
    (hsum : φ w = φ₁ w₁ + φ₂ w₂) (hsum' : ∀ s, φ (w' s) = φ₁ (w₁' s) + φ₂ (w₂' s)) :
    relPair h w w' hp = relPair h₁ w₁ w₁' hp₁ + relPair h₂ w₂ w₂' hp₂ := by
  refine relPair_eq_of h w w' hp ι hι φ hφ T hT _ _ (fun g => ?_) (fun s => ?_)
  · show ι (extCocycle h₁ w₁ g.1 + extCocycle h₂ w₂ g.1) = _
    rw [map_add, ← hφ₁, ← hφ₂, i_extCocycle, i_extCocycle, map_sub, map_sub, hT₁, hT₂, hsum, map_add]
    abel
  · show ι (relB h₁ w₁ w₁' hp₁ s + relB h₂ w₂ w₂' hp₂ s) = _
    rw [map_add, ← hφ₁, ← hφ₂, i_relB, i_relB, map_sub, map_sub, hsum, hsum' s]
    abel

end Phi

end RamanujanPetersson.EtCompact.RelAlg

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

/-- **Scaling of the relative data**, when the lifts scale in `I₀`. -/
theorem relPair_smul (h : IsRepExt ρ ρE i p) (w : E) (w' : S → E) (hp : ∀ s, p (w' s) = p w)
    (h₁ : IsRepExt ρ ρE₁ i₁ p₁) (w₁ : E₁) (w₁' : S → E₁) (hp₁ : ∀ s, p₁ (w₁' s) = p₁ w₁)
    (ι : M →ₗ[Λ] I₀) (hι : Function.Injective ι) (T : P → I₀ →ₗ[Λ] I₀)
    (φ : E →ₗ[Λ] I₀) (hφ : ∀ m, φ (i m) = ι m) (hT : ∀ τ v, φ (ρE τ v) = T τ (φ v))
    (φ₁ : E₁ →ₗ[Λ] I₀) (hφ₁ : ∀ m, φ₁ (i₁ m) = ι m) (hT₁ : ∀ τ v, φ₁ (ρE₁ τ v) = T τ (φ₁ v)) (r : Λ)
    (hsm : φ w = r • φ₁ w₁) (hsm' : ∀ s, φ (w' s) = r • φ₁ (w₁' s)) :
    relPair h w w' hp = r • relPair h₁ w₁ w₁' hp₁ :=
  relPair_eq_of h w w' hp ι hι φ hφ T hT (r • relPair h₁ w₁ w₁' hp₁).1 (r • relPair h₁ w₁ w₁' hp₁).2
    (fun g => by
      show ι (r • extCocycle h₁ w₁ g.1) = _
      rw [map_smul, ← hφ₁, i_extCocycle, map_sub, hT₁, hsm, map_smul, smul_sub])
    (fun s => by
      show ι (r • relB h₁ w₁ w₁' hp₁ s) = _
      rw [map_smul, ← hφ₁, i_relB, map_sub, hsm, hsm' s, smul_sub])

end RamanujanPetersson.EtCompact.RelAlg

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_GOS_B_Loc =====
section

/-!
# S4-GOS-B, part Loc: local trace bounds from the different (Riemann-Hurwitz input F2)

For a Dedekind extension `A → B` (`B` the integral closure of `A` in `L`, `L / K` finite separable):
* `mul_mem_of_val_le`, `val_le_of_mul_mem`: `x · I ⊆ B` iff `v_Q(x) ≤ exp (ord_Q I)` for all `Q`;
* `mem_dual_one_iff`, `mem_dual_one_of_val`, `val_le_of_mem_dual_one`: the trace dual of `B` is `𝔇⁻¹`
  in valuation form (`d_Q = ordI Q (differentIdeal A B)`);
* **`val_trace_le`** (F2): if `v_Q(y) ≤ exp (e_Q n + d_Q)` for every `Q` over `P`, then `v_P(Tr y) ≤ exp n`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace RamanujanPetersson.GOS

section ValCrit

end ValCrit

section Dual

end Dual

section Trace

variable {A K : Type*} {L : Type*} {B : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable [Module.Finite A B] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]

/-- **F2.** If `v_Q(y) ≤ exp (e_Q n + d_Q)` for every `Q` over `P`, then `v_P(Tr y) ≤ exp n`. -/
theorem val_trace_le (P : HeightOneSpectrum A) (n : ℤ) {y : L}
    (hy : ∀ Q : HeightOneSpectrum B, Q.asIdeal.LiesOver P.asIdeal →
      Q.valuation L y ≤ exp ((P.asIdeal.ramificationIdx' Q.asIdeal : ℤ) * n + ordI Q (differentIdeal A B))) :
    P.valuation K (Algebra.trace K L y) ≤ exp n := by
  classical
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  have := P.isMaximal
  obtain ⟨ϖ, hϖ⟩ := P.valuation_exists_uniformizer K
  set t : K := ϖ ^ n with ht_def
  have ht : P.valuation K t = exp (-n) := by
    rw [ht_def, map_zpow₀, hϖ, ← exp_zsmul, smul_neg, smul_eq_mul, mul_one]
  set y' : L := algebraMap K L t * y with hy'_def
  haveI := IsIntegralClosure.isLocalization A K L B
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B A⁰) y'
  obtain ⟨a, ha, has⟩ := Submonoid.mem_map.1 s.2
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hsa : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨J, hPJ, hspan⟩ := Ideal.eq_prime_pow_mul_coprime hsa P.asIdeal
  set k := Multiset.count P.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}))
  have hJ0 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hspan; exact hsa hspan
  obtain ⟨s0, hs0J, hs0P⟩ : ∃ s0 ∈ J, s0 ∉ P.asIdeal := by
    by_contra h
    push Not at h
    have h2 : P.asIdeal ⊔ J ≤ P.asIdeal := sup_le le_rfl h
    rw [hPJ] at h2
    exact P.isPrime.ne_top (top_le_iff.1 h2)
  have hs00 : s0 ≠ 0 := by rintro rfl; exact hs0P (Submodule.zero_mem _)
  have hvs0 : P.valuation K (algebraMap A K s0) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (P.intValuation_le_one s0)
      (not_lt.1 (mt (HeightOneSpectrum.intValuation_lt_one_iff_mem P s0).1 hs0P))
  set c : K := algebraMap A K s0 * t with hc_def
  have hcv : P.valuation K c = exp (-n) := by rw [hc_def, map_mul, hvs0, ht, one_mul]
  have hxy : algebraMap K L c * y = algebraMap K L (algebraMap A K s0) * y' := by
    rw [hc_def, hy'_def, map_mul, mul_assoc]
  have hx : algebraMap K L c * y ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) := by
    apply mem_dual_one_of_val
    intro Q
    by_cases hQ : Q.asIdeal.LiesOver P.asIdeal
    · have := hQ
      have hc : Q.valuation L (algebraMap K L c) =
          exp (-((P.asIdeal.ramificationIdx' Q.asIdeal : ℤ) * n)) := by
        rw [← HeightOneSpectrum.valuation_liesOver L P Q, hcv, ← exp_nsmul, nsmul_eq_mul, mul_neg]
      rw [map_mul, hc]
      calc exp (-((P.asIdeal.ramificationIdx' Q.asIdeal : ℤ) * n)) * Q.valuation L y
          ≤ exp (-((P.asIdeal.ramificationIdx' Q.asIdeal : ℤ) * n)) *
            exp ((P.asIdeal.ramificationIdx' Q.asIdeal : ℤ) * n + ordI Q (differentIdeal A B)) :=
            mul_le_mul' le_rfl (hy Q hQ)
        _ = exp (ordI Q (differentIdeal A B) : ℤ) := by rw [← exp_add]; congr 1; ring
    · set P' : HeightOneSpectrum A := Q.under A
      have hQP' : Q.asIdeal.LiesOver P'.asIdeal := ⟨rfl⟩
      have hne : ¬ P.asIdeal ^ k ≤ P'.asIdeal := by
        intro h
        have h1 : P.asIdeal ≤ P'.asIdeal := P'.isPrime.le_of_pow_le h
        exact hQ ⟨(P.isMaximal.eq_of_le P'.isPrime.ne_top h1).trans rfl⟩
      have hord : ordI P' J ≤ ordI P' (Ideal.span {s0}) :=
        (le_ordI_iff P' (by rwa [Ne, Ideal.span_singleton_eq_bot]) _).2
          (((Ideal.span_singleton_le_iff_mem _).2 hs0J).trans ((le_ordI_iff P' hJ0 _).1 le_rfl))
      have hordA : ordI P' (Ideal.span {a}) = ordI P' J := by
        rw [hspan, ordI_mul P' (pow_ne_zero _ P.ne_bot) hJ0, (ordI_eq_zero_iff P' (pow_ne_zero _ P.ne_bot)).2 hne,
          zero_add]
      have hle : P'.valuation K (algebraMap A K s0) ≤ P'.valuation K (algebraMap A K a) := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
          intValuation_eq_exp_ordI P' hs00, intValuation_eq_exp_ordI P' ha0, hordA]
        exact exp_le_exp.2 (neg_le_neg (by exact_mod_cast hord))
      have hle' : Q.valuation L (algebraMap K L (algebraMap A K s0)) ≤
          Q.valuation L (algebraMap K L (algebraMap A K a)) := by
        rw [← HeightOneSpectrum.valuation_liesOver L P' Q, ← HeightOneSpectrum.valuation_liesOver L P' Q]
        exact pow_le_pow_left' hle _
      have hab : algebraMap K L (algebraMap A K a) * y' = algebraMap B L b := by
        rw [← hbs, ← has, mul_comm, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      rw [hxy, map_mul]
      calc Q.valuation L (algebraMap K L (algebraMap A K s0)) * Q.valuation L y'
          ≤ Q.valuation L (algebraMap K L (algebraMap A K a)) * Q.valuation L y' := mul_le_mul' hle' le_rfl
        _ = Q.valuation L (algebraMap B L b) := by rw [← map_mul, hab]
        _ ≤ 1 := by rw [HeightOneSpectrum.valuation_of_algebraMap]; exact Q.intValuation_le_one b
        _ ≤ exp (ordI Q (differentIdeal A B) : ℤ) := by
          rw [← exp_zero]; exact exp_le_exp.2 (by positivity)
  obtain ⟨r, hr⟩ := trace_mem_of_mem_dual_one hx
  have hTr : Algebra.trace K L (algebraMap K L c * y) = c * Algebra.trace K L y := by
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have h1 : P.valuation K (c * Algebra.trace K L y) ≤ 1 := by
    rw [← hTr, ← hr, HeightOneSpectrum.valuation_of_algebraMap]; exact P.intValuation_le_one r
  rw [map_mul, hcv] at h1
  calc P.valuation K (Algebra.trace K L y)
      = exp n * (exp (-n) * P.valuation K (Algebra.trace K L y)) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ ≤ exp n * 1 := mul_le_mul' le_rfl h1
    _ = exp n := mul_one _

end Trace

end RamanujanPetersson.GOS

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

end Resid

section OrdLemmas

end OrdLemmas

section ValOne

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- If `w ∉ A` but `w P ⊆ A`, then `v_P(w) = exp 1`. -/
theorem val_eq_exp_one_of_mul_mem (P : HeightOneSpectrum A) {w : K}
    (hw : ∀ p ∈ P.asIdeal, w * algebraMap A K p ∈ (algebraMap A K).range)
    (hw' : w ∉ (algebraMap A K).range) : P.valuation K w = exp 1 := by
  have hv := val_le_of_mul_mem K P.ne_bot hw
  have hgt : 1 < P.valuation K w := by
    by_contra h
    push Not at h
    apply hw'
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro P'
    by_cases hP : P' = P
    · subst hP; exact h
    · have := hv P'
      rwa [ordI_of_ne (Ne.symm hP), Nat.cast_zero, exp_zero] at this
  have h1 : P.valuation K w ≤ exp 1 := by
    have := hv P
    rwa [ordI_self, Nat.cast_one] at this
  have hw0 : P.valuation K w ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
  rw [← exp_log hw0] at hgt h1 ⊢
  rw [← exp_zero, exp_lt_exp] at hgt
  rw [exp_le_exp] at h1
  congr 1
  omega

end ValOne

section Sharp

end Sharp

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

theorem coinvariantsKer_eq_ker_averageMap [Invertible (Fintype.card G : k)] :
    Coinvariants.ker ρ = LinearMap.ker ρ.averageMap := by
  apply le_antisymm
  · rw [Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, x⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, averageMap_comp_apply, sub_self]
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have h := mk_averageMap ρ v
    rw [hv, map_zero] at h
    exact (Coinvariants.mk_eq_zero ρ).1 h.symm

end Masch

section Sub

end Sub

end RamanujanPetersson.GOS

end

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

/-- Same over `E`: if `ρ` also fixes `E`, it fixes every `E`-unramified Galois `L' ⊆ M`. -/
theorem fix_of_unrIn {E M : IntermediateField K (AlgebraicClosure K)} (L' : IntermediateField E (AlgebraicClosure K))
    (hL' : UnrIn A E (AlgebraicClosure K) L') (hLM : ∀ x ∈ L', x ∈ M) [Normal K M]
    (Q : Ideal (integralClosure A M)) [Q.IsPrime] (ρ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hρE : ∀ x ∈ E, ρ x = x)
    (hρ : AlgEquiv.restrictNormalHom M ρ ∈ Q.inertia (M ≃ₐ[K] M)) : ∀ x ∈ L', ρ x = x := by
  obtain ⟨-, hgal, hun⟩ := hL'
  let ρE : AlgebraicClosure K ≃ₐ[E] AlgebraicClosure K :=
    { ρ.toRingEquiv with commutes' := fun e => hρE e e.2 }
  let fE : integralClosure A L' →+* integralClosure A M :=
    { toFun := fun y => ⟨⟨((y : L') : AlgebraicClosure K), hLM _ (y : L').2⟩,
        IntermediateField.coe_isIntegral_iff.mp
          (IntermediateField.coe_isIntegral_iff.mpr y.2 : IsIntegral A ((y : L') : AlgebraicClosure K))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hP : (Q.comap fE).IsPrime := Ideal.IsPrime.comap _
  have hin : AlgEquiv.restrictNormalHom L' ρE ∈ (Q.comap fE).inertia (L' ≃ₐ[E] L') := by
    intro y
    show fE (AlgEquiv.restrictNormalHom L' ρE • y - y) ∈ Q
    have h : AlgEquiv.restrictNormalHom M ρ • fE y - fE y ∈ Q := hρ (fE y)
    convert h using 2
    apply Subtype.ext; apply Subtype.ext
    show ((AlgEquiv.restrictNormalHom L' ρE (y : L') : L') : AlgebraicClosure K) - ((y : L') : AlgebraicClosure K)
      = ((AlgEquiv.restrictNormalHom M ρ (fE y : M) : M) : AlgebraicClosure K) - ((y : L') : AlgebraicClosure K)
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    rfl
  rw [hun _ hP, Subgroup.mem_bot] at hin
  intro x hx
  have h1 := AlgEquiv.restrictNormalHom_apply L' ρE ⟨x, hx⟩
  rw [hin] at h1
  exact h1.symm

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

/-- A chosen `Ē ≃ₐ[E] K̄`. -/
def ιE : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K :=
  IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure K)

end Pi1Sub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtTorsor =====
section

/-!
# S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor

For `B / A` with a finite group `G` acting (`A = B^G`, `Algebra.IsInvariant`) and every inertia group trivial
(unramified), and a field `Ω`:
* `hom_smul_free`: `w ∘ g = w` for a ring hom `w : B → Ω` forces `g = 1`;
* `hom_smul_trans`: two ring homs `w, w' : B → Ω` that agree on `A` differ by an element of `G`
  (`w' = w ∘ g`), provided the residue ring `B / ker w'` is finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtTorsor

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]

variable [Finite G] [SMulCommClass G A B] [Algebra.IsInvariant A B G]

/-- **Transitivity**: two ring homs `B → Ω` agreeing on `A` differ by an element of `G` (finite residue ring). -/
theorem hom_smul_trans (w w' : B →+* Ω) (hww : w.comp (algebraMap A B) = w'.comp (algebraMap A B))
    [Finite (B ⧸ RingHom.ker w')] : ∃ g : G, ∀ b, w' b = w (g • b) := by
  classical
  have hQ : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  have hQ' : (RingHom.ker w').IsPrime := RingHom.ker_isPrime w'
  have hww' : ∀ a : A, w (algebraMap A B a) = w' (algebraMap A B a) := fun a => RingHom.congr_fun hww a
  have hund : (RingHom.ker w).under A = (RingHom.ker w').under A := by
    ext a
    show w (algebraMap A B a) = 0 ↔ w' (algebraMap A B a) = 0
    rw [hww']
  obtain ⟨g0, hg0⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G (RingHom.ker w) (RingHom.ker w') hund
  -- `w'' = w ∘ g0⁻¹` has kernel `ker w'`
  let w'' : B →+* Ω := w.comp (MulSemiringAction.toRingHom G B g0⁻¹)
  have hw'' : ∀ b, w'' b = w (g0⁻¹ • b) := fun b => rfl
  have hker : ∀ b, b ∈ RingHom.ker w' → w'' b = 0 := by
    intro b hb
    rw [hg0, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hb
    rw [hw'']
    exact hb
  -- the residue field `κ = B ⧸ ker w'` and the two embeddings
  let P : Ideal A := (RingHom.ker w').under A
  have : (RingHom.ker w').LiesOver P := ⟨rfl⟩
  have : IsDomain (B ⧸ RingHom.ker w') := Ideal.Quotient.isDomain _
  letI : Field (B ⧸ RingHom.ker w') := (Finite.isField_of_domain (B ⧸ RingHom.ker w')).toField
  letI : Fintype (B ⧸ RingHom.ker w') := Fintype.ofFinite _
  let ι' : B ⧸ RingHom.ker w' →+* Ω := Ideal.Quotient.lift (RingHom.ker w') w' fun b hb => RingHom.mem_ker.1 hb
  let ι'' : B ⧸ RingHom.ker w' →+* Ω := Ideal.Quotient.lift (RingHom.ker w') w'' hker
  have hι'' : Function.Injective ι'' := ι''.injective
  have hι' : Function.Injective ι' := ι'.injective
  choose τ0 hτ0 using mem_range_of_finite ι'' ι'
  let τr : (B ⧸ RingHom.ker w') →+* (B ⧸ RingHom.ker w') :=
    { toFun := τ0
      map_one' := hι'' (by rw [hτ0, map_one, map_one])
      map_mul' := fun x y => hι'' (by rw [hτ0, map_mul, map_mul, hτ0, hτ0])
      map_zero' := hι'' (by rw [hτ0, map_zero, map_zero])
      map_add' := fun x y => hι'' (by rw [hτ0, map_add, map_add, hτ0, hτ0]) }
  have hτr : ∀ x, ι'' (τr x) = ι' x := hτ0
  let τa : (B ⧸ RingHom.ker w') →ₐ[A ⧸ P] (B ⧸ RingHom.ker w') :=
    { τr with
      commutes' := by
        intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        refine hι'' ?_
        show ι'' (τr (Ideal.Quotient.mk _ (algebraMap A B a))) = ι'' (Ideal.Quotient.mk _ (algebraMap A B a))
        rw [hτr]
        show w' (algebraMap A B a) = w (g0⁻¹ • algebraMap A B a)
        rw [smul_algebraMap, hww'] }
  have hτinj : Function.Injective τa := fun x y hxy =>
    hι' (by rw [← hτr, ← hτr]; exact congrArg ι'' hxy)
  let τ : (B ⧸ RingHom.ker w') ≃ₐ[A ⧸ P] (B ⧸ RingHom.ker w') :=
    AlgEquiv.ofBijective τa ⟨hτinj, Finite.injective_iff_surjective.1 hτinj⟩
  obtain ⟨⟨g1, hg1⟩, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective G P (RingHom.ker w') τ
  refine ⟨g0⁻¹ * g1, fun b => ?_⟩
  have h1 : τ (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (g1 • b) := by
    rw [← hτ]
    rfl
  have h2 : ι' (Ideal.Quotient.mk _ b) = ι'' (τa (Ideal.Quotient.mk _ b)) := (hτr _).symm
  calc w' b = ι' (Ideal.Quotient.mk _ b) := rfl
    _ = ι'' (τ (Ideal.Quotient.mk _ b)) := h2
    _ = ι'' (Ideal.Quotient.mk _ (g1 • b)) := by rw [h1]
    _ = w ((g0⁻¹ * g1) • b) := by rw [mul_smul]; rfl

end PtTorsor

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

theorem mem_blkH {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N) {x : Pi1 A K} :
    x ∈ blkH π g ζ hζ ↔ ∃ k : ℤ, π x = π g ^ k ∧ x ζ = (g ^ k) ζ := Iff.rfl

theorem g_mem_blkH {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N) : g ∈ blkH π g ζ hζ :=
  (mem_blkH π g ζ hζ).2 ⟨1, by rw [zpow_one], by rw [zpow_one]⟩

end BlockGrp

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtLift =====
section

/-!
# S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers

* `liftHom r hr π hker : G →* Gf` (`π` through a surjection `r` with `ker r ≤ ker π`), `liftHom_apply`;
* `card_fixed_blk_lift`: `card_fixed_blk` with `Γ`, `F`, `π` given upstairs (in `P`, e.g. `π₁(U)`), through
  `r : P →* G`: the count is `#{p ∈ π(Γ) | (p a)⁻¹ π(F) (p a) = γ}`;
* `mem_blkH_of_fix_iff` (`x ζ = ζ`: `x ∈ H_ω ↔ π x = 1`), `mem_blkH_of_ginv_iff` (`x ζ = g⁻¹ ζ`:
  `x ∈ H_ω ↔ π x = π g⁻¹`);
* `mem_fixRestrict_iff`, `isOpen_fixRestrict`, `resPt_eq_one_of_fix`: the fixer of a finite level `L ≤ K_U` is open
  and is `ker resPt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section LiftHom

variable {P G Gf : Type} [Group P] [Group G] [Group Gf]

theorem liftHom_apply (r : P →* G) (hr : Function.Surjective r) (π : P →* Gf) (hker : ∀ σ, r σ = 1 → π σ = 1)
    (σ : P) : liftHom r hr π hker (r σ) = π σ :=
  eq_of_lift_eq r π hker (hr (r σ)).choose_spec

end LiftHom

section PtLift

end PtLift

section BlkFix

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
variable {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 A K →* Gf) (g : Pi1 A K) (ζ : maxUnram A K)

/-- `x ζ = ζ` (not only `x ∈ π₁^geo`): `x ∈ H_ω ↔ π x = 1`. -/
theorem mem_blkH_of_fix_iff {q m : ℕ} (hq2 : 2 ≤ q) (hm : 0 < m)
    (hg : ∀ x : maxUnram A K, IsConst q x → g⁻¹ x = x ^ (q ^ m))
    [NeZero ((q ^ m) ^ Fintype.card Gf - 1)] (hζ : IsPrimitiveRoot ζ ((q ^ m) ^ Fintype.card Gf - 1))
    {x : Pi1 A K} (hxζ : x ζ = ζ) : x ∈ blkH π g ζ hζ ↔ π x = 1 := by
  have hr : 0 < Fintype.card Gf := Fintype.card_pos
  have hζc : IsConst q ζ := isConst_zeta (Gf := Gf) hq2 hm hζ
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

end BlkFix

section FixRestrict

end FixRestrict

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

theorem zPull_apply {Δ : Subgroup A} {Δ' : Subgroup B} (φ : Δ' →* Δ) (hφ : Continuous φ) (q : M →ₗ[k] N)
    (hq : ∀ (x : Δ') (m : M), q (ρ (φ x : A) m) = σ (x : B) (q m)) (c : Z1 ρ Δ) (x : Δ') :
    (zPull ρ σ φ hφ q hq c : Δ' → N) x = q ((c : Δ → M) (φ x)) := rfl

variable {Γ : Subgroup A} {Γ' : Subgroup B} {S : Type} (I : S → Subgroup A) (I' : S → Subgroup B)
  (φ : Γ' →* Γ) (hφ : Continuous φ)
  (φs : ∀ s, ↥(Γ' ⊓ I' s) →* ↥(Γ ⊓ I s)) (hφs : ∀ s, Continuous (φs s))

/-- The degree-1 cone map `Z¹(Γ; M) × M^S → Z¹(Γ'; N) × N^S`. -/
def K1pull (q : M →ₗ[k] N) (hq : ∀ (x : Γ') (m : M), q (ρ (φ x : A) m) = σ (x : B) (q m)) :
    Z1 ρ Γ × (S → M) →ₗ[k] Z1 σ Γ' × (S → N) :=
  (zPull ρ σ φ hφ q hq).prodMap (LinearMap.piMap fun _ => q)

/-- The degree-2 cone map `Π_s Z¹(Γ ⊓ I s; M) → Π_s Z¹(Γ' ⊓ I' s; N)`. -/
def K2pull (q : M →ₗ[k] N)
    (hqs : ∀ s (x : ↥(Γ' ⊓ I' s)) (m : M), q (ρ (φs s x : A) m) = σ (x : B) (q m)) :
    ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 σ (Γ' ⊓ I' s)) :=
  LinearMap.piMap fun s => zPull ρ σ (φs s) (hφs s) q (hqs s)

end Pull

section Ids

end Ids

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

/-- Headline: only the blocks fixed by `s` contribute to the trace. -/
theorem trace_eq_sum_fixed (P : ι → Module.End R V) (hsum : ∑ ω, P ω = 1)
    (hP : ∀ ω ω', P ω * P ω' = if ω = ω' then P ω else 0) (f : Module.End R V) (s : ι ≃ ι)
    (hf : ∀ ω, P (s ω) * f = f * P ω) :
    LinearMap.trace R V f =
      ∑ ω ∈ Finset.univ.filter (fun ω => s ω = ω), LinearMap.trace R V (P ω * f) := by
  rw [trace_eq_sum_blocks P hsum f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · rfl
  · refine trace_block_eq_zero P hP f s hf ω fun h' => h ?_
    have h'' := congrArg s h'
    rw [Equiv.apply_symm_apply] at h''
    exact h''.symm

end BlockTr

end Lefschetz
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

theorem kap_mul_right (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
    (y x : G') (hx : (x : G) ∈ Γ) : kap π hcov (y * x) = kap π hcov y * π x := by
  obtain ⟨c, hc, hyc, he⟩ := kap_spec π hcov y
  rw [he, ← map_mul]
  apply kap_eq π hHΓ hcov _ (Γ.mul_mem hc hx)
  have e : ((y * x : G') : G) * (c * x)⁻¹ = (y : G) * c⁻¹ := by
    rw [Subgroup.coe_mul]
    group
  rw [e]
  exact hyc

theorem kap_mul_left (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
    (h' y : G') (hh : (h' : G) ∈ H) : kap π hcov (h' * y) = kap π hcov y := by
  obtain ⟨c, hc, hyc, he⟩ := kap_spec π hcov y
  rw [he]
  apply kap_eq π hHΓ hcov _ hc
  have e : ((h' * y : G') : G) * c⁻¹ = (h' : G) * ((y : G) * c⁻¹) := by
    rw [Subgroup.coe_mul]
    group
  rw [e]
  exact H.mul_mem hh hyc

variable (σH : Representation k (H.subgroupOf G') k)

open Classical in
theorem coeff_jB [Finite Gf] (hΓ : Γ ≤ G') (a : Gf) (f : coindV (H.subgroupOf G').subtype σH) (x : Gf) :
    (jB π σH hΓ a f).coeff x = if hx : a * x⁻¹ ∈ Γ.map π then (f : G' → k) (yOf π hΓ hx) else 0 := rfl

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

theorem eB_regRep (ω : Blk (Γ.map π)) {x : G} (hx : x ∈ Γ) (m : MonoidAlgebra Λ Gf) :
    eB (Γ.map π) ω (regRep Λ π x m) = regRep Λ π x (eB (Γ.map π) ω m) :=
  eB_left (Γ.map π) (Subgroup.mem_map_of_mem π hx) ω m

variable [Γ.Normal]

theorem eB_op (ψ : G) (γ : Gf) (ω : Blk (Γ.map π)) (m : MonoidAlgebra Λ Gf) :
    eB (Γ.map π) (blkShift (Γ.map π) (π ψ) γ (map_mem_normalizer π ψ) ω)
        (LinearMap.mulRight Λ (single γ⁻¹⁻¹ (1 : Λ)) (regRep Λ π ψ m)) =
      LinearMap.mulRight Λ (single γ⁻¹⁻¹ (1 : Λ)) (regRep Λ π ψ (eB (Γ.map π) ω m)) := by
  rw [inv_inv]
  exact eB_shift (Γ.map π) (π ψ) γ (map_mem_normalizer π ψ) ω m

end Blocks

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

theorem twistc_comp (ψ ψ' : G) (τ τ' : S → S) (h h' : S → Γ) {p : (Γ → M) × (S → M)}
    (hp : p.1 ∈ Z1 ρ Γ) :
    twistc ρ Γ ψ τ h (twistc ρ Γ ψ' τ' h' p) =
      twistc ρ Γ (ψ * ψ') (τ' ∘ τ) (fun s => conjΓ Γ ψ' (h s) * h' (τ s)) p := by
  refine Prod.ext (funext fun g => ?_) (funext fun s => ?_)
  · simp only [twistc_fst, twist_apply, conjΓ_mul', map_mul, Module.End.mul_apply]
  · simp only [twistc_snd, twistc_fst, twist_apply, Function.comp_apply]
    rw [← rho_conj ρ Γ ψ' (h s), hp.2 (conjΓ Γ ψ' (h s)) (h' (τ s))]
    simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub, map_add]
    abel

/-! ## Inner twists act trivially -/

theorem bdryCompat_mul_geo {ψ : G} {τ : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ τ h) (γ0 : Γ) :
    BdryCompat Γ I (ψ * γ0) τ (fun s => γ0⁻¹ * h s) := by
  have h1 := bdryCompat_comp Γ I hI (bdryCompat_inner Γ I γ0)
  have e : (fun s => conjΓ Γ (γ0 : G) (h s) * γ0⁻¹) = fun s => γ0⁻¹ * h s := by
    funext s
    ext
    simp [mul_assoc]
  rw [e] at h1
  exact h1

/-! ## Powers -/

theorem bdryCompat_pow {ψ : G} {τ : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ τ h) (m : ℕ) :
    BdryCompat Γ I (ψ ^ m) τ^[m] (hpow Γ ψ τ h m) := by
  induction m with
  | zero =>
    intro s g hg
    simpa [hpow] using hg
  | succ m ih =>
    have h1 := bdryCompat_comp Γ I hI ih
    rw [← pow_succ'] at h1
    exact h1

theorem twistc_pow_zero (ψ : G) (τ : S → S) (h : S → Γ) {p : (Γ → M) × (S → M)} (hp : p.1 ∈ Z1 ρ Γ) :
    twistc ρ Γ (ψ ^ 0) τ^[0] (hpow Γ ψ τ h 0) p = p := by
  refine Prod.ext (funext fun g => ?_) (funext fun s => ?_)
  · simp only [twistc_fst, twist_apply, pow_zero, conjΓ_one', map_one, Module.End.one_apply]
  · simp [twistc_snd, hpow, Z1_one ρ Γ hp]

/-! ## Changing the correcting elements inside the inertia -/

theorem twistc_congr_h (ψ : G) (τ : S → S) (h h' : S → Γ) (hh : ∀ s, (((h s)⁻¹ * h' s : Γ) : G) ∈ I (τ s))
    {p : (Γ → M) × (S → M)} (hp : p ∈ Z1c ρ Γ I) : twistc ρ Γ ψ τ h' p = twistc ρ Γ ψ τ h p := by
  refine Prod.ext rfl (funext fun s => ?_)
  rw [twistc_snd, twistc_snd]
  congr 1
  rw [← mul_inv_cancel_left (h s) (h' s), hp.1.2, hp.2 (τ s) _ (hh s)]
  simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub]
  abel

/-! ## `H²_c` -/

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S] {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]

theorem eB_nrmS (D : Subgroup Gf) [Fintype D] (hD : D ≤ Γ.map π) (ω : Blk (Γ.map π)) (F : MonoidAlgebra Λ Gf) :
    eB (Γ.map π) ω (nrmS Λ D * F) = nrmS Λ D * eB (Γ.map π) ω F := by
  simp only [nrmS, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun d _ => eB_left (Γ.map π) (hD d.2) ω F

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf]

theorem totC_apply (F : MonoidAlgebra Λ Gf) : totC Λ Gf F = ∑ x, F.coeff x := rfl

theorem totC_single_mul (u : Gf) (F : MonoidAlgebra Λ Gf) : totC Λ Gf (single u 1 * F) = totC Λ Gf F := by
  simp only [totC_apply, coeff_single_mul_apply, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun x => rfl

theorem totC_mul_single (v : Gf) (F : MonoidAlgebra Λ Gf) : totC Λ Gf (F * single v 1) = totC Λ Gf F := by
  simp only [totC_apply, coeff_mul_single_apply, mul_one]
  exact Fintype.sum_equiv (Equiv.mulRight v⁻¹) _ _ fun x => rfl

theorem totC_single (x : Gf) (r : Λ) : totC Λ Gf (single x r) = r := by
  classical
  rw [totC_apply, Fintype.sum_eq_single x, coeff_single, Finsupp.single_eq_same]
  intro y hy
  rw [coeff_single, Finsupp.single_apply, if_neg (Ne.symm hy)]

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

theorem z1Tr_apply (h : Intw ρ₁ ρ₂ e) (c : Z1 ρ₁ Δ₁) (g : Δ₂) :
    (z1Tr h c : Δ₂ → M) g = (c : Δ₁ → M) (e.symm g) := rfl

theorem z1Tr_symm_apply (h : Intw ρ₁ ρ₂ e) (c : Z1 ρ₂ Δ₂) (g : Δ₁) :
    ((z1Tr h).symm c : Δ₁ → M) g = (c : Δ₂ → M) (e g) := rfl

/-- `H¹` transported along `e`. -/
def h1Tr (h : Intw ρ₁ ρ₂ e) : H1 ρ₁ Δ₁ ≃ₗ[k] H1 ρ₂ Δ₂ :=
  Submodule.Quotient.equiv _ _ (z1Tr h) (by
    ext x
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap]
    constructor
    · intro hx
      have := b1_comp h.symm hx
      show (x : Δ₂ → M) ∈ B1 ρ₂ Δ₂
      rw [← comp_symm_comp (e := e) (x : Δ₂ → M)]
      exact this
    · exact b1_comp h)

/-! ## The compactly supported part -/

/-! ## The boundary groups and the cone `H²` -/

end Tr

end

end CupDuality
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_FrobSpec =====
section

/-!
# S4-Lefschetz, L4h part 3: Frobenius data at the boundary

For boundary data `D` (points `P s` of the pro-chart, inertia `D.inertia s`):
* `FrobSpec D ψ τ h`: `ψ⁻¹ • P s = h_s • P (τ s)` (the defining property of `trueTau`/`trueH`);
  `frobSpec_true`, `frobSpec_compat` (gives `BdryCompat`), `frobSpec_mul_geo`, `frobSpec_pow` (with `hpow`);
* `frobSpec_disj`, `frobSpec_unique` (geometric stabilisers of boundary points lie in inertia);
  `frobH1c_eq_true`: the Frobenius on `H¹_c` of any `FrobSpec` datum is the one of `trueTau`/`trueH`;
* `geoLift`, `gen_frobMatch`, `gen_bdryCompat`: for a cover (ShapGen setting of `Def_RP_Lefschetz_ShapData`), Frobenius
  data on the cover and on the base satisfy `FrobMatch` (the hypothesis of `shapiroH1c_frob`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section Spec

end Spec

section Match

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]
variable {q q' : ℕ} {S T : Type} (r : Pi1 A' K' →* Pi1 A K) (hgeo : ∀ σ, r σ ∈ pi1geo A K q ↔ σ ∈ pi1geo A' K' q')

/-- Geometric correcting elements of the cover, as elements of `Γ ∩ H`. -/
def geoLift (h'' : T → pi1geo A' K' q') (t : T) : geoU (pi1geo A K q) r.range :=
  ⟨⟨r (h'' t), MonoidHom.mem_range.2 ⟨_, rfl⟩⟩, Subgroup.mem_subgroupOf.2 ((hgeo _).2 (h'' t).2)⟩

end Match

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

/-- `Λ' ⊗ V ≃ V'` from `f` onto with kernel in `t • V`. -/
def redEquiv (f : V →ₗ[Λ] V') (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → ∃ y, x = t • y) :
    Λ' ⊗[Λ] V ≃ₗ[Λ'] V' :=
  LinearEquiv.ofBijective _ (bijective_liftBaseChange t hsurj ht f hf hk)

end BC

section RedA

end RedA

section RedZ1

end RedZ1

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ClassCount =====
section

/-!
# S4-Lefschetz L2b: class traces of `F^m` from twisted counts

The Lefschetz numbers of the powers of the Frobenius reduce along `Λ → Λ/(ϖ)` (`lefschetz_frob_pow_red`). Combined
with the centraliser formula `Σ (-1)^i Tr(γ⁻¹ ∘ F^m | PC^i) = |Z(γ)| · L(F^m)[γ]` (Hattori–Stallings) at the level
`ℤ/l^(n+k)` and the cancellation of the non-unit `|Z(γ)|` (`cast_eq_of_mul_eq'`), a twisted count
`Σ (-1)^i Tr(γ⁻¹ ∘ F^m | PC^i) = |Z(γ)| · N_γ` at level `n + k` gives `L(F^m)[γ] = N_γ` at level `n`
(`lefschetz_pow_eq_count`), as soon as `l^k` kills the `l`-part of `|Gf|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct PerfectCx

noncomputable section

/-- Cancellation of any nonzero factor whose `l`-adic valuation is at most `k` (its prime-to-`l` part is a unit). -/
theorem cast_eq_of_mul_eq' {l : ℕ} (hl : l.Prime) (n k a : ℕ) (ha : a ≠ 0) (hv : a.factorization l ≤ k)
    (x y : ZMod (l ^ (n + k))) (h : (a : ZMod (l ^ (n + k))) * x = a * y) :
    ZMod.castHom (lvl_dvd l n k) (ZMod (l ^ n)) x = ZMod.castHom (lvl_dvd l n k) (ZMod (l ^ n)) y := by
  have hau := (Nat.ordProj_mul_ordCompl_eq_self a l).symm
  have hcop : Nat.Coprime (a / l ^ a.factorization l) (l ^ (n + k)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_ordCompl hl ha).symm
  have hu : IsUnit ((a / l ^ a.factorization l : ℕ) : ZMod (l ^ (n + k))) := by
    rw [← ZMod.coe_unitOfCoprime _ hcop]
    exact Units.isUnit _
  apply cast_eq_of_mul_eq hl.pos n k (l ^ a.factorization l) (pow_dvd_pow l hv) x y
  apply hu.mul_left_cancel
  have e : (a : ZMod (l ^ (n + k))) =
      ((a / l ^ a.factorization l : ℕ) : ZMod (l ^ (n + k))) * ((l ^ a.factorization l : ℕ) : ZMod _) := by
    conv_lhs => rw [hau]
    rw [Nat.cast_mul, mul_comm]
  rw [← mul_assoc, ← mul_assoc, ← e, h]

section Red

end Red

section Count

end Count

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_IC =====
section

/-!
# S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map

Generic algebra for the prime matching at `∞`. Let `f : C →+* B` be injective, `S ≤ C` a submonoid missing the
prime `𝔭`, and assume every `b : B` has a denominator `s ∈ S` with `f s * b ∈ f(C)` (`hloc`). Then
`locIdeal = {b | ∃ s ∈ S, ∃ x ∈ 𝔭, f s * b = f x}` is a prime of `B` with `locIdeal.comap f = 𝔭`, and for a
compatible group map `r` fixing `f(S)`, `r σ` lies in the inertia of `locIdeal` iff `σ` lies in the inertia of
`𝔭` (**`mem_inertia_locIdeal_iff`**).
-/

set_option autoImplicit false

namespace RamanujanPetersson.EtPi1Geo

section LocIdeal

variable {C B : Type} [CommRing C] [CommRing B] (f : C →+* B) (Sm : Submonoid C) (𝔭 : Ideal C)
  (hloc : ∀ b : B, ∃ s ∈ Sm, ∃ y : C, f s * b = f y)

variable {f Sm 𝔭} (hf : Function.Injective f) [h𝔭 : 𝔭.IsPrime] (hS : ∀ s ∈ Sm, s ∉ 𝔭)

include hf hS in
theorem locIdeal_isPrime : (locIdeal f Sm 𝔭 hloc).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    rintro ⟨s, hs, x, hx, h⟩
    rw [mul_one] at h
    exact hS s hs ((hf h) ▸ hx)
  · rintro a b ⟨s, hs, x, hx, h⟩
    obtain ⟨t, ht, y, hy⟩ := hloc a
    obtain ⟨u, hu, z, hz⟩ := hloc b
    have e : s * (y * z) = t * u * x := hf (by
      rw [map_mul, map_mul, map_mul, map_mul, ← hy, ← hz, ← h]
      ring)
    have hm : s * (y * z) ∈ 𝔭 := e ▸ 𝔭.mul_mem_left _ hx
    rcases h𝔭.mem_or_mem hm with h1 | h1
    · exact absurd h1 (hS s hs)
    rcases h𝔭.mem_or_mem h1 with h2 | h2
    · exact Or.inl ⟨t, ht, y, h2, hy⟩
    · exact Or.inr ⟨u, hu, z, h2, hz⟩

variable {G G' : Type} [Group G] [Group G'] [MulSemiringAction G B] [MulSemiringAction G' C]
  {r : G' → G} (hr : ∀ (σ : G') (x : C), f (σ • x) = r σ • f x) (hfix : ∀ (σ : G'), ∀ s ∈ Sm, r σ • f s = f s)

include hf hS hr hfix in
/-- **Inertia comparison**: `r σ ∈ I(locIdeal)` iff `σ ∈ I(𝔭)`. -/
theorem mem_inertia_locIdeal_iff (σ : G') :
    r σ ∈ (locIdeal f Sm 𝔭 hloc).inertia G ↔ σ ∈ 𝔭.inertia G' := by
  constructor
  · intro h x
    have h2 : f (σ • x - x) ∈ locIdeal f Sm 𝔭 hloc := by
      rw [map_sub, hr]
      exact h (f x)
    rw [← comap_locIdeal hloc hf hS]
    exact h2
  · intro h b
    obtain ⟨s, hs, y, hy⟩ := hloc b
    refine ⟨s, hs, σ • y - y, h y, ?_⟩
    rw [map_sub, hr, ← hy, smul_mul', hfix σ s hs, mul_sub]

end LocIdeal

end RamanujanPetersson.EtPi1Geo


end

-- ===== S4.Def_RP_EtPi1Geo_Disc =====
section

/-!
# S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures

`ζ` with `ζ ^ p ^ n = ζ` (a "constant") over a field `L'` of characteristic `p`, `R ⊆ L'` integrally closed with
fraction field `L'`: every `x ∈ L'⟮ζ⟯` integral over `R` lies in `R[ζ]` (**`mem_adjoin_of_pow_eq_self`**).
The discriminant of the power basis of `ζ` is a nonzero constant (`discr_pow_eq_self`), hence a unit of `R`, and
`Algebra.discr_mul_isIntegral_mem_adjoin` applies.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField

noncomputable section

section Disc

variable {L' Ω : Type} [Field L'] [Field Ω] [Algebra L' Ω] (p : ℕ) [hp : Fact p.Prime] [CharP L' p]

variable {R : Type} [CommRing R] [Algebra R L'] [Algebra R Ω] [IsScalarTower R L' Ω]
  [IsIntegrallyClosed R] [IsFractionRing R L']

/-- **Adjoining a constant**: an element of `L'⟮ζ⟯` integral over `R` lies in `R[ζ]`. -/
theorem mem_adjoin_of_pow_eq_self {ζ : Ω} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ p ^ n = ζ) {x : Ω} (hx : x ∈ L'⟮ζ⟯)
    (hxi : IsIntegral R x) : x ∈ Algebra.adjoin R {ζ} := by
  have hi : IsIntegral L' ζ := isIntegral_of_pow_eq_self p hn hζ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap L' Ω).injective p
  have hsep : IsSeparable L' ζ := by
    have h1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
    refine Polynomial.Separable.of_dvd (galois_poly_separable p (p ^ n) (dvd_pow_self p hn.ne')) ?_
    exact minpoly.dvd L' ζ (by rw [map_sub, map_pow, aeval_X, hζ, sub_self])
  have : Algebra.IsSeparable L' L'⟮ζ⟯ := (isSeparable_adjoin_simple_iff_isSeparable L' Ω).2 hsep
  have : FiniteDimensional L' L'⟮ζ⟯ := adjoin.finiteDimensional hi
  set pb := adjoin.powerBasis hi with hpb
  set d := Algebra.discr L' pb.basis
  have hgen : pb.gen = AdjoinSimple.gen L' ζ := adjoin.powerBasis_gen hi
  let f : L'⟮ζ⟯ →ₐ[R] Ω := (L'⟮ζ⟯).val.restrictScalars R
  have hf : Function.Injective f := (L'⟮ζ⟯).val.toRingHom.injective
  have hgi : IsIntegral R pb.gen := by
    rw [← isIntegral_algHom_iff f hf, hgen]
    exact isIntegral_of_pow_eq_self p hn hζ
  have hzi : IsIntegral R (⟨x, hx⟩ : L'⟮ζ⟯) := by
    rw [← isIntegral_algHom_iff f hf]
    exact hxi
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin L' (B := pb) hgi hzi
  -- `d` is a unit of `R`
  have hd0 : d ≠ 0 := Algebra.discr_not_zero_of_basis L' pb.basis
  have hdi : IsIntegral R d := Algebra.discr_isIntegral L' fun i => by
    rw [PowerBasis.coe_basis]
    exact hgi.pow _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hdi
  have hdp : d ^ p ^ n = d := discr_pow_eq_self p hζ hi
  have h2 : 2 ≤ p ^ n := (Nat.one_lt_pow hn.ne' hp.out.one_lt)
  have hinv : algebraMap R L' (r ^ (p ^ n - 2)) * d = 1 := by
    rw [map_pow, hr, ← pow_succ]
    have : p ^ n - 2 + 1 = p ^ n - 1 := by omega
    rw [this]
    have h3 : d ^ (p ^ n - 1) * d = d * 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hdp, mul_one]
    exact mul_right_cancel₀ hd0 (by rw [h3, mul_comm, one_mul])
  have hx' : (⟨x, hx⟩ : L'⟮ζ⟯) ∈ Algebra.adjoin R {pb.gen} := by
    have := Subalgebra.smul_mem _ hmem (r ^ (p ^ n - 2))
    rwa [← algebraMap_smul L', smul_smul, hinv, one_smul] at this
  have hmap : x ∈ (Algebra.adjoin R {pb.gen}).map f := Subalgebra.mem_map.2 ⟨_, hx', rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, hgen] at hmap
  exact hmap

end Disc

end

end EtPi1Geo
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

omit [Fact p.Prime] in
theorem hgen_A1 [Algebra.IsAlgebraic Fq k] : letI := algRF Fq k FK
    ∀ c : FK, c ∈ adjoin (RatFunc Fq) {x : FK | IsConst p x} := by
  letI := algRF Fq k FK; letI := algKF k FK
  exact hgen_of p (RatFunc Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A1 Fq k FK)

include p in
theorem isAlgebraic_A1 [Algebra.IsAlgebraic Fq k] : letI := algRF Fq k FK
    Algebra.IsAlgebraic (RatFunc Fq) FK := by
  letI := algRF Fq k FK; letI := algKF k FK
  exact isAlgebraic_of p (RatFunc Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A1 Fq k FK)

end A1

section CmpA1

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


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

end Alg

section Res

variable {Λ : Type*} [CommRing Λ] {Y : Type*} [AddCommGroup Y] [Module Λ Y] [Module.Free Λ Y]
  [Module.Finite Λ Y] {G : Type*} [Group G] [Fintype G]

theorem isHigman_res {ρ : Representation Λ G Y} {E : Y →ₗ[Λ] Y} (hE : IsHigman ρ E) (C : Subgroup G)
    [Fintype C] [Fintype (G ⧸ C)] :
    IsHigman (ρ.comp C.subtype) (∑ q : G ⧸ C, ρ (q.out)⁻¹ * (E * ρ q.out)) := by
  show ∑ c : C, ρ c * ((∑ q : G ⧸ C, ρ (q.out)⁻¹ * (E * ρ q.out)) * ρ ((c⁻¹ : C) : G)) = 1
  calc _ = ∑ c : C, ∑ q : G ⧸ C, ρ (quotProdEquiv C (q, c⁻¹))⁻¹ * (E * ρ (quotProdEquiv C (q, c⁻¹))) := by
        refine Fintype.sum_congr _ _ (fun c => ?_)
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Fintype.sum_congr _ _ (fun q => ?_)
        simp only [quotProdEquiv, Equiv.coe_fn_mk, mul_inv_rev, map_mul, InvMemClass.coe_inv, inv_inv, mul_assoc]
    _ = ∑ c : C, ∑ q : G ⧸ C, ρ (quotProdEquiv C (q, c))⁻¹ * (E * ρ (quotProdEquiv C (q, c))) :=
        Fintype.sum_equiv (Equiv.inv C) _ _ (fun _ => rfl)
    _ = ∑ g : G, ρ g⁻¹ * (E * ρ g) := by
        rw [← Equiv.sum_comp (quotProdEquiv C), Fintype.sum_prod_type_right]
    _ = 1 := higman_inv hE

end Res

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
theorem ambConj_mem_Z1c (p : (Γ → M) × (S → M)) :
    ambConj ρ Γ γ p ∈ Z1c ρ Γ J ↔ p ∈ Z1c ρ Γ I := by
  rw [mem_Z1c, mem_Z1c, ambConj_fst]
  refine and_congr_right fun hc => ⟨fun h s g hg => ?_, fun h s g hg => ?_⟩
  · have e0 : (γ s)⁻¹ * (γ s * g * (γ s)⁻¹) * γ s = g := by group
    have hg' : ((γ s * g * (γ s)⁻¹ : Γ) : G) ∈ J s := by
      rw [hJ, e0]; exact hg
    have h1 := h s _ hg'
    rw [ambConj_snd] at h1
    have h2 := Z1_conj ρ Γ hc ((γ s)⁻¹) (γ s * g * (γ s)⁻¹) _ h1
    have e1 : (γ s)⁻¹ * (γ s * g * (γ s)⁻¹) * (γ s)⁻¹⁻¹ = g := by group
    have key : ρ ((γ s)⁻¹ : Γ) (ρ (γ s) (p.2 s) - p.1 (γ s)) - p.1 (γ s)⁻¹ = p.2 s := by
      rw [Z1_inv ρ Γ hc, map_sub, sub_neg_eq_add, sub_add_cancel]
      simp
    rwa [e1, key] at h2
  · have h1 := h s _ ((hJ s g).1 hg)
    have h2 := Z1_conj ρ Γ hc (γ s) ((γ s)⁻¹ * g * γ s) (p.2 s) h1
    have e1 : γ s * ((γ s)⁻¹ * g * γ s) * (γ s)⁻¹ = g := by group
    rw [e1] at h2
    rw [ambConj_snd]
    exact h2

include hJ in
/-- Relative cocycles under conjugation of the inertia family. -/
def z1cConj : Z1c ρ Γ I ≃ₗ[k] Z1c ρ Γ J :=
  (ambConj ρ Γ γ).ofSubmodules _ _ (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext q
    rw [Submodule.mem_comap, ← ambConj_mem_Z1c ρ Γ γ I J hJ]
    simp)

theorem coe_z1cConj (p : Z1c ρ Γ I) :
    (z1cConj ρ Γ γ I J hJ p : (Γ → M) × (S → M)) = ambConj ρ Γ γ p := rfl

end Conj

end RamanujanPetersson.EtPi1Geo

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

omit [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
theorem isLisse_famSh (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : EtSh Λ (A1 K)) (hMl : IsLisse Λ M) :
    IsLisse Λ (famSh Fq K Λ ψ gS Fn M) :=
  IsLisse.tens (isLisse_Lpsi Fq Λ ψ _ _ _) (IsLisse.pull _ hMl)

section Fib

end Fib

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

end Coord

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]

/-- The G2 family function `T^N + z₀·T + z₁·T^e` on `A^1_T × A^2`. -/
abbrev g2Fn (N e : ℕ) : Γ(pullback (A1.toSpecK K) (AnP.toSpecK K 2), ⊤) :=
  famFn K (AnP.toSpecK K 2) (X ^ N) X (X ^ e) (zc K 0) (zc K 1)

/-- **`G_q = R^q pr_! L_ψ(T^N + z₀·T + z₁·T^e)` on `A^2`** (as `L_ψ(...) ⊗ pr_T^* Λ`, S4-EtOrth `famSh`). -/
abbrev g2R (N e q : ℕ) : EtSh Λ (AnP K 2) :=
  (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj
    (famSh Fq K Λ ψ (AnP.toSpecK K 2) (g2Fn K N e) (unitSh Λ (A1 K)))

end RamanujanPetersson.Lisse2D

end

end


