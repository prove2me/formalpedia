-- Prove2me | Definitions.hex_4a.hex_22.Def_RPLib_FX_Lisse2D_007
-- name    : RPLib_FX_Lisse2D_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:38:16.900067+00:00
-- url     : https://prove2.me/theorems/4a22d80f-5ece-5a2b-bcda-460f64abb79d
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 007
-- statement:
--   File 007 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
--   * `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
--   * `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
--   * `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
--   * `S4.Def_RP_Lefschetz_Cancel`: S4-Lefschetz (L2): cancelling a non-unit factor by lifting the coefficient level
--   * `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
--   * `S4.Def_RP_Lefschetz_PtData`: S4-Lefschetz, L6b: the point data of the trace formula
--   * `S4.Def_RP_Lefschetz_Pkg`: S4-Lefschetz, L6c: the perfect-complex package of `lefschetz_twist`, discharged
--   * `S4.Def_RP_Lefschetz_ZFin1`: S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part
--   * `S4.Def_RP_Lefschetz_PDiv2`: S4-Lefschetz, L6e (2): transport of Dedekind models and valuations along field isomorphisms
--   * `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
--   * `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
--   * `S4.Def_RP_GOS_B_Per`: S4-GOS-B, part Per: periodicity of Frobenius traces on finite modules, the shifted recurrence at position `0`,
--   * `S4.Def_RP_GOS_B_Seq`: S4-GOS-B, part Seq: the twisted Frobenius trace sequence of the perfect complex
--   * `S4.Def_RP_GOS_B_Cnt`: S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts
--   * `S4.Def_RP_GOS_B_Sub`: S4-GOS-B, part Sub: subgroup sums of the point counts (O6b, group theory)
--   * `S4.Def_RP_EtOrth_AsGeo`: S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`
--   * `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
--   * `S4.Def_RP_EtPi1Geo_IC`: S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map
--   * `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
--   * `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
--   * `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
--   * `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
--   * `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
--   * `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
--   * `S4.Def_RP_EtPi1Geo_DescH`: S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions
--   * `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
--   * `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_GOS_B_Shf`: S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)
--   * `S4.Def_RP_GOS_B_Lvl`: S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)
--   * `S4.Def_RP_GOS_B_Hank`: S4-GOS-B, part Hank: an integer sequence with monic recurrences of bounded order modulo every `l ^ n`
--   * `S4.Def_RP_GOS_B_Inv`: S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order
--   * `S4.Def_RP_GOS_B_Mob`: S4-GOS-B, part Mob: a class function on cyclic subgroups is determined by its subgroup sums
--   * `S4.Def_RP_GOS_B_Rat`: S4-GOS-B, part Rat: an integral class function with the subgroup sums of `Φ` and Fermat congruences is `Φ`
--   * `S4.Def_RP_GOS_B_Fer`: S4-GOS-B, part Fer: Fermat congruence for characters over `𝔽_l`
--   * `S4.Def_RP_GOS_B_Pos`: S4-GOS-B, part Pos: subgroup sums of the character from an integer recurrence of the counts (O6a)
--   * `S4.Def_RP_GOS_C_C0`: S4-GOS-C, part C0: traces agree on two lifts of the same module
--   * `S4.Def_RP_GOS_C_LIFTa`: S4-GOS-C, part LIFTa: permutation modules and reduction maps for lifting projective modules
--   * `S4.Def_RP_GOS_C_LIFTb`: S4-GOS-C, part LIFTb: lifting the idempotent of a projective module
--   * `S4.Def_RP_GOS_C_LIFTc`: S4-GOS-C, part LIFTc: projective modules lift
--   * `S4.Def_RP_GOS_C_BETA`: S4-GOS-C, part BETA: the Brauer trace function `β`
--   * `S4.Def_RP_GOS_C_HSR`: S4-GOS-C, part HSR: the sum of the character of a projective module
--   * `S4.Def_RP_GOS_C_HSR2`: S4-GOS-C, part HSR2: coinvariants of a lift
--   * `S4.Def_RP_GOS_C_TLIFT`: S4-GOS-C, part TLIFT: reductions, `1 ⊗ q = 0`, and tensor products of lifts
--   * `S4.Def_RP_GOS_C_B1a`: S4-GOS-C, part B1a: idempotents of `End(Y)[C]` and traces on projective modules (abelian `C`)
--   * `S4.Def_RP_GOS_C_B1b`: S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements
--   * `S4.Def_RP_GOS_C_B1c`: S4-GOS-C, part B1c: characters of projective modules vanish on `l`-singular elements
--   * `S4.Def_RP_GOS_C_GOSF`: S4-GOS-C, part GOSF: the abstract GOS combination and integrality
--   * `S4.Def_RP_GOS_C_GOSI`: S4-GOS-C, part GOSI: the integer Grothendieck-Ogg-Shafarevich identity on the concrete cover
--   * `S4.Def_RP_GOS_C_EUL`: S4-GOS-C, part EUL: the Euler characteristic of the perfect complex is `h²_c - h¹_c`
--   * `S4.Def_RP_GOS_C_GOSF2`: S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`
--   * `S4.Def_RP_EtOrth_GosAvg`: S4-EtOrth, part 13a (COUNT, generic): invariants versus coinvariants, `dim H²_c`
--   * `S4.Def_RP_EtOrth_Dev`: S4-EtOrth, part 15 (COUNT, C7): dévissage of `H¹_c = 0` along `l`-power torsion
--   * `S4.Def_RP_EtOrth_Surj`: S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula
--   * `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_Swap`: S4-EtOrth, part 9: the swap of a product of compactifications
--   * `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_FovRel`: S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`
--   * `S4.Def_RP_EtOrth_FreeA`: S4-EtOrth, part 23 (COUNT, freeness): a counting criterion for freeness over a finite local ring
--   * `S4.Def_RP_EtPi1Geo_HConj`: S4-EtPi1Geo, part (2): reindexing `H¹_c` by conjugating the inertia family
--   * `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_3e.hex_a5.Def_RPLib_FX_EtArithA_001
import Definitions.hex_43.hex_c8.Def_RPLib_FX_EtPBCC4_001

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 007

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
* `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
* `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
* `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
* `S4.Def_RP_Lefschetz_Cancel`: S4-Lefschetz (L2): cancelling a non-unit factor by lifting the coefficient level
* `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
* `S4.Def_RP_Lefschetz_PtData`: S4-Lefschetz, L6b: the point data of the trace formula
* `S4.Def_RP_Lefschetz_Pkg`: S4-Lefschetz, L6c: the perfect-complex package of `lefschetz_twist`, discharged
* `S4.Def_RP_Lefschetz_ZFin1`: S4-Lefschetz, L6z (1): finiteness of cocycle modules, the group-theoretic part
* `S4.Def_RP_Lefschetz_PDiv2`: S4-Lefschetz, L6e (2): transport of Dedekind models and valuations along field isomorphisms
* `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
* `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
* `S4.Def_RP_GOS_B_Per`: S4-GOS-B, part Per: periodicity of Frobenius traces on finite modules, the shifted recurrence at position `0`,
* `S4.Def_RP_GOS_B_Seq`: S4-GOS-B, part Seq: the twisted Frobenius trace sequence of the perfect complex
* `S4.Def_RP_GOS_B_Cnt`: S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts
* `S4.Def_RP_GOS_B_Sub`: S4-GOS-B, part Sub: subgroup sums of the point counts (O6b, group theory)
* `S4.Def_RP_EtOrth_AsGeo`: S4-EtOrth, part 12 (COUNT, C5 core): `L_ψ(f)` is geometrically full over `k[X]`
* `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
* `S4.Def_RP_EtPi1Geo_IC`: S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map
* `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
* `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
* `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
* `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
* `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
* `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
* `S4.Def_RP_EtPi1Geo_DescH`: S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions
* `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
* `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_GOS_B_Shf`: S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)
* `S4.Def_RP_GOS_B_Lvl`: S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)
* `S4.Def_RP_GOS_B_Hank`: S4-GOS-B, part Hank: an integer sequence with monic recurrences of bounded order modulo every `l ^ n`
* `S4.Def_RP_GOS_B_Inv`: S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order
* `S4.Def_RP_GOS_B_Mob`: S4-GOS-B, part Mob: a class function on cyclic subgroups is determined by its subgroup sums
* `S4.Def_RP_GOS_B_Rat`: S4-GOS-B, part Rat: an integral class function with the subgroup sums of `Φ` and Fermat congruences is `Φ`
* `S4.Def_RP_GOS_B_Fer`: S4-GOS-B, part Fer: Fermat congruence for characters over `𝔽_l`
* `S4.Def_RP_GOS_B_Pos`: S4-GOS-B, part Pos: subgroup sums of the character from an integer recurrence of the counts (O6a)
* `S4.Def_RP_GOS_C_C0`: S4-GOS-C, part C0: traces agree on two lifts of the same module
* `S4.Def_RP_GOS_C_LIFTa`: S4-GOS-C, part LIFTa: permutation modules and reduction maps for lifting projective modules
* `S4.Def_RP_GOS_C_LIFTb`: S4-GOS-C, part LIFTb: lifting the idempotent of a projective module
* `S4.Def_RP_GOS_C_LIFTc`: S4-GOS-C, part LIFTc: projective modules lift
* `S4.Def_RP_GOS_C_BETA`: S4-GOS-C, part BETA: the Brauer trace function `β`
* `S4.Def_RP_GOS_C_HSR`: S4-GOS-C, part HSR: the sum of the character of a projective module
* `S4.Def_RP_GOS_C_HSR2`: S4-GOS-C, part HSR2: coinvariants of a lift
* `S4.Def_RP_GOS_C_TLIFT`: S4-GOS-C, part TLIFT: reductions, `1 ⊗ q = 0`, and tensor products of lifts
* `S4.Def_RP_GOS_C_B1a`: S4-GOS-C, part B1a: idempotents of `End(Y)[C]` and traces on projective modules (abelian `C`)
* `S4.Def_RP_GOS_C_B1b`: S4-GOS-C, part B1b: the conjugation argument and restriction of Higman elements
* `S4.Def_RP_GOS_C_B1c`: S4-GOS-C, part B1c: characters of projective modules vanish on `l`-singular elements
* `S4.Def_RP_GOS_C_GOSF`: S4-GOS-C, part GOSF: the abstract GOS combination and integrality
* `S4.Def_RP_GOS_C_GOSI`: S4-GOS-C, part GOSI: the integer Grothendieck-Ogg-Shafarevich identity on the concrete cover
* `S4.Def_RP_GOS_C_EUL`: S4-GOS-C, part EUL: the Euler characteristic of the perfect complex is `h²_c - h¹_c`
* `S4.Def_RP_GOS_C_GOSF2`: S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`
* `S4.Def_RP_EtOrth_GosAvg`: S4-EtOrth, part 13a (COUNT, generic): invariants versus coinvariants, `dim H²_c`
* `S4.Def_RP_EtOrth_Dev`: S4-EtOrth, part 15 (COUNT, C7): dévissage of `H¹_c = 0` along `l`-power torsion
* `S4.Def_RP_EtOrth_Surj`: S4-EtOrth, part 20 (COUNT, freeness): right exactness of `H¹_c` and the order formula
* `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_Swap`: S4-EtOrth, part 9: the swap of a product of compactifications
* `S4.Def_RP_EtOrth_LFib`: S4-EtOrth, part 6: `L_psi(g + t·h)` on the fibres of `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_FovRel`: S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`
* `S4.Def_RP_EtOrth_FreeA`: S4-EtOrth, part 23 (COUNT, freeness): a counting criterion for freeness over a finite local ring
* `S4.Def_RP_EtPi1Geo_HConj`: S4-EtPi1Geo, part (2): reindexing `H¹_c` by conjugating the inertia family
* `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_B_TensAdd =====
section

/-!
# S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct

* `stalk_whiskerLeft` / `stalk_whiskerRight`: stalks of whiskerings (the stalk functor is monoidal);
* **instance `MonoidalPreadditive (EtSh Λ X)`** (checked on stalks, `hom_ext_stalk`);
* `tensBiprodIso G A B : G ⊗ (A ⊞ B) ≅ (G ⊗ A) ⊞ (G ⊗ B)`;
* `Hmap_Hmap`, `Hmap_id'`, `Hmap_add'`, `Hmap_zero'`, **`Hbiprod A B n : H^n(A ⊞ B) ≃+ H^n(A) × H^n(B)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Tens

end Tens

section Gen

end Gen

section Tens2

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- `G ⊗ (A ⊞ B) ≅ (G ⊗ A) ⊞ (G ⊗ B)`. -/
def tensBiprodIso (G A B : EtSh Λ X) : G ⊗ (A ⊞ B) ≅ (G ⊗ A) ⊞ (G ⊗ B) where
  hom := biprod.lift (G ◁ biprod.fst) (G ◁ biprod.snd)
  inv := biprod.desc (G ◁ biprod.inl) (G ◁ biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalPreadditive.whiskerLeft_add, biprod.total, MonoidalCategory.whiskerLeft_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_desc_assoc,
        biprod.inr_desc_assoc, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp, biprod.inl_fst,
        biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, MonoidalCategory.whiskerLeft_id,
        MonoidalPreadditive.whiskerLeft_zero]

end Tens2

section HAdd

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

theorem Hmap_id' {A : EtSh Λ X} (n : ℕ) (x : H Λ A n) : Hmap Λ (𝟙 A) n x = x := by
  rw [Hmap_apply, Abelian.Ext.comp_mk₀_id]

end HAdd

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_B_ProjB =====
section

/-!
# S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`

* `addBiprodIso F A B : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B` for an additive functor `F`;
* `hcBiprod`: `H^q_c(G ⊞ G') ≃+ H^q_c(G) × H^q_c(G')`;
* `unitPow Λ Y r = Λ ⊞ (Λ ⊞ ... )` (`r + 1` copies), `hcTensUnitPow`: `H^q_c(G ⊗ f'^* Λ^{r+1}) ≃+ H^q_c(G)^{r+1}`;
* `fibTensIsoGen`: `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* K'` for `s^* K ≅ K'`;
* **`proj_stalk`**: for `s^* K ≅ Λ^{r+1}`: `(R^q f_!(F ⊗ f^* K))_s ≃+ ((R^q f_! F)_s)^{r+1}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

section Gen

variable {C D : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] [Category D] [Preadditive D]
  [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]

/-- `M × M^{r+1} ≃+ M^{r+2}` (`Fin.cons`). -/
def finConsAddEquiv (M : Type*) [AddCommGroup M] (r : ℕ) :
    M × (Fin (r + 1) → M) ≃+ (Fin (r + 1 + 1) → M) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by simp
  right_inv v := by simp
  map_add' p p' := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

end Gen

section HcAdd

end HcAdd

section Proj

end Proj

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_Lefschetz_PtAsm =====
section

/-!
# S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`

* `pow_pow_fix`, `coe_algebraMap_kc`, `toStar_algebraMap_ptA`, `algebraMap_rfixE_fq`: compatibilities;
* `rfixHomEquiv`, `card_fixed_rfin_eq`: `k_E`-points of `R_E` = normalized `Fr`-fixed points of `rfixE`;
* `card_rfin_eq_sum`: `#R_E(k_E) = Σ_{u ∈ S} #{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}` for the `F_{q^m}`-points `S` of `U`
  (normalized by `ιS` on `𝔽_q`) and normalized Frobenius elements `F_u`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

theorem pow_pow_fix {M : Type} [Monoid M] {x : M} {Q : ℕ} (h : x ^ Q = x) (t : ℕ) : x ^ (Q ^ t) = x := by
  induction t with
  | zero => rw [pow_zero, pow_one]
  | succ t ih => rw [pow_succ, pow_mul, ih, h]

section PtAsm

end PtAsm

section Main

end Main

end

end Lefschetz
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

open GalCover CurveCoh Representation

/-- The number of `u ∈ S` with `f u` conjugate to `γ`. -/
def ptCount {X G : Type} [Group G] (S : Finset X) (f : X → G) (γ : G) : ℕ := by
  classical
  exact (S.filter fun u => IsConj (f u) γ).card

section Count

variable {G : Type} [Group G]

theorem card_conj_fiber (X γ : G) (h : IsConj X γ) :
    Nat.card {b : G // b⁻¹ * X * b = γ} = Nat.card {z : G // z⁻¹ * γ * z = γ} := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have hX : X = c⁻¹ * γ * c := by
    rw [← hc]
    group
  subst hX
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft c) fun b => ?_)
  show b⁻¹ * (c⁻¹ * γ * c) * b = γ ↔ (c * b)⁻¹ * γ * (c * b) = γ
  rw [show (c * b)⁻¹ * γ * (c * b) = b⁻¹ * (c⁻¹ * γ * c) * b by group]

theorem card_conj_fiber_zero (X γ : G) (h : ¬ IsConj X γ) : Nat.card {b : G // b⁻¹ * X * b = γ} = 0 := by
  haveI : IsEmpty {b : G // b⁻¹ * X * b = γ} := ⟨fun b => h (isConj_iff.2 ⟨b.1⁻¹, by rw [inv_inv]; exact b.2⟩)⟩
  exact Nat.card_of_isEmpty

end Count

section Main

end Main

end

end Lefschetz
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

/-- The level divisibility `l ^ n ∣ l ^ (n + k)`. -/
theorem lvl_dvd (l n k : ℕ) : l ^ n ∣ l ^ (n + k) := pow_dvd_pow l (Nat.le_add_right n k)

end RamanujanPetersson.Lefschetz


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

open CurveCoh MonoidAlgebra TensorProduct

noncomputable section

/-- Iterated intertwining across two rings. -/
theorem intertwine_pow' {R R' : Type*} [CommRing R] [CommRing R'] {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R' W] (e : V → W) {f : V →ₗ[R] V} {g : W →ₗ[R'] W} (hfg : ∀ v, e (f v) = g (e v)) :
    ∀ (m : ℕ) (v : V), e ((f ^ m) v) = (g ^ m) (e v)
  | 0, v => by simp only [pow_zero, Module.End.one_apply]
  | m + 1, v => by
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, intertwine_pow' e hfg m, hfg]

/-- `|Z_G(γ)|` divides `|G|`. -/
theorem card_centralizer_dvd {Gf : Type*} [Group Gf] [Fintype Gf] (γ : Gf) :
    Nat.card {z : Gf // z⁻¹ * γ * z = γ} ∣ Fintype.card Gf := by
  have e : {z : Gf // z⁻¹ * γ * z = γ} ≃ Subgroup.centralizer ({γ} : Set Gf) :=
    Equiv.subtypeEquivRight fun z => by
      rw [Subgroup.mem_centralizer_singleton_iff]
      constructor
      · intro hz
        calc z * γ = z * (z⁻¹ * γ * z) := by rw [hz]
          _ = γ * z := by group
      · intro hz
        calc z⁻¹ * γ * z = z⁻¹ * (γ * z) := by group
          _ = z⁻¹ * (z * γ) := by rw [hz]
          _ = γ := by group
  rw [Nat.card_congr e, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card _

section Red

end Red

section Count

end Count

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtData =====
section

/-!
# S4-Lefschetz, L6b: the point data of the trace formula

* `finite_homs_of_adjoin`: ring maps `R → Ω` out of a finitely generated `k`-algebra, with fixed restriction to `k`
  and values in a finite set, form a finite set.
* `finite_ptSet`: the `F_{q^m}`-points of `U` (ring maps `u : R → Ω` with prescribed restriction to `F_q` and
  `Fr ∘ u = u`, `Fr = (·)^(q^m)`) form a finite set.
* **`exists_ptData`**: a finite set `S` of these points together with normalized Frobenius elements `F_u`: exactly the
  hypotheses `hS`, `hFu` of `lefschetz_twist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtDataGen

/-- Ring maps out of `R = k[s]` with fixed restriction to `k` and values in a finite set form a finite set. -/
theorem finite_homs_of_adjoin {k R Ω : Type} [CommRing k] [CommRing R] [Algebra k R] [Field Ω]
    (s : Finset R) (hs : Algebra.adjoin k (s : Set R) = ⊤) (c : k →+* Ω) (Z : Set Ω) (hZ : Z.Finite) :
    {u : R →+* Ω | u.comp (algebraMap k R) = c ∧ ∀ a, u a ∈ Z}.Finite := by
  classical
  let f : (R →+* Ω) → (s → Ω) := fun u x => u x
  have hinj : Set.InjOn f {u : R →+* Ω | u.comp (algebraMap k R) = c ∧ ∀ a, u a ∈ Z} := by
    intro u1 h1 u2 h2 h12
    obtain ⟨h1c, -⟩ := h1
    obtain ⟨h2c, -⟩ := h2
    refine RingHom.ext fun a => ?_
    have ha : a ∈ Algebra.adjoin k (s : Set R) := by rw [hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact congrFun h12 ⟨x, hx⟩
    | algebraMap r => exact (RingHom.congr_fun h1c r).trans (RingHom.congr_fun h2c r).symm
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine Set.Finite.of_finite_image ?_ hinj
  have hpi : (Set.univ.pi fun _ : s => Z).Finite := Set.Finite.pi fun _ => hZ
  refine hpi.subset ?_
  rintro _ ⟨u, hu, rfl⟩ x _
  exact hu.2 x

end PtDataGen

section PtData

end PtData

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pkg =====
section

/-!
# S4-Lefschetz, L6c: the perfect-complex package of `lefschetz_twist`, discharged

* `zmod_maximalIdeal_eq`, `zmod_l_pow_eq_zero`, `zmod_l_pow_ne_zero`, `charP_residue_zmod`: `ℤ/l^N` is a local ring
  with maximal ideal `(l)`, `l` of nilpotency index exactly `N`, residue characteristic `l`.
* **`lefschetz_pkg`**: `lefschetz_twist` with the residue hypothesis and its Frobenius twist (`exists_resHyp_tw`),
  `H²`-vanishing (`h2All_geo`, `cone_h3_eq_zero`), projectivity (a Sylow subgroup) and freeness/finiteness of the
  complex (`pc_free_finite`) all discharged. Remaining hypotheses: `PicDivU` (level `l`), `PicDivX` (level
  `l^(n+k)`), `π` cut out by a finite unramified `M`, and finiteness of `Z¹(Γ, Λ[Gf])` (`Γ = π₁^geo`, `π₁^geo ⊓ I_s`)
  at the two levels (L6z).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh Representation

section ZModPow

variable (l N : ℕ) [Fact l.Prime]

/-- The maximal ideal of `ℤ/l^N` is `(l)`. -/
theorem zmod_maximalIdeal_eq (hN : 0 < N) [IsLocalRing (ZMod (l ^ N))] :
    IsLocalRing.maximalIdeal (ZMod (l ^ N)) = Ideal.span {(l : ZMod (l ^ N))} := by
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ N) := ⟨pow_ne_zero _ hl.ne_zero⟩
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_))
  · have hx' : ¬ IsUnit ((x.val : ℕ) : ZMod (l ^ N)) := by
      rw [ZMod.natCast_zmod_val]
      exact (IsLocalRing.mem_maximalIdeal x).1 hx
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hl hN, not_not] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact Ideal.mem_span_singleton.2 ⟨(c : ZMod (l ^ N)), by rw [← ZMod.natCast_zmod_val x, hc, Nat.cast_mul]⟩
  · exact (IsLocalRing.mem_maximalIdeal _).2 (ZMod.prime_natCast_not_isUnit_pow hl hN)

theorem zmod_l_pow_eq_zero : (l : ZMod (l ^ N)) ^ N = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem zmod_l_pow_ne_zero {m : ℕ} (hm : m < N) : (l : ZMod (l ^ N)) ^ m ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : l.Prime).one_lt]
  omega

/-- The residue field of `ℤ/l^N` has characteristic `l`. -/
theorem charP_residue_zmod (hN : 0 < N) [IsLocalRing (ZMod (l ^ N))] :
    CharP (IsLocalRing.ResidueField (ZMod (l ^ N))) l := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime), ← map_natCast (IsLocalRing.residue (ZMod (l ^ N))) l,
    IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalRing.mem_maximalIdeal _).2 (ZMod.prime_natCast_not_isUnit_pow (Fact.out : l.Prime) hN)

end ZModPow

section Main

end Main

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

open CurveCoh

/-- Locally constant homomorphisms `D → A`. -/
abbrev HomLC (D A : Type) [Mul D] [TopologicalSpace D] [Add A] : Type :=
  {f : D → A // IsLocallyConstant f ∧ ∀ a b, f (a * b) = f a + f b}

section Gen

theorem finite_of_ker_range {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) [Finite Y]
    (hk : Finite f.ker) : Finite X := by
  have : Finite (X ⧸ f.ker) := Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange f).symm.toEquiv
  exact Finite.of_addSubgroup_quotient f.ker

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] [TopologicalSpace G] {A : Type} [AddCommGroup A] [Module Λ A]

/-- Representatives of `π(Δ)` in `Δ`. -/
theorem exists_reps {Gf : Type} [Group Gf] (π : G →* Gf) (Δ : Subgroup G) :
    ∃ R : Gf → Δ, ∀ g : Δ, π (R (π g) : G) = π g := by
  classical
  refine ⟨fun y => if h : ∃ g : Δ, π g = y then h.choose else 1, fun g => ?_⟩
  have h : ∃ g' : Δ, π g' = π g := ⟨g, rfl⟩
  show π ((if h : ∃ g' : Δ, π g' = π g then h.choose else 1 : Δ) : G) = π g
  rw [dif_pos h]
  exact h.choose_spec

end Gen

section Triv

end Triv

end

end Lefschetz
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

/-- A field isomorphism restricted to subalgebras with corresponding members. -/
def subalgEquiv (S1 : Subalgebra R1 L1) (S2 : Subalgebra R2 L2) (φ : L1 ≃+* L2) (h : ∀ x, x ∈ S1 ↔ φ x ∈ S2) :
    S1 ≃+* S2 where
  toFun x := ⟨φ x.1, (h x.1).1 x.2⟩
  invFun y := ⟨φ.symm y.1, (h _).2 (by rw [RingEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_mul' a b := Subtype.ext (map_mul φ a.1 b.1)
  map_add' a b := Subtype.ext (map_add φ a.1 b.1)

end SubalgEquiv

section ValTransport

variable {B1 B2 L1 L2 : Type*} [CommRing B1] [IsDedekindDomain B1] [CommRing B2] [IsDedekindDomain B2]
  [Field L1] [Field L2] [Algebra B1 L1] [Algebra B2 L2] [IsFractionRing B1 L1] [IsFractionRing B2 L2]

/-- **Transport of valuations** along `e : B1 ≃+* B2` compatible with `φ : L1 ≃+* L2`. -/
theorem valuation_comap_equiv (e : B1 ≃+* B2) (φ : L1 ≃+* L2)
    (he : ∀ b, algebraMap B2 L2 (e b) = φ (algebraMap B1 L1 b)) (w : HeightOneSpectrum B2) (x : L1) :
    (HeightOneSpectrum.comap (e : B1 →+* B2) e.surjective w).valuation L1 x = w.valuation L2 (φ x) := by
  obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := B1) x
  simp only [map_div₀]
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    Kummer.intValuation_comap, Kummer.intValuation_comap, ← he a, ← he s,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]

end ValTransport

section RinfConst

open PicDescent

end RinfConst

end

end Lefschetz
end RamanujanPetersson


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

open PicDescent Kummer

section Gen

/-- Intermediate fields over different bases with the same members. -/
def ifEquiv {k1 k2 Ω : Type*} [Field k1] [Field k2] [Field Ω] [Algebra k1 Ω] [Algebra k2 Ω]
    (E1 : IntermediateField k1 Ω) (E2 : IntermediateField k2 Ω) (h : ∀ x, x ∈ E1 ↔ x ∈ E2) : E1 ≃+* E2 where
  toFun x := ⟨x.1, (h x.1).1 x.2⟩
  invFun y := ⟨y.1, (h y.1).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Integrality over isomorphic rings with the same structure maps. -/
theorem isIntegral_iff_of_equiv {R R' T : Type*} [CommRing R] [CommRing R'] [CommRing T] [Algebra R T]
    [Algebra R' T] (e : R ≃+* R') (he : ∀ r, algebraMap R' T (e r) = algebraMap R T r) (x : T) :
    IsIntegral R x ↔ IsIntegral R' x := by
  have h1 : (algebraMap R' T).comp (e : R →+* R') = algebraMap R T := RingHom.ext he
  have h2 : (algebraMap R T).comp (e.symm : R' →+* R) = algebraMap R' T := RingHom.ext fun r => by
    show algebraMap R T (e.symm r) = _
    rw [← he, RingEquiv.apply_symm_apply]
  constructor
  · rintro ⟨q, hq, hqx⟩
    exact ⟨q.map (e : R →+* R'), hq.map _, by rw [Polynomial.eval₂_map, h1]; exact hqx⟩
  · rintro ⟨q, hq, hqx⟩
    exact ⟨q.map (e.symm : R' →+* R), hq.map _, by rw [Polynomial.eval₂_map, h2]; exact hqx⟩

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

open PicDescent Kummer CdOne

section GenA

variable {K : Type} [Field K] (A : Type) [CommRing A] [Algebra A K]

/-- `integralClosure A L` with the generic instance `Algebra A L` (as in `CdOne.PicDivU`). -/
abbrev IC (L : IntermediateField K (AlgebraicClosure K)) : Type := integralClosure A L

theorem isIntegral_IC_iff (L : IntermediateField K (AlgebraicClosure K)) (x : L) :
    IsIntegral A x ↔ IsIntegral A (x : AlgebraicClosure K) := by
  haveI : IsScalarTower A L (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (isIntegral_algebraMap_iff (R := A) (B := AlgebraicClosure K) Subtype.val_injective).symm

theorem isIntegral_tower_Ω (R : Type) [CommRing R] [Algebra R A] [Algebra R K] [IsScalarTower R A K]
    [Algebra.IsIntegral R A] (ω : AlgebraicClosure K) : IsIntegral A ω ↔ IsIntegral R ω :=
  ⟨fun h => isIntegral_trans ω h, fun h => h.tower_top⟩

end GenA

section PicU

end PicU

section PicU2

end PicU2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Per =====
section

/-!
# S4-GOS-B, part Per: periodicity of Frobenius traces on finite modules, the shifted recurrence at position `0`,
and Cayley–Hamilton for twisted traces

* `exists_pow_eq_one`: an injective endomorphism of a finite module has a power equal to `1`;
* `periodic_mul`: `x (m + c T) = x m` for a `T`-periodic sequence;
* **`mul_zero_eq_of_periodic`**: if `μ` (first nonzero coefficient `μ e`) annihilates the integer sequence `s` at all
  positions `k ≥ 1` and `x` is periodic with `x m = s m` for `m ≥ 1`, then `μ e * x 0 = -Σ_{j > e} μ j s (j - e)`;
* **`trace_rec_of_charpoly`**: `Tr(A F^(k+D)) = Σ_{j<D} c_j Tr(A F^(k+j))` on a free module of rank `D`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace RamanujanPetersson.GOS

theorem exists_pow_eq_one {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [Finite V]
    (F : V →ₗ[R] V) (hF : Function.Injective F) : ∃ T, 0 < T ∧ F ^ T = 1 := by
  have : Finite (V →ₗ[R] V) := Finite.of_injective _ DFunLike.coe_injective
  have aux : ∀ a b : ℕ, a < b → F ^ a = F ^ b → ∃ T, 0 < T ∧ F ^ T = 1 := by
    intro a b hab he
    refine ⟨b - a, by omega, ?_⟩
    have hinj : Function.Injective (F ^ a) := by
      rw [Module.End.coe_pow]; exact hF.iterate a
    ext x
    apply hinj
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, ← he, Module.End.one_apply]
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => F ^ n)
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact aux a b h he
  · exact aux b a h he.symm

theorem periodic_mul {R : Type*} {x : ℕ → R} {T : ℕ} (hx : ∀ m, x (m + T) = x m) (m c : ℕ) :
    x (m + c * T) = x m := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.succ_mul, ← add_assoc, hx, ih]

theorem mul_zero_eq_of_periodic {R : Type*} [CommRing R] {D : ℕ} (μ : Fin (D + 1) → ℤ) (e : Fin (D + 1))
    (he : ∀ j : Fin (D + 1), j < e → μ j = 0) {s : ℕ → ℤ}
    (hμ : ∀ k, 1 ≤ k → ∑ j : Fin (D + 1), μ j * s (k + j) = 0) {x : ℕ → R} {T : ℕ} (hT : 0 < T)
    (hx : ∀ m, x (m + T) = x m) (hxs : ∀ m, 1 ≤ m → x m = s m) :
    (μ e : R) * x 0 = -∑ j : Fin (D + 1), if e < j then ((μ j * s (j - e) : ℤ) : R) else 0 := by
  set k := (e + 1) * T - e with hk
  have hk1 : 1 ≤ k := by
    have : (e : ℕ) + 1 ≤ (e + 1) * T := Nat.le_mul_of_pos_right _ hT
    omega
  have h1 := congrArg (fun z : ℤ => (z : R)) (hμ k hk1)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at h1
  have h2 : ∀ j : Fin (D + 1), (μ j : R) * (s (k + j) : R) =
      (if j = e then (μ e : R) * x 0 else 0) + if e < j then ((μ j * s (j - e) : ℤ) : R) else 0 := by
    intro j
    rcases lt_trichotomy j e with hj | hj | hj
    · rw [he j hj, if_neg hj.ne, if_neg (not_lt.2 hj.le)]; simp
    · rw [hj, if_pos rfl, if_neg (lt_irrefl _), add_zero]
      have : k + (e : ℕ) = 0 + (e + 1) * T := by omega
      rw [← hxs (k + e) (by omega), this, periodic_mul hx]
    · rw [if_neg hj.ne', if_pos hj, zero_add]
      have hje' : (e : ℕ) < j := hj
      have hje : 1 ≤ (j : ℕ) - e := by omega
      have : k + (j : ℕ) = ((j : ℕ) - e) + (e + 1) * T := by
        have : (e : ℕ) + 1 ≤ (e + 1) * T := Nat.le_mul_of_pos_right _ hT
        omega
      have hs : (s (k + j) : R) = (s (j - e) : R) := by
        rw [← hxs (k + j) (by omega), ← hxs _ hje, this, periodic_mul hx]
      rw [hs]
      push_cast
      rfl
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  rw [← sub_eq_zero, sub_neg_eq_add]
  exact h1

theorem trace_rec_of_charpoly {R V : Type*} [CommRing R] [Nontrivial R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (A F : Module.End R V) :
    ∃ c : Fin (Module.finrank R V) → R, ∀ k : ℕ,
      LinearMap.trace R V (A * F ^ (k + Module.finrank R V)) =
        ∑ j : Fin (Module.finrank R V), c j * LinearMap.trace R V (A * F ^ (k + j)) := by
  set D := Module.finrank R V
  have hsum := (LinearMap.charpoly_monic F).as_sum
  rw [LinearMap.charpoly_natDegree] at hsum
  have h0 := LinearMap.aeval_self_charpoly F
  rw [hsum] at h0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h0
  refine ⟨fun j => -(LinearMap.charpoly F).coeff j, fun k => ?_⟩
  have hFD : F ^ D = -∑ i ∈ Finset.range D, algebraMap R (Module.End R V) ((LinearMap.charpoly F).coeff i) * F ^ i :=
    eq_neg_of_add_eq_zero_left h0
  rw [pow_add, ← mul_assoc, hFD, mul_neg, Finset.mul_sum, map_neg, map_sum, ← Finset.sum_neg_distrib,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, map_smul, smul_eq_mul, pow_add,
    ← mul_assoc]
  ring

end RamanujanPetersson.GOS

end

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

open CurveCoh

theorem prodMap_pow' {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : Module.End R M) (g : Module.End R N) (m : ℕ) : (f.prodMap g) ^ m = (f ^ m).prodMap (g ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, LinearMap.prodMap_one]
  | succ m ih => rw [pow_succ, ih, LinearMap.prodMap_mul, ← pow_succ, ← pow_succ]

section PC

end PC

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Cnt =====
section

/-!
# S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts

* `exists_ptData_alg`: the point data of `exists_ptData` for `Ω = K̄`, `Fr = z ↦ z ^ (q ^ m)`, `ιS` the inclusion.
* **`ptSeq`**: `ptSeq g m = |C(g)| · #{u ∈ U(𝔽_{q^m}) : π(F_u) ~ g}` (an integer, `0` at `m = 0`), independent of `l`.
* **`pcSeq_eq_ptSeq`**: for `l ∤ q`, `n > 0`, `m > 0`: `pcSeq (ℤ/l^n) … g m = ptSeq g m`
  (`lefschetz_trace_inv_comp` + `lefschetz_count_main`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open GalCover CurveCoh Representation Lefschetz

section Cnt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq in
theorem frob_alg (m : ℕ) (z : AlgebraicClosure K) :
    iterateFrobenius (AlgebraicClosure K) p (e * m) z = z ^ (Fintype.card Fq ^ m) := by
  rw [iterateFrobenius_def, hq, ← pow_mul]

theorem hQ_of {r : ℕ} (hr : 0 < r) (he : 0 < e) : 1 < p ^ (e * r) :=
  Nat.one_lt_pow (Nat.mul_pos he hr).ne' (Fact.out : p.Prime).one_lt

end Cnt

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Sub =====
section

/-!
# S4-GOS-B, part Sub: subgroup sums of the point counts (O6b, group theory)

* `ptSet`, `ptFu`: the point data chosen in `ptSeq` (the `𝔽_{q^m}`-points of `U` in `K̄`, normalized Frobenius elements).
* `ptSeq_eq_sum`: `ptSeq γ m = Σ_{u} #{b ∈ Gf | b⁻¹ π(F_u) b = γ}` (`sum_card_conj_eq`).
* `card_mem_eq_sum`: `Σ_{h ∈ H'} #{b | b⁻¹ X b = h} = #{b | b⁻¹ X b ∈ H'}`.
* **`sum_ptSeq_subgroup`**: `Σ_{h ∈ H'} ptSeq h m = Σ_u #{b ∈ Gf | b⁻¹ π(F_u) b ∈ H'}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open GalCover CurveCoh Representation Lefschetz

/-- `Σ_{h ∈ H'} #{b | b⁻¹ X b = h} = #{b | b⁻¹ X b ∈ H'}`. -/
theorem card_mem_eq_sum {G : Type} [Group G] [Finite G] (H' : Subgroup G) [Fintype H'] (X : G) :
    ∑ h : H', Nat.card {b : G // b⁻¹ * X * b = h} = Nat.card {b : G // b⁻¹ * X * b ∈ H'} := by
  have hf : ∀ h : H', Finite {b : G // b⁻¹ * X * b = h} := fun _ => inferInstance
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2⟩
      invFun := fun b => ⟨⟨_, b.2⟩, ⟨b.1, rfl⟩⟩
      left_inv := ?_
      right_inv := fun b => rfl }
  rintro ⟨⟨h, hh⟩, ⟨b, hb⟩⟩
  obtain rfl : b⁻¹ * X * b = h := hb
  rfl

section Sub

end Sub

end

end RamanujanPetersson.GOS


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

section Dual

variable {Fq : Type} [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]

/-- A proper additive subgroup of `𝔽_q` is killed by `Tr(a ·)` for some `a ≠ 0`. -/
theorem exists_trace_vanish (H : AddSubgroup Fq) {c : Fq} (hc : c ∉ H) :
    ∃ a : Fq, a ≠ 0 ∧ ∀ h ∈ H, Algebra.trace (ZMod p) Fq (a * h) = 0 := by
  let P : Submodule (ZMod p) Fq := AddSubgroup.toZModSubmodule p H
  have hcP : c ∉ P := hc
  obtain ⟨g, hg, hgP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hcP inferInstance
  have hnd := traceForm_nondegenerate (ZMod p) Fq
  have hspec := fun v : Fq => LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) g v
  refine ⟨((Algebra.traceForm (ZMod p) Fq).toDual hnd).symm g, ?_, fun h hh => ?_⟩
  · intro h0
    apply hg
    have := hspec c
    rw [h0, map_zero, LinearMap.zero_apply] at this
    exact this.symm
  · have h1 : g h = 0 := by
      have hm : g h ∈ P.map g := Submodule.mem_map_of_mem (p := P) hh
      rw [hgP] at hm
      exact hm
    rw [← Algebra.traceForm_apply, hspec h, h1]

end Dual

section Deg

variable {k : Type} [Field k]

/-- `P^p - P = -(b f)` has no solution `P ∈ k[X]` when `b ≠ 0`, `deg f ≥ 1` and `p ∤ deg f`. -/
theorem not_as_poly {p : ℕ} (hp : 2 ≤ p) {P f : k[X]} {b : k} (hb : b ≠ 0) (h : P ^ p - P = -(C b * f))
    (hN : 1 ≤ f.natDegree) (hpN : ¬ p ∣ f.natDegree) : False := by
  have hR : (-(C b * f)).natDegree = f.natDegree := by
    rw [natDegree_neg, natDegree_C_mul hb]
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [natDegree_eq_zero] at h0
    obtain ⟨c, rfl⟩ := h0
    have : (C c ^ p - C c).natDegree = 0 := by
      rw [← C_pow, ← C_sub, natDegree_C]
    rw [h, hR] at this
    omega
  · have hlt : P.natDegree < (P ^ p).natDegree := by
      rw [natDegree_pow]
      nlinarith
    have := natDegree_sub_eq_left_of_natDegree_lt hlt
    rw [h, hR, natDegree_pow] at this
    exact hpN ⟨P.natDegree, this⟩

end Deg

section Geo

variable (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] [CharP Fq p]
  (k : Type) [Field k] [Algebra Fq k]
  (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

/-- `cU` as a ring hom. -/
abbrev cUHom : Fq →+* maxUnram k[X] FK :=
  (algebraMap FK (maxUnram k[X] FK)).comp (algebraMap Fq FK)

include Fq in
theorem charP_U : CharP (maxUnram k[X] FK) p := by
  haveI : CharP FK p := charP_of_injective_algebraMap (algebraMap Fq FK).injective p
  exact charP_of_injective_algebraMap (algebraMap FK (maxUnram k[X] FK)).injective p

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

open GalCover GOS Lefschetz CurveCoh

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

theorem count_alg {h1 h2 dM dI N : ℕ} (hg : (h2 : ℚ) - h1 = dM - N * ((dM - dI : ℕ) : ℚ)) (h2e : h2 = dI)
    (hle : dI ≤ dM) (hN : 1 ≤ N) : h1 = (N - 1) * (dM - dI) := by
  rw [h2e] at hg
  have hq' : (h1 : ℚ) = (((N - 1) * (dM - dI) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hN, Nat.cast_sub hle] at hg ⊢
    linarith
  exact_mod_cast hq'

end AS

end RamanujanPetersson.EtOrth

end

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

/-- `{b | ∃ s ∈ S, s b ∈ f(𝔭)}`. -/
def locIdeal : Ideal B where
  carrier := {b | ∃ s ∈ Sm, ∃ x ∈ 𝔭, f s * b = f x}
  add_mem' := by
    rintro a b ⟨s, hs, x, hx, h⟩ ⟨t, ht, y, hy, h'⟩
    refine ⟨s * t, Sm.mul_mem hs ht, t * x + s * y,
      𝔭.add_mem (𝔭.mul_mem_left _ hx) (𝔭.mul_mem_left _ hy), ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨1, Sm.one_mem, 0, 𝔭.zero_mem, by simp⟩
  smul_mem' := by
    rintro c b ⟨s, hs, x, hx, h⟩
    obtain ⟨t, ht, z, hz⟩ := hloc c
    refine ⟨t * s, Sm.mul_mem ht hs, z * x, 𝔭.mul_mem_left _ hx, ?_⟩
    rw [smul_eq_mul, map_mul, map_mul, ← hz, ← h]
    ring

theorem mem_locIdeal {b : B} : b ∈ locIdeal f Sm 𝔭 hloc ↔ ∃ s ∈ Sm, ∃ x ∈ 𝔭, f s * b = f x := Iff.rfl

variable {f Sm 𝔭} (hf : Function.Injective f) [h𝔭 : 𝔭.IsPrime] (hS : ∀ s ∈ Sm, s ∉ 𝔭)

include hf hS in
theorem comap_locIdeal : (locIdeal f Sm 𝔭 hloc).comap f = 𝔭 := by
  ext x
  constructor
  · rintro ⟨s, hs, y, hy, h⟩
    rw [← map_mul] at h
    have hm : s * x ∈ 𝔭 := (hf h) ▸ hy
    rcases h𝔭.mem_or_mem hm with h1 | h1
    · exact absurd h1 (hS s hs)
    · exact h1
  · intro hx
    exact ⟨1, Sm.one_mem, x, hx, by rw [map_one, one_mul]⟩

end LocIdeal

end RamanujanPetersson.EtPi1Geo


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

/-- `K[X][1/X]`, the coordinate ring of the overlap of the two charts. -/
abbrev Lx : Type := Localization.Away (Polynomial.X : Polynomial K)

/-- `T ↦ 1/X`: the overlap seen in the chart `chartA1` (coordinate `T = X₁/X₀`). -/
def betaA1 : Polynomial K →+* Lx K :=
  Polynomial.eval₂RingHom (algebraMap K (Lx K)) (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K))

theorem betaA1_X : betaA1 K Polynomial.X = IsLocalization.Away.invSelf (Polynomial.X : Polynomial K) :=
  Polynomial.eval₂_X _ _

theorem betaA1_C (a : K) : betaA1 K (Polynomial.C a) = algebraMap K (Lx K) a := Polynomial.eval₂_C _ _

/-- `X₀ X₁`. -/
abbrev x01 : MvPolynomial (Fin 2) K := X 0 * X 1

/-- `a/(X₀X₁)^n ↦ dehom'(a)/X^n`. -/
def gammaA1 : Away (homogeneousSubmodule (Fin 2) K) (x01 K) →+* Lx K :=
  (IsLocalization.Away.lift (x01 K) (S := Localization.Away (x01 K))
    (g := (algebraMap (Polynomial K) (Lx K)).comp (dehom' (K := K)).toRingHom) (by
      show IsUnit (algebraMap (Polynomial K) (Lx K) (dehom' (X 0 * X 1)))
      rw [map_mul, dehom'_X0, dehom'_X1, mul_one]
      exact IsLocalization.Away.algebraMap_isUnit _)).comp
    (algebraMap (Away (homogeneousSubmodule (Fin 2) K) (x01 K)) (Localization.Away (x01 K)))

theorem monomial_two (d : Fin 2 →₀ ℕ) (c : K) :
    (monomial d c : MvPolynomial (Fin 2) K) = C c * X 0 ^ d 0 * X 1 ^ d 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]

/-- Homogeneity: `a(X, 1) = X^n a(1, 1/X)` on the overlap. -/
theorem dehom'_eq {n : ℕ} {a : MvPolynomial (Fin 2) K} (ha : a.IsHomogeneous n) :
    algebraMap (Polynomial K) (Lx K) (dehom' a) =
      algebraMap (Polynomial K) (Lx K) Polynomial.X ^ n * betaA1 K (dehom a) := by
  conv_lhs => rw [a.as_sum]
  conv_rhs => rw [a.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd2 := degree_two_of_mem_support ha hd
  have hu := IsLocalization.Away.mul_invSelf (S := Lx K) (Polynomial.X : Polynomial K)
  rw [monomial_two, ← hd2]
  simp only [map_mul, map_pow, dehom'_X0, dehom'_X1, dehom_X0, dehom_X1, one_pow, mul_one,
    betaA1_X]
  have hc : betaA1 K (algebraMap K (Polynomial K) (coeff d a)) =
      algebraMap (Polynomial K) (Lx K) (algebraMap K (Polynomial K) (coeff d a)) := by
    rw [← IsScalarTower.algebraMap_apply K (Polynomial K) (Lx K), Polynomial.algebraMap_eq, betaA1_C]
  rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C, hc, pow_add]
  generalize algebraMap (Polynomial K) (Lx K) (algebraMap K (Polynomial K) (coeff d a)) = A
  generalize algebraMap (Polynomial K) (Lx K) Polynomial.X = x at hu ⊢
  calc A * x ^ d 0 = A * x ^ d 0 * (x * IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) ^ d 1 := by
        rw [hu, one_pow, mul_one]
    _ = _ := by ring

end ChA

end RamanujanPetersson.EtPi1Geo

end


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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.GenFrac

section ChB

variable (K : Type) [Field K]

theorem p1Chart_infPt : p1Chart K (P1.infPt K) = chartA1' K := by
  unfold p1Chart
  exact if_neg (P1.infPt_not_mem_range K)

end ChB

section Res

/-- The residue map `R → κ(x)` at the point `x` of `Spec R`. -/
def resA (R : Type) [CommRing R] (x : Spec (CommRingCat.of R)) :
    R →+* (Spec (CommRingCat.of R)).residueField x :=
  (Scheme.Spec.residueFieldIso (CommRingCat.of R) x).inv.hom.comp (algebraMap (CommRingCat.of R) _)

theorem resA_congr (R : Type) [CommRing R] {x y : Spec (CommRingCat.of R)} (e : x = y) (a : R) :
    ((Spec (CommRingCat.of R)).residueFieldCongr e).hom.hom (resA R x a) = resA R y a := by
  subst e
  simp

end Res

section TS

end TS

section SpE

end SpE

end RamanujanPetersson.EtPi1Geo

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

include hsurj in
theorem exists_common_den (T : Finset A) : ∃ s ∈ M, ∀ a ∈ T, ∃ x : R, φ s * a = φ x := by
  classical
  refine Finset.induction_on T ⟨1, M.one_mem, fun a ha => by simp at ha⟩ ?_
  intro b T _ ih
  obtain ⟨s, hs, h⟩ := ih
  obtain ⟨t, ht, y, hy⟩ := hsurj b
  refine ⟨s * t, M.mul_mem hs ht, fun a ha => ?_⟩
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact ⟨s * y, by rw [map_mul, map_mul, mul_assoc, hy]⟩
  · obtain ⟨x, hx⟩ := h a ha
    exact ⟨t * x, by rw [map_mul, map_mul, ← hx]; ring⟩

end Den

section Oinf

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)]

/-- Evaluation at `1/T`: `𝔽_q[u] → 𝔽_q(T)`, `u ↦ 1/T`. -/
def evI : Fq[X] →+* RatFunc Fq := eval₂RingHom (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹

omit [DecidableEq (RatFunc Fq)] in
theorem evI_apply (s : Fq[X]) : evI Fq s = eval₂ (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹ s := rfl

omit [DecidableEq (RatFunc Fq)] in
theorem eval₂_X_eq (p : Fq[X]) : eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X p = algebraMap Fq[X] (RatFunc Fq) p := by
  have := eval₂_algebraMap_X p (IsScalarTower.toAlgHom Fq Fq[X] (RatFunc Fq))
  rwa [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply, RatFunc.algebraMap_X] at this

end Oinf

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

open Polynomial CurveCoh

/-- Polynomials with nonzero constant term. -/
def M0 (k : Type) [Field k] : Submonoid (Polynomial k) where
  carrier := {P | P.coeff 0 ≠ 0}
  mul_mem' {a b} ha hb := by
    show (a * b).coeff 0 ≠ 0
    rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero ha hb
  one_mem' := by simp

theorem mem_M0 {k : Type} [Field k] {P : Polynomial k} : P ∈ M0 k ↔ P.coeff 0 ≠ 0 := Iff.rfl

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)]

omit [DecidableEq (RatFunc Fq)] in
theorem evI_injective : Function.Injective (evI Fq) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  letI : Invertible ((RatFunc.X : RatFunc Fq)⁻¹) := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have h := eval₂_reflect_mul_pow (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹ s.natDegree s le_rfl
  rw [invOf_eq_inv, inv_inv, eval₂_X_eq, ← evI_apply, hs] at h
  have h2 : algebraMap Fq[X] (RatFunc Fq) (reflect s.natDegree s) = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
  exact reflect_eq_zero_iff.1 ((map_eq_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).1 h2)

end RamanujanPetersson.EtPi1Geo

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

theorem pow_pow_mul_eq_self {L : Type} [Monoid L] {x : L} {q n : ℕ} (h : x ^ q ^ n = x) (k : ℕ) :
    x ^ q ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

end Gen

section Eval

variable {B B' : Type} [CommRing B] [CommRing B']

theorem eval_mem_of_coeff_mem (I : Ideal B) (g : B[X]) (h : ∀ n, g.coeff n ∈ I) (z : B) : g.eval z ∈ I := by
  rw [eval_eq_sum, sum_def]
  exact I.sum_mem fun n _ => I.mul_mem_right _ (h n)

/-- `τ (f(z)) - f(z) ∈ Q` when `τ` fixes `z` and acts on the coefficients (through `ι'`) by an inertia element. -/
theorem sub_mem_of_eval_map (ι' : B' →+* B) (τ : B →+* B) (s : B' →+* B') (hcomm : ∀ b, τ (ι' b) = ι' (s b))
    (Q : Ideal B) (hs : ∀ b, ι' (s b - b) ∈ Q) (f : B'[X]) (z : B) (hz : τ z = z) :
    τ ((f.map ι').eval z) - (f.map ι').eval z ∈ Q := by
  have h1 : τ.comp ι' = ι'.comp s := RingHom.ext hcomm
  rw [eval_map, hom_eval₂, h1, hz, ← eval₂_map, ← eval₂_sub, ← eval_map]
  refine eval_mem_of_coeff_mem Q _ (fun n => ?_) z
  rw [coeff_map, coeff_sub, coeff_map]
  exact hs _

end Eval

end

end EtPi1Geo
end RamanujanPetersson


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

theorem isIntegral_of_pow_eq_self {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} (hn : 0 < n)
    {ζ : S} (hζ : ζ ^ p ^ n = ζ) : IsIntegral R ζ := by
  have h1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  refine ⟨X ^ p ^ n - X, monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by exact_mod_cast h1)), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X, hζ, sub_self]

theorem discr_pow_eq_self {ζ : Ω} {n : ℕ} (hζ : ζ ^ p ^ n = ζ) (hi : IsIntegral L' ζ)
    [Algebra.IsSeparable L' L'⟮ζ⟯] :
    Algebra.discr L' (adjoin.powerBasis hi).basis ^ p ^ n = Algebra.discr L' (adjoin.powerBasis hi).basis := by
  set pb := adjoin.powerBasis hi
  have : CharP (AlgebraicClosure L') p := charP_of_injective_algebraMap (algebraMap L' _).injective p
  have : FiniteDimensional L' L'⟮ζ⟯ := adjoin.finiteDimensional hi
  have hc : Fintype.card (L'⟮ζ⟯ →ₐ[L'] AlgebraicClosure L') = pb.dim := by
    rw [AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (L'⟮ζ⟯ →ₐ[L'] AlgebraicClosure L') := (Fintype.equivFinOfCardEq hc).symm
  have hd := Algebra.discr_powerBasis_eq_prod L' (AlgebraicClosure L') pb e
  have hg : pb.gen ^ p ^ n = pb.gen := by
    apply Subtype.ext
    rw [adjoin.powerBasis_gen]
    simpa using hζ
  have hfix : ∀ i, iterateFrobenius (AlgebraicClosure L') p n (e i pb.gen) = e i pb.gen := fun i => by
    rw [iterateFrobenius_def, ← map_pow, hg]
  apply (algebraMap L' (AlgebraicClosure L')).injective
  rw [map_pow, ← iterateFrobenius_def (R := AlgebraicClosure L') p n, hd, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_sub, hfix, hfix]

end Disc

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_DescH =====
section

/-!
# S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions

`F = Frac A'` of characteristic `p`, `FK ⊇ F` generated by constants, `FK` acting on `F̄ = AlgebraicClosure F`.
**`mem_maxUnram_of_unrIn_const`**: every finite Galois `L/FK` inside `F̄`, unramified over `A'`, lies in
`maxUnram A' F`. (Primitive element `α`; finitely many coefficients in `F⟮ζ⟯`, `ζ` constant; `L' = E⟮α⟯` over
`E = F⟮ζ⟯` is Galois; an inertia element `σ` of `L'/E` extends to `τ ∈ Gal(L/FK)`, which is inertial because
adjoining a constant does not enlarge integral closures (G1); so `τ = 1`, `σ = 1`.)
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Helpers

variable {K W : Type} [Field K] [Field W] [Algebra K W]

theorem exists_eq_adjoin_simple (L : IntermediateField K W) [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ α : W, L = K⟮α⟯ := by
  obtain ⟨α₀, h⟩ := Field.exists_primitive_element K L
  refine ⟨(α₀ : W), ?_⟩
  have h1 : (K⟮α₀⟯).map L.val = K⟮L.val α₀⟯ := by rw [adjoin_map, Set.image_singleton]
  rw [h, ← AlgHom.fieldRange_eq_map, fieldRange_val] at h1
  exact h1

theorem exists_aeval_eq {α : W} (hα : IsIntegral K α) {y : W} (hy : y ∈ K⟮α⟯) : ∃ h : K[X], aeval α h = y := by
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  exact (AlgHom.mem_range _).1 hy

theorem aeval_mem_of_coeffs {σ : Type} [SetLike σ W] [SubsemiringClass σ W] (S : σ) {α : W} (hα : α ∈ S)
    (h : K[X]) (hc : ∀ c ∈ h.coeffs, algebraMap K W c ∈ S) : aeval α h ∈ S := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  by_cases hi : h.coeff i = 0
  · rw [hi, map_zero, zero_mul]; exact zero_mem S
  · exact mul_mem (hc _ (coeff_mem_coeffs hi)) (pow_mem hα i)

theorem exists_map_eq {F' : Type} [Field F'] [Algebra F' W] (E : IntermediateField F' W) (h : K[X])
    (hc : ∀ c ∈ h.coeffs, algebraMap K W c ∈ E) :
    ∃ h' : Polynomial E, h'.map (algebraMap E W) = h.map (algebraMap K W) := by
  have hl : h.map (algebraMap K W) ∈ lifts (algebraMap E W) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [coeff_map]
    by_cases hn : h.coeff n = 0
    · rw [hn, map_zero]; exact ⟨0, map_zero _⟩
    · exact ⟨⟨_, hc _ (coeff_mem_coeffs hn)⟩, rfl⟩
  exact (mem_lifts _).1 hl

theorem algebraMap_mem_adjoin {F' : Type} [Field F'] [Algebra F' K] [Algebra F' W] [IsScalarTower F' K W]
    {ζ c : K} (hc : c ∈ F'⟮ζ⟯) : algebraMap K W c ∈ F'⟮algebraMap K W ζ⟯ := by
  have h1 : (F'⟮ζ⟯).map (IsScalarTower.toAlgHom F' K W) = F'⟮algebraMap K W ζ⟯ := by
    rw [adjoin_map, Set.image_singleton]; rfl
  rw [← h1]
  exact ⟨c, hc, rfl⟩

theorem isIntegral_coe_iff {R : Type} [CommRing R] [Algebra R K] [Algebra R W] [IsScalarTower R K W]
    (S : IntermediateField K W) (x : S) : IsIntegral R x ↔ IsIntegral R (x : W) :=
  (isIntegral_algHom_iff (S.val.restrictScalars R) S.val.toRingHom.injective).symm

end Helpers

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_DescM =====
section

/-!
# S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension

`F = Frac A'` of characteristic `p`, `FK ⊇ F` generated by constants, `FK` acting on `F̄ = AlgebraicClosure F`.
**`mem_maxUnram_of_unrIn_const`**: every finite Galois `L/FK` inside `F̄`, unramified over `A'`, lies in
`maxUnram A' F`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

theorem isIntegral_of_algebraMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] (h : ∀ r, algebraMap S T (algebraMap R S r) = algebraMap R T r) {x : T}
    (hx : IsIntegral R x) : IsIntegral S x := by
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r => (h r).symm
  exact hx.tower_top

section Descent

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra FK (AlgebraicClosure F)] [IsScalarTower F FK (AlgebraicClosure F)]

instance isScalarTower_A'_FK : IsScalarTower A' FK (AlgebraicClosure F) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A' F FK a, ← IsScalarTower.algebraMap_apply F FK (AlgebraicClosure F),
      IsScalarTower.algebraMap_apply A' F (AlgebraicClosure F) a]

end Descent

end

end EtPi1Geo
end RamanujanPetersson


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

/-- `ι` restricted to `K_U(A) → K_U(A')`. -/
def jι : maxUnram A K →ₐ[K] maxUnram A' K' where
  toFun y := ⟨ι y, map_mem_maxUnram ι y.2⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' x y := Subtype.ext (map_mul ι (x : AlgebraicClosure K) y)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' x y := Subtype.ext (map_add ι (x : AlgebraicClosure K) y)
  commutes' c := Subtype.ext (ι.commutes c)

theorem jι_coe (y : maxUnram A K) : ((jι (A' := A') ι y : maxUnram A' K') : AlgebraicClosure K') = ι y := rfl

theorem jι_injective : Function.Injective (jι (A := A) (A' := A') ι) := fun _ _ h =>
  Subtype.ext (RingHom.injective (ι : AlgebraicClosure K →+* AlgebraicClosure K') (congrArg Subtype.val h))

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

/-- The chosen `F`-embedding `FK → F̄`. -/
def phiFK : FK →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift

/-- `F̄` as an `FK`-algebra through `phiFK` (not an instance). -/
def algFK : Algebra FK (AlgebraicClosure F) := (phiFK F FK).toRingHom.toAlgebra

theorem towerFK : @IsScalarTower F FK (AlgebraicClosure F) _ (algFK F FK).toSMul _ := by
  letI := algFK F FK
  exact IsScalarTower.of_algebraMap_eq fun c => ((phiFK F FK).commutes c).symm

end Cmp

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

theorem charP_k (Fq k : Type) [Field Fq] [Field k] [Algebra Fq k] (p : ℕ) [CharP Fq p] : CharP k p :=
  charP_of_injective_algebraMap (algebraMap Fq k).injective p

theorem charP_RF (Fq : Type) [Field Fq] (p : ℕ) [CharP Fq p] : CharP (RatFunc Fq) p :=
  charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p

section A1

variable (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- `𝔽_q[X] → k[X]` coefficientwise (local use only). -/
abbrev algPK : Algebra Fq[X] k[X] := (mapRingHom (algebraMap Fq k)).toAlgebra

/-- `𝔽_q[X] → FK` through `k[X]` (local use only). -/
abbrev algPF : Algebra Fq[X] FK := ((algebraMap k[X] FK).comp (mapRingHom (algebraMap Fq k))).toAlgebra

theorem injective_PF : Function.Injective ((algebraMap k[X] FK).comp (mapRingHom (algebraMap Fq k))) :=
  (IsFractionRing.injective k[X] FK).comp (map_injective _ (algebraMap Fq k).injective)

/-- `𝔽_q(X) → FK` (local use only). -/
abbrev algRF : Algebra (RatFunc Fq) FK :=
  (IsFractionRing.lift (K := RatFunc Fq) (injective_PF Fq k FK)).toAlgebra

/-- `k → FK` (local use only). -/
abbrev algKF : Algebra k FK := ((algebraMap k[X] FK).comp C).toAlgebra

theorem tower_PRF : letI := algRF Fq k FK; letI := algPF Fq k FK; IsScalarTower Fq[X] (RatFunc Fq) FK := by
  letI := algRF Fq k FK; letI := algPF Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap _ a).symm

omit [IsFractionRing k[X] FK] in
theorem tower_PKF : letI := algPK Fq k; letI := algPF Fq k FK; IsScalarTower Fq[X] k[X] FK := by
  letI := algPK Fq k; letI := algPF Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algRF_X : letI := algRF Fq k FK
    algebraMap (RatFunc Fq) FK RatFunc.X = algebraMap k[X] FK X := by
  letI := algRF Fq k FK
  show IsFractionRing.lift (K := RatFunc Fq) (injective_PF Fq k FK) RatFunc.X = _
  rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap, RingHom.comp_apply, coe_mapRingHom, map_X]

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [Fact p.Prime] [Finite Fq] in
theorem hq_A1 [Fintype Fq] : ∃ e, 0 < e ∧ Fintype.card Fq = p ^ e := by
  obtain ⟨n, -, hn⟩ := FiniteField.card Fq p
  exact ⟨n, n.pos, hn⟩

end A1

section CmpA1

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_ChC =====
section

/-!
# S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`

`psiInf K : Spec K[X][1/X] ⟶ pullback (p1Chart ∞) chartA1` (from `chart_square`) hits `genEta` at the generic
point (`psiInf_w`); reading residues there (`psi_res_fst`, `psi_res_snd`) and `trSep_resA` give
**`iotaP1_inf_mul`**: `α(a) β(b) = β(b')` in `K[X][1/X]` ⇒ `ι(a) · b = b'` in `κ(η_{K[T]})`; hence
**`iotaP1_inf_X`** (`ι(X) · T = 1`), **`iotaP1_inf_C`** (`ι(c) = c`) and their `fracIso` forms
**`fracIso_symm_iotaP1_X`** (`ι(X) = 1/T` in `FK`) and **`fracIso_symm_iotaP1_C`**.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr

theorem resA_specMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (y : Spec (CommRingCat.of S))
    (a : R) :
    ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap y).hom (resA R (Spec.map (CommRingCat.ofHom φ) y) a) =
      resA S y (φ a) :=
  congrArg (fun f => f.hom a) (GalTrE.algebraMap_residueFieldIso_inv_residueFieldMap (CommRingCat.ofHom φ) y)

section ChC

variable (K : Type) [Field K]

instance isDomain_Lx : IsDomain (Lx K) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

theorem algebraMap_Lx_injective : Function.Injective (algebraMap (Polynomial K) (Lx K)) :=
  IsLocalization.injective (Lx K) (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

theorem specMap_genPt : Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) (GenBr.genPt (Lx K)) =
    GenBr.genPt (Polynomial K) :=
  PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (algebraMap_Lx_injective K))

end ChC

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.Lefschetz Polynomial CurveCoh

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

omit [IsAlgClosed k] in
theorem infPt_notMem : P1.infPt k ∉ Set.range (chartA1 k) := fun h =>
  ((P1.mem_range_chartA1_iff k (P1.infPt k)).1 h) rfl

end Asm2

end RamanujanPetersson.EtPi1Geo

end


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

variable (R : Type) [CommRing R]

/-- The shift `s ↦ (k ↦ s (k + 1))` on sequences. -/
def shiftE : Module.End R (ℕ → R) where
  toFun s k := s (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R}

theorem shiftE_pow_apply (j : ℕ) (s : ℕ → R) (k : ℕ) : (shiftE R ^ j) s k = s (k + j) := by
  induction j generalizing s with
  | zero => rw [pow_zero, Module.End.one_apply, add_zero]
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    show s (k + j + 1) = s (k + (j + 1))
    rw [add_assoc]

theorem aeval_shiftE_apply (P : R[X]) (s : ℕ → R) (k : ℕ) :
    aeval (shiftE R) P s k = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * s (k + j) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, shiftE_pow_apply, smul_eq_mul]

theorem aeval_mul_eq_zero (P Q : R[X]) {s : ℕ → R} (h : aeval (shiftE R) Q s = 0) :
    aeval (shiftE R) (P * Q) s = 0 := by
  rw [map_mul, Module.End.mul_apply, h, map_zero]

theorem aeval_add_of (P Q : R[X]) {s t : ℕ → R} (hs : aeval (shiftE R) P s = 0)
    (ht : aeval (shiftE R) Q t = 0) : aeval (shiftE R) (P * Q) (s + t) = 0 := by
  have h1 : aeval (shiftE R) (P * Q) s = 0 := by rw [mul_comm]; exact aeval_mul_eq_zero Q P hs
  rw [LinearMap.map_add, h1, aeval_mul_eq_zero P Q ht, add_zero]

theorem aeval_sub_of (P Q : R[X]) {s t : ℕ → R} (hs : aeval (shiftE R) P s = 0)
    (ht : aeval (shiftE R) Q t = 0) : aeval (shiftE R) (P * Q) (s - t) = 0 := by
  have h1 : aeval (shiftE R) (P * Q) s = 0 := by rw [mul_comm]; exact aeval_mul_eq_zero Q P hs
  rw [LinearMap.map_sub, h1, aeval_mul_eq_zero P Q ht, sub_zero]

theorem aeval_prod_sum {ι : Type} (S : Finset ι) (P : ι → R[X]) (f : ι → ℕ → R) :
    (∀ i ∈ S, aeval (shiftE R) (P i) (f i) = 0) → aeval (shiftE R) (∏ i ∈ S, P i) (∑ i ∈ S, f i) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _; rw [Finset.sum_empty, map_zero]
  | insert i S hi ih =>
    intro h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aeval_add_of _ _ (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_X_sub_C_geom (c : R) : aeval (shiftE R) (X - C c) (fun k => c ^ k) = 0 := by
  funext k
  rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  show c ^ (k + 1) - c * c ^ k = 0
  ring

theorem aeval_X_pow_sub_one {n : ℕ} {s : ℕ → R} (hs : ∀ k, s (k + n) = s k) :
    aeval (shiftE R) (X ^ n - 1 : R[X]) s = 0 := by
  funext k
  rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Pi.sub_apply, shiftE_pow_apply,
    Module.End.one_apply, hs, sub_self, Pi.zero_apply]

theorem aeval_int_of_complex (P : ℤ[X]) (s : ℕ → ℤ)
    (h : aeval (shiftE ℂ) (P.map (Int.castRingHom ℂ)) (fun k => (s k : ℂ)) = 0) : aeval (shiftE ℤ) P s = 0 := by
  funext k
  have hk := congr_fun h k
  rw [aeval_shiftE_apply, natDegree_map_eq_of_injective (RingHom.injective_int _), Pi.zero_apply] at hk
  simp only [coeff_map, eq_intCast] at hk
  rw [aeval_shiftE_apply, Pi.zero_apply]
  exact_mod_cast hk

end Shift

section Dil

variable {R : Type} [CommRing R]

/-- The dilation `m ↦ [d ∣ m] d a(m/d)`. -/
def dil (d : ℕ) (a : ℕ → R) (m : ℕ) : R := if d ∣ m then (d : R) * a (m / d) else 0

theorem dil_add (d : ℕ) (a b : ℕ → R) : dil d (a + b) = dil d a + dil d b := by
  funext m
  simp only [dil, Pi.add_apply]
  split_ifs <;> ring

theorem dil_smul (d : ℕ) (c : R) (a : ℕ → R) : dil d (c • a) = c • dil d a := by
  funext m
  simp only [dil, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem dil_zero (d : ℕ) : dil d (0 : ℕ → R) = 0 := by
  funext m
  simp [dil]

theorem shiftE_pow_dil {d : ℕ} (hd : 0 < d) (a : ℕ → R) : (shiftE R ^ d) (dil d a) = dil d (shiftE R a) := by
  funext m
  rw [shiftE_pow_apply]
  unfold dil
  by_cases h : d ∣ m
  · rw [if_pos ((Nat.dvd_add_right h).2 (dvd_refl d)), if_pos h, Nat.add_div_right m hd]
    rfl
  · rw [if_neg (fun h' => h (Nat.dvd_add_self_right.1 h')), if_neg h]

theorem pow_shiftE_pow_dil {d : ℕ} (hd : 0 < d) (n : ℕ) (a : ℕ → R) :
    ((shiftE R ^ d) ^ n) (dil d a) = dil d ((shiftE R ^ n) a) := by
  induction n generalizing a with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, shiftE_pow_dil hd, ih, pow_succ, Module.End.mul_apply]

theorem aeval_expand_dil {d : ℕ} (hd : 0 < d) (P : R[X]) (a : ℕ → R) :
    aeval (shiftE R) (expand R d P) (dil d a) = dil d (aeval (shiftE R) P a) := by
  rw [expand_aeval]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq, dil_add]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, pow_shiftE_pow_dil hd, dil_smul]

theorem aeval_expand_dil_eq_zero {d : ℕ} (hd : 0 < d) {P : R[X]} {a : ℕ → R} (h : aeval (shiftE R) P a = 0) :
    aeval (shiftE R) (expand R d P) (dil d a) = 0 := by
  rw [aeval_expand_dil hd, h, dil_zero]

end Dil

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

section Lvl

variable {Fq : Type} [Field Fq] [Fintype Fq] {Ω : Type} [Field Ω] [Algebra Fq Ω]

theorem exists_prim_level_alg [IsAlgClosed Ω] {m : ℕ} (hm : 0 < m) :
    ∃ ζ : Ω, IsPrimitiveRoot ζ (Fintype.card Fq ^ m - 1) := by
  have hq1 : 1 ≤ Fintype.card Fq ^ m := Nat.one_le_pow _ _ Fintype.card_pos
  have hq0 : (Fintype.card Fq : Ω) = 0 := by
    rw [← map_natCast (algebraMap Fq Ω), FiniteField.cast_card_eq_zero, map_zero]
  have hne : NeZero (((Fintype.card Fq ^ m - 1 : ℕ) : Ω)) := by
    refine ⟨?_⟩
    rw [Nat.cast_sub hq1, Nat.cast_pow, hq0, zero_pow hm.ne', Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Ω (Fintype.card Fq ^ m - 1)

end Lvl

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Hank =====
section

/-!
# S4-GOS-B, part Hank: an integer sequence with monic recurrences of bounded order modulo every `l ^ n`
satisfies a nonzero integer linear recurrence

* `den_clear`: clearing one denominator;
* **`exists_rec_of_mod_pow`**: if for every `n` the sequence `s : ℕ → ℤ` satisfies, modulo `l ^ n`, a monic linear
  recurrence of order `D` (`s (k + D) = Σ_{j<D} c_j s (k + j)`), then some nonzero `μ : Fin (D+1) → ℤ` satisfies
  `Σ_j μ_j s (k + j) = 0` for all `k` (Hankel rank over `ℚ` + a left inverse with cleared denominators).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

theorem den_clear (q : ℚ) {d : ℕ} (hd : q.den ∣ d) :
    ((((d / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) = (d : ℚ) * q := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-- The truncated Hankel matrix `(s (k + j))_{k < M, j ≤ D}` over `ℚ`. -/
def hankA (s : ℕ → ℤ) (D M : ℕ) : Matrix (Fin M) (Fin (D + 1)) ℚ := Matrix.of fun k j => (s (k + j) : ℚ)

theorem mem_ker_hankA {s : ℕ → ℤ} {D M : ℕ} (μ : Fin (D + 1) → ℚ) :
    μ ∈ LinearMap.ker (hankA s D M).mulVecLin ↔ ∀ k : Fin M, ∑ j : Fin (D + 1), (s (k + j) : ℚ) * μ j = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp [hankA, Matrix.mulVec, dotProduct]

theorem ker_hankA_anti {s : ℕ → ℤ} {D M M' : ℕ} (h : M ≤ M') :
    LinearMap.ker (hankA s D M').mulVecLin ≤ LinearMap.ker (hankA s D M).mulVecLin := by
  intro μ hμ
  rw [mem_ker_hankA] at hμ ⊢
  exact fun k => hμ ⟨k, lt_of_lt_of_le k.2 h⟩

end RamanujanPetersson.GOS

end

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

section RamPow

end RamPow

theorem pow_mem_iff_of_coprime {H : Type*} [Group H] (Hs : Subgroup H) (σ : H) {c : ℕ}
    (hc : Nat.Coprime c (orderOf σ)) : σ ^ c ∈ Hs ↔ σ ∈ Hs := by
  refine ⟨fun h => ?_, fun h => pow_mem h c⟩
  obtain ⟨d, hd⟩ := exists_pow_eq_self_of_coprime hc
  rw [← hd]
  exact pow_mem h d

theorem pow_eq_one_iff_of_coprime {H : Type*} [Group H] (σ : H) {c : ℕ}
    (hc : Nat.Coprime c (orderOf σ)) : σ ^ c = 1 ↔ σ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
  obtain ⟨d, hd⟩ := exists_pow_eq_self_of_coprime hc
  rw [← hd, h, one_pow]

section IQ

end IQ

section Tow

end Tow

end RamanujanPetersson.GOS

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

theorem orderOf_pow_lt {τ : G} (hτ : IsOfFinOrder τ) {c : ℕ} (hc : ¬ Nat.Coprime c (orderOf τ)) :
    orderOf (τ ^ c) < orderOf τ := by
  rw [hτ.orderOf_pow]
  have hg : 1 < Nat.gcd (orderOf τ) c := by
    have h0 : Nat.gcd (orderOf τ) c ≠ 0 := Nat.gcd_ne_zero_left hτ.orderOf_pos.ne'
    have h1 : Nat.gcd (orderOf τ) c ≠ 1 := by
      rw [Nat.gcd_comm]; exact hc
    omega
  exact Nat.div_lt_self hτ.orderOf_pos hg

end Mob

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Rat =====
section

/-!
# S4-GOS-B, part Rat: an integral class function with the subgroup sums of `Φ` and Fermat congruences is `Φ`

* `eq_zero_of_large_prime_dvd`: an integer divisible by arbitrarily large primes is `0`;
* `pow_eq_of_prime_congr` (Dirichlet): if `r(σ ^ l) ≡ r(σ) mod l` for all primes `l > N₀`, then
  `r(σ ^ c) = r(σ)` for every `c` prime to `ord σ`;
* `sum_zpowers_eq_sum_range`: `Σ_{h ∈ ⟨τ⟩} g h = Σ_{c < ord τ} g (τ ^ c)`;
* **`eq_Phi_of_congr`**: `r : G → ℤ` with `r(σ ^ l) ≡ r(σ) mod l` (large primes `l`) and
  `Σ_{h ∈ ⟨τ⟩} r h = |⟨τ⟩| χ_c(L^⟨τ⟩)` for all `τ` is the global character `Φ` (finite places unramified).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

section Gen

theorem eq_zero_of_large_prime_dvd (a : ℤ) (h : ∀ B : ℕ, ∃ p > B, p.Prime ∧ (p : ℤ) ∣ a) : a = 0 := by
  by_contra ha
  obtain ⟨p, hp, -, hdvd⟩ := h a.natAbs
  have h1 : p ∣ a.natAbs := by
    rw [← Int.natAbs_dvd_natAbs] at hdvd
    simpa using hdvd
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 ha) h1
  omega

variable {G : Type*} [Group G] [Finite G]

theorem pow_eq_of_prime_congr (r : G → ℤ) (N0 : ℕ)
    (h1 : ∀ σ : G, ∀ l : ℕ, l.Prime → N0 < l → ((r (σ ^ l) : ZMod l) = (r σ : ZMod l)))
    (σ : G) {c : ℕ} (hc : Nat.Coprime c (orderOf σ)) : r (σ ^ c) = r σ := by
  have hm : 0 < orderOf σ := orderOf_pos σ
  haveI : NeZero (orderOf σ) := ⟨hm.ne'⟩
  have hu : IsUnit (c : ZMod (orderOf σ)) := by
    rw [← ZMod.coe_unitOfCoprime c hc]
    exact Units.isUnit _
  have key := eq_zero_of_large_prime_dvd (r σ - r (σ ^ c)) fun B => by
    obtain ⟨p, hpB, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (B + N0)
    refine ⟨p, by omega, hp, ?_⟩
    have hpow : σ ^ p = σ ^ c := pow_eq_pow_iff_modEq.2 ((ZMod.natCast_eq_natCast_iff _ _ _).1 hpc)
    have := h1 σ p hp (by omega)
    rw [hpow] at this
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
  omega

theorem sum_zpowers_eq_sum_range {R : Type*} [AddCommMonoid R] [Fintype G] (g : G → R) (τ : G) :
    ∑ h : Subgroup.zpowers τ, g h = ∑ c ∈ Finset.range (orderOf τ), g (τ ^ c) := by
  rw [← Fin.sum_univ_eq_sum_range (fun c => g (τ ^ c))]
  exact (Fintype.sum_equiv (finEquivZPowers (isOfFinOrder_of_finite τ)) _ _
    (fun c => by rw [finEquivZPowers_apply])).symm

end Gen

section Ass

end Ass

end RamanujanPetersson.GOS

end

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

theorem toMatrix_pow_end {M : Type*} [AddCommGroup M] [Module (ZMod l) M] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι (ZMod l) M) (f : M →ₗ[ZMod l] M) (n : ℕ) :
    LinearMap.toMatrix b b (f ^ n) = (LinearMap.toMatrix b b f) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, LinearMap.toMatrix_id]
  | succ n ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]

end Fer

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Pos =====
section

/-!
# S4-GOS-B, part Pos: subgroup sums of the character from an integer recurrence of the counts (O6a)

* `neg_sum_ite_pos`: `-Σ_{j>0} B_j (c E_j) = B_0 (c E_0)` when `Σ_j B_j E_j = 0`.
* `isUnit_intCast_of_not_dvd`: `l ∤ b ⇒ b` is a unit in `ℤ/l^n`.
* **`sum_chiPC_eq_of_rec`**: for a subgroup `H' ≤ Gf`, if `Σ_{h ∈ H'} ptSeq h m = |H'| ê m` for `m > 0` and an integer
  recurrence `Σ_j b_j ê (k + j) = 0` (all `k`) has `l ∤ b_0`, then `Σ_{h ∈ H'} chi^{l,n}(h) = |H'| ê 0` in `ℤ/l^n`
  (periodicity + `mul_zero_eq_of_periodic` at index `0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open GalCover CurveCoh Representation Lefschetz

theorem neg_sum_ite_pos {R : Type*} [CommRing R] {D : ℕ} (B E : Fin (D + 1) → R) (c : R)
    (h : ∑ j, B j * E j = 0) :
    -∑ j : Fin (D + 1), (if (0 : Fin (D + 1)) < j then B j * (c * E j) else 0) = B 0 * (c * E 0) := by
  rw [Fin.sum_univ_succ] at h ⊢
  have hs : ∑ i : Fin D, (if (0 : Fin (D + 1)) < i.succ then B i.succ * (c * E i.succ) else 0) =
      c * ∑ i : Fin D, B i.succ * E i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [if_pos (Fin.succ_pos i)]; ring
  rw [hs, if_neg (lt_irrefl _)]
  linear_combination (-c) * h

theorem isUnit_intCast_of_not_dvd {l : ℕ} (hl : l.Prime) (n : ℕ) {b : ℤ} (hb : ¬ (l : ℤ) ∣ b) :
    IsUnit (b : ZMod (l ^ n)) := by
  have hc : IsCoprime b (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime b.natAbs l := (Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl).2
      (fun hd => hb (Int.natCast_dvd.2 hd)))
    exact this
  obtain ⟨u, v, huv⟩ := hc.pow_right (n := n)
  refine isUnit_iff_exists_inv.2 ⟨(u : ZMod (l ^ n)), ?_⟩
  have h1 := congrArg (Int.cast : ℤ → ZMod (l ^ n)) huv
  push_cast at h1
  rw [show ((l : ZMod (l ^ n)) ^ n) = ((l ^ n : ℕ) : ZMod (l ^ n)) by push_cast; rfl, ZMod.natCast_self,
    mul_zero, add_zero] at h1
  rw [mul_comm]
  exact h1

section Pos

end Pos

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_C_C0 =====
section

/-!
# S4-GOS-C, part C0: traces agree on two lifts of the same module

A *lift* of a `Λ`-module `Y` with `G`-action `σ` is a `G`-equivariant surjection `f : X → Y` with `ker f ⊆ t • X`
(`t` nilpotent). **`trace_eq_of_lifts`**: if `X₁`, `X₂` are free finite lifts and `X₁` is projective (Higman), then
`Tr(ρ₁ g) = Tr(ρ₂ g)` for every `g`: an equivariant lift `X₁ → X₂` of the identity of `Y` is bijective, since it is
invertible up to endomorphisms with range in `t • X` (nilpotent).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

section Nil

variable {Λ : Type*} [CommRing Λ] {X : Type*} [AddCommGroup X] [Module Λ X]

theorem pow_apply_mem_smul {t : Λ} {T : Module.End Λ X} (hT : ∀ x, ∃ y, T x = t • y) :
    ∀ (n : ℕ) (x : X), ∃ y, (T ^ n) x = t ^ n • y := by
  intro n
  induction n with
  | zero => intro x; exact ⟨x, by simp⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := hT y
    refine ⟨z, ?_⟩
    rw [pow_succ' T n, Module.End.mul_apply, hy, map_smul, hz, smul_smul, pow_succ t n]

theorem isNilpotent_of_range_smul {t : Λ} {N : ℕ} (ht : t ^ N = 0) {T : Module.End Λ X}
    (hT : ∀ x, ∃ y, T x = t • y) : IsNilpotent T := by
  refine ⟨N, LinearMap.ext fun x => ?_⟩
  obtain ⟨y, hy⟩ := pow_apply_mem_smul hT N x
  rw [hy, ht, zero_smul, LinearMap.zero_apply]

end Nil

end RamanujanPetersson.GOS

end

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

/-- `G` acts on `G × ι` by left multiplication on the first factor. -/
abbrev leftAct (G : Type*) [Group G] (ι : Type*) : MulAction G (G × ι) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1) rfl

attribute [local instance] leftAct

theorem leftAct_smul {G : Type*} [Group G] {ι : Type*} (g : G) (p : G × ι) : g • p = (g * p.1, p.2) := rfl

theorem leftAct_free {G : Type*} [Group G] {ι : Type*} (g : G) (p : G × ι) (h : g • p = p) : g = 1 := by
  rw [leftAct_smul] at h
  exact mul_eq_right.mp (congrArg Prod.fst h)

/-- The permutation representation on `X → M`. -/
def permRepM (Λ G : Type*) [CommRing Λ] [Group G] (X : Type*) [MulAction G X] (M : Type*) [AddCommGroup M]
    [Module Λ M] : Representation Λ G (X → M) where
  toFun g := LinearMap.funLeft Λ M (fun x => g⁻¹ • x)
  map_one' := LinearMap.ext fun f => funext fun x => by
    simp only [inv_one, one_smul, LinearMap.funLeft_apply, Module.End.one_apply]
  map_mul' g h := LinearMap.ext fun f => funext fun x => by
    simp only [Module.End.mul_apply, LinearMap.funLeft_apply, mul_inv_rev, mul_smul]

theorem permRepM_apply {Λ G : Type*} [CommRing Λ] [Group G] {X : Type*} [MulAction G X] {M : Type*}
    [AddCommGroup M] [Module Λ M] (g : G) (f : X → M) (x : X) : permRepM Λ G X M g f x = f (g⁻¹ • x) := rfl

section Red

variable {Λ Λ' : Type*} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ']

/-- Coefficientwise reduction `(X → Λ) → (X → Λ')`. -/
def red (X : Type*) : (X → Λ) →ₗ[Λ] (X → Λ') := LinearMap.compLeft (Algebra.linearMap Λ Λ') X

theorem red_apply (X : Type*) (f : X → Λ) (x : X) : red (Λ' := Λ') X f x = algebraMap Λ Λ' (f x) := rfl

theorem red_surjective (hsurj : Function.Surjective (algebraMap Λ Λ')) (X : Type*) :
    Function.Surjective (red (Λ := Λ) (Λ' := Λ') X) :=
  fun f => ⟨fun x => (hsurj (f x)).choose, funext fun x => (hsurj (f x)).choose_spec⟩

end Red

section PMap

variable {Λ' : Type*} [CommRing Λ'] {G : Type*} [Group G] [Fintype G] {Y' : Type*} [AddCommGroup Y']
  [Module Λ' Y'] {ι : Type*} [Fintype ι]

/-- `f ↦ ∑ f (h, i) • σ' h (b i)`. -/
def pMap (σ' : Representation Λ' G Y') (b : ι → Y') : (G × ι → Λ') →ₗ[Λ'] Y' :=
  Fintype.linearCombination Λ' (fun x : G × ι => σ' x.1 (b x.2))

theorem pMap_surjective (σ' : Representation Λ' G Y') (b : Module.Basis ι Λ' Y') :
    Function.Surjective (pMap σ' b) := by
  classical
  intro y
  refine ⟨fun x => if x.1 = 1 then b.repr y x.2 else 0, ?_⟩
  rw [pMap, Fintype.linearCombination_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : G)]
  · simp only [if_true, map_one, Module.End.one_apply]
    exact b.sum_repr y
  · intro h _ hh
    simp only [hh, if_false, zero_smul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end PMap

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

attribute [local instance] leftAct

section Int

variable {Λ Λ' : Type*} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {X : Type*}

theorem int_one : red (Λ' := Λ') X ∘ₗ (1 : Module.End Λ (X → Λ)) = (1 : Module.End Λ (X → Λ')) ∘ₗ red X :=
  LinearMap.ext fun _ => rfl

theorem int_mul {a b : Module.End Λ (X → Λ)} {a' b' : Module.End Λ (X → Λ')}
    (ha : red X ∘ₗ a = a' ∘ₗ red X) (hb : red X ∘ₗ b = b' ∘ₗ red X) :
    red X ∘ₗ (a * b) = (a' * b') ∘ₗ red X := LinearMap.ext fun f => by
  have h1 := LinearMap.congr_fun ha (b f)
  have h2 := LinearMap.congr_fun hb f
  simp only [LinearMap.comp_apply, Module.End.mul_apply] at h1 h2 ⊢
  rw [h1, h2]

theorem int_sub {a b : Module.End Λ (X → Λ)} {a' b' : Module.End Λ (X → Λ')}
    (ha : red X ∘ₗ a = a' ∘ₗ red X) (hb : red X ∘ₗ b = b' ∘ₗ red X) :
    red X ∘ₗ (a - b) = (a' - b') ∘ₗ red X := LinearMap.ext fun f => by
  have h1 := LinearMap.congr_fun ha f
  have h2 := LinearMap.congr_fun hb f
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at h1 h2 ⊢
  rw [h1, h2]

end Int

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_LIFTc =====
section

/-!
# S4-GOS-C, part LIFTc: projective modules lift

**`exists_proj_lift`**: for `Λ → Λ'` onto with kernel `t Λ`, `t ^ N = 0`, `Λ` local, every projective (Higman)
representation `σ'` on a free finite `Λ'`-module `Y'` has a *lift*: a free finite `Λ`-module `X` with a projective
representation `ρ` and an equivariant `Λ`-linear surjection `f : X → Y'` with `ker f ⊆ t • X`
(`X` = range of the lifted idempotent of `exists_idem_lift`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

attribute [local instance] leftAct

/-- The representation on the range of an endomorphism commuting with `ρ`. -/
def rangeRep {R : Type*} [CommRing R] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (e : Module.End R V) (he : ∀ g, Commute e (ρ g)) :
    Representation R G (LinearMap.range e) where
  toFun g := (ρ g).restrict (p := LinearMap.range e) (q := LinearMap.range e) (fun x hx => by
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨ρ g y, LinearMap.congr_fun (he g).eq y⟩)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [Module.End.mul_apply]

theorem rangeRep_coe {R : Type*} [CommRing R] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (e : Module.End R V) (he : ∀ g, Commute e (ρ g)) (g : G)
    (x : LinearMap.range e) : ((rangeRep ρ e he g x : LinearMap.range e) : V) = ρ g x := rfl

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

section Gen

end Gen

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {G : Type} [Group G]
  {M : Type} [AddCommGroup M] [Module Λ' M] [Module Λ M] [IsScalarTower Λ Λ' M]

/-- A `Λ'`-representation viewed as a `Λ`-representation. -/
def resRep (τ : Representation Λ' G M) : Representation Λ G M where
  toFun g := (τ g).restrictScalars Λ
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [Module.End.mul_apply]

theorem resRep_apply (τ : Representation Λ' G M) (g : G) (x : M) : resRep (Λ := Λ) τ g x = τ g x := rfl

/-- **The Brauer trace function** of `τ` at level `Λ`. -/
def IsBeta (t : Λ) (l : ℕ) (τ : Representation Λ' G M) (β : G → Λ) : Prop :=
  ∀ g : G, (l ∣ orderOf g → β g = 0) ∧ (¬ l ∣ orderOf g → ∀ (X : Type) [AddCommGroup X] [Module Λ X]
    [Module.Free Λ X] [Module.Finite Λ X] (ρ : Representation Λ (Subgroup.zpowers g) X) (f : X →ₗ[Λ] M),
    Function.Surjective f → (∀ x, f x = 0 → ∃ y, x = t • y) → (∀ c x, f (ρ c x) = τ c (f x)) →
    LinearMap.trace Λ X (ρ ⟨g, Subgroup.mem_zpowers g⟩) = β g)

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_HSR =====
section

/-!
# S4-GOS-C, part HSR: the sum of the character of a projective module

For a projective (Higman) representation `ρ` of a finite group on a free finite module over a local ring,
the coinvariants are free finite (`coinv_free_finite_of_proj`, a retract via `[x] ↦ ∑_h E (ρ h x)`) and
**`sum_trace_eq_card_mul_finrank`**: `∑_g Tr(ρ g) = |G| · rank X_G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open Representation

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] [Fintype G]
  {X : Type*} [AddCommGroup X] [Module Λ X]

/-- The section `X_G → X`, `[x] ↦ ∑_h E (ρ h x)`, of a Higman element. -/
def coinvSecE (ρ : Representation Λ G X) (E : X →ₗ[Λ] X) : Coinvariants ρ →ₗ[Λ] X :=
  Coinvariants.lift ρ (∑ h : G, E ∘ₗ ρ h) (fun g => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => by simp [map_mul, Module.End.mul_apply]))

theorem coinvSecE_mk (ρ : Representation Λ G X) (E : X →ₗ[Λ] X) (x : X) :
    coinvSecE ρ E (Coinvariants.mk ρ x) = ∑ h : G, E (ρ h x) := by
  rw [coinvSecE, Coinvariants.lift_mk, LinearMap.sum_apply]
  rfl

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

open Representation

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {G : Type} [Group G]
  {X Y' : Type} [AddCommGroup X] [Module Λ X] [AddCommGroup Y'] [Module Λ' Y'] [Module Λ Y']
  [IsScalarTower Λ Λ' Y']

/-- Every element of `Coinvariants.ker σ'` is the image of an element of `Coinvariants.ker ρ`. -/
theorem exists_ker_lift (hsurj : Function.Surjective (algebraMap Λ Λ')) {ρ : Representation Λ G X}
    {σ' : Representation Λ' G Y'} {f : X →ₗ[Λ] Y'} (hf : Function.Surjective f)
    (hfρ : ∀ g x, f (ρ g x) = σ' g (f x)) {v : Y'} (hv : v ∈ Coinvariants.ker σ') :
    ∃ x ∈ Coinvariants.ker ρ, f x = v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨g, y⟩, rfl⟩ := hv
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨ρ g x - x, Coinvariants.sub_mem_ker g x, by rw [map_sub, hfρ]⟩
  | zero => exact ⟨0, zero_mem _, map_zero f⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨x + y, add_mem hx hy, map_add f x y⟩
  | smul c a _ ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := hsurj c
    exact ⟨r • x, Submodule.smul_mem _ r hx, by rw [map_smul, algebraMap_smul]⟩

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

/-- `1 ⊗ₜ q = 0` in `Λ' ⊗[Λ] Q` forces `q ∈ t • Q` when `Λ → Λ'` is onto with kernel `t Λ`. -/
theorem ker_one_tmul (hsurj : Function.Surjective (algebraMap Λ Λ')) {t : Λ}
    (hker : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s)
    {Q : Type} [AddCommGroup Q] [Module Λ Q] (q : Q) (h : (1 : Λ') ⊗ₜ[Λ] q = 0) : ∃ y, q = t • y := by
  let I : Ideal Λ := RingHom.ker (Algebra.ofId Λ Λ')
  let e : (Λ ⧸ I) ≃ₐ[Λ] Λ' := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId Λ Λ') hsurj
  have h1 : (1 : Λ ⧸ I) ⊗ₜ[Λ] q = 0 := by
    have h' := congrArg (LinearMap.rTensor Q e.symm.toLinearMap) h
    rwa [LinearMap.rTensor_tmul, map_zero, AlgEquiv.toLinearMap_apply, map_one] at h'
  have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul Q I) h1
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at h2
  have h3 : q ∈ I • (⊤ : Submodule Λ Q) := (Submodule.Quotient.mk_eq_zero _).mp h2
  refine Submodule.smul_induction_on (p := fun x => ∃ y, x = t • y) h3 (fun r hr n _ => ?_)
    (fun a b ha hb => ?_)
  · obtain ⟨s, rfl⟩ := hker r (RingHom.mem_ker.mp hr)
    exact ⟨s • n, mul_smul _ _ _⟩
  · obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', (smul_add _ _ _).symm⟩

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

open MonoidAlgebra

section Ring

/-- Idempotents congruent modulo a central nilpotent element are conjugate. -/
theorem exists_unit_conj_of_idem {R : Type*} [Ring R] {e ε z w : R} (he : IsIdempotentElem e)
    (hε : IsIdempotentElem ε) (hz : IsNilpotent z) (hzc : ∀ r : R, Commute z r) (hk : e - ε = w * z) :
    ∃ u : Rˣ, (u : R) * ε = e * (u : R) := by
  set u0 : R := e * ε + (1 - e) * (1 - ε) with hu0
  have hu1 : u0 = 1 + (w * (ε + ε - 1)) * z := by
    have h1 : u0 = 1 + (e - ε) * (ε + ε - 1) := by
      have key : e * ε + (1 - e) * (1 - ε) =
          1 + (e - ε) * (ε + ε - 1) + (ε * ε - ε) + (ε * ε - ε) := by noncomm_ring
      rw [hu0, key, hε.eq, sub_self, add_zero, add_zero]
    rw [h1, hk, mul_assoc w z, (hzc (ε + ε - 1)).eq, ← mul_assoc w]
  have hnil : IsNilpotent ((w * (ε + ε - 1)) * z) := by
    obtain ⟨n, hn⟩ := hz
    refine ⟨n, ?_⟩
    rw [(hzc (w * (ε + ε - 1))).symm.mul_pow, hn, mul_zero]
  have hunit : IsUnit u0 := by rw [hu1]; exact hnil.isUnit_one_add
  refine ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec, hu0]
  have h1 : ε * ε = ε := hε
  have h2 : e * e = e := he
  calc (e * ε + (1 - e) * (1 - ε)) * ε = e * (ε * ε) + (1 - e) * (ε - ε * ε) := by noncomm_ring
    _ = e * ε := by rw [h1, sub_self, mul_zero, add_zero]
    _ = e * e * ε + (e - e * e) * (1 - ε) := by rw [h2, sub_self, zero_mul, add_zero]
    _ = e * (e * ε + (1 - e) * (1 - ε)) := by noncomm_ring

theorem isNilpotent_sub_one_of_pow {R : Type*} [Ring R] {l a N : ℕ} (hl : l.Prime)
    (hN : ((l ^ N : ℕ) : R) = 0) {s : R} (hs : s ^ (l ^ a) = 1) : IsNilpotent (s - 1) := by
  have hcomm : Commute s (-1) := Commute.neg_one_right s
  obtain ⟨r, hr⟩ := hcomm.exists_add_pow_prime_pow_eq hl a
  have hw : ∃ w : R, (s - 1) ^ (l ^ a) = (l : R) * w := by
    rw [sub_eq_add_neg, hr, hs]
    rcases Nat.even_or_odd (l ^ a) with h | h
    · rw [h.neg_one_pow]
      have h3 : l = 2 := hl.even_iff.mp (Nat.even_pow.mp h).1
      refine ⟨1 + s * (-1) * r, ?_⟩
      rw [mul_add, mul_one, h3, Nat.cast_ofNat, one_add_one_eq_two]
      simp only [mul_assoc]
    · rw [h.neg_one_pow, add_neg_cancel, zero_add]
      exact ⟨s * (-1) * r, by simp only [mul_assoc]⟩
  obtain ⟨w, hw⟩ := hw
  refine ⟨l ^ a * N, ?_⟩
  rw [pow_mul, hw, (Nat.cast_commute l w).mul_pow, ← Nat.cast_pow, hN, zero_mul]

end Ring

section Alg

variable {Λ : Type*} [CommRing Λ] {Y : Type*} [AddCommGroup Y] [Module Λ Y] [Module.Free Λ Y]
  [Module.Finite Λ Y] {C : Type*} [Group C] [Fintype C]

/-- The trace functional `τ_c(x) = Tr(x_c)` on `End(Y)[C]`. -/
def tauC (c : C) (x : MonoidAlgebra (Module.End Λ Y) C) : Λ := LinearMap.trace Λ Y (x.coeff c)

theorem coeff_mul_fintype (x y : MonoidAlgebra (Module.End Λ Y) C) (c : C) :
    (x * y).coeff c = ∑ h : C, x.coeff h * y.coeff (h⁻¹ * c) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h
  simp

theorem tauC_mul_comm (hC : ∀ a b : C, a * b = b * a) (c : C) (x y : MonoidAlgebra (Module.End Λ Y) C) :
    tauC c (x * y) = tauC c (y * x) := by
  unfold tauC
  rw [coeff_mul_fintype, coeff_mul_fintype, map_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.mk (fun h => h⁻¹ * c) (fun h => c * h⁻¹) (fun h => by group)
    (fun h => by group)) _ _ (fun h => ?_)
  simp only [Equiv.coe_fn_mk]
  have hk : (h⁻¹ * c)⁻¹ * c = h := by rw [hC h⁻¹ c]; group
  rw [hk, LinearMap.trace_mul_comm]

theorem tauC_conj (hC : ∀ a b : C, a * b = b * a) (c : C) (u : (MonoidAlgebra (Module.End Λ Y) C)ˣ)
    (a : MonoidAlgebra (Module.End Λ Y) C) :
    tauC c ((u : MonoidAlgebra (Module.End Λ Y) C) * a * ((u⁻¹ : (MonoidAlgebra (Module.End Λ Y) C)ˣ) :
      MonoidAlgebra (Module.End Λ Y) C)) = tauC c a := by
  rw [mul_assoc, tauC_mul_comm hC, mul_assoc, Units.inv_mul, mul_one]

/-- The idempotent of `End(Y)[C]` attached to a Higman element. -/
def eRep (ρ : Representation Λ C Y) (E : Y →ₗ[Λ] Y) : MonoidAlgebra (Module.End Λ Y) C :=
  ∑ c : C, single c (E * ρ c⁻¹)

theorem eRep_coeff (ρ : Representation Λ C Y) (E : Y →ₗ[Λ] Y) (c : C) :
    (eRep ρ E).coeff c = E * ρ c⁻¹ := by
  classical
  unfold eRep
  rw [coeff_sum, Finset.sum_apply']
  simp [Finsupp.single_apply]

theorem single_commute (hC : ∀ a b : C, a * b = b * a) (b : C) (x : MonoidAlgebra (Module.End Λ Y) C) :
    Commute (single b (1 : Module.End Λ Y)) x := by
  unfold Commute SemiconjBy
  ext1
  ext1 c
  rw [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one, hC b⁻¹ c]

theorem natCast_eq_zero {n : ℕ} (hΛ : (n : Λ) = 0) : (n : MonoidAlgebra (Module.End Λ Y) C) = 0 := by
  rw [← map_natCast (algebraMap Λ (MonoidAlgebra (Module.End Λ Y) C)), hΛ, map_zero]

theorem isNilpotent_z {l a N : ℕ} (hl : l.Prime) (hΛ : ((l ^ N : ℕ) : Λ) = 0) {b : C}
    (hb : b ^ (l ^ a) = 1) : IsNilpotent (single b (1 : Module.End Λ Y) - 1) := by
  refine isNilpotent_sub_one_of_pow (a := a) hl (natCast_eq_zero hΛ) ?_
  rw [single_pow, hb, one_pow, ← one_def]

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

open MonoidAlgebra

section Alg

variable {Λ : Type*} [CommRing Λ] {Y : Type*} [AddCommGroup Y] [Module Λ Y] [Module.Free Λ Y]
  [Module.Finite Λ Y] {C : Type*} [Group C] [Fintype C]

theorem eq_sum_single (x : MonoidAlgebra (Module.End Λ Y) C) : x = ∑ c : C, single c (x.coeff c) := by
  conv_lhs => rw [← sum_coeff_single x]
  rw [Finsupp.sum_fintype]
  intro c
  simp

theorem exists_sub_mapDomain (φ : C →* C) {b : C} (hφ : ∀ x : C, ∃ j : ℕ, φ x = x * b ^ j)
    (x : MonoidAlgebra (Module.End Λ Y) C) :
    ∃ w, mapDomainRingHom (Module.End Λ Y) φ x - x = w * (single b (1 : Module.End Λ Y) - 1) := by
  choose j hj using hφ
  refine ⟨∑ c : C, single c (x.coeff c) * ∑ i ∈ Finset.range (j c), single b (1 : Module.End Λ Y) ^ i, ?_⟩
  conv_lhs => rw [eq_sum_single x]
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [mapDomainRingHom_apply, mapDomain_single, hj c, mul_assoc, geom_sum_mul, single_pow, one_pow,
    mul_sub, mul_one, single_mul_single, mul_one]

theorem tauC_map_eq_zero (φ : C →* C) (x : MonoidAlgebra (Module.End Λ Y) C) {c : C}
    (hc : c ∉ Set.range φ) : tauC c (mapDomainRingHom (Module.End Λ Y) φ x) = 0 := by
  unfold tauC
  rw [mapDomainRingHom_apply]
  unfold mapDomain
  rw [coeff_ofCoeff, Finsupp.mapDomain_of_notMem_range _ _ hc, map_zero]

end Alg

section Res

variable {Λ : Type*} [CommRing Λ] {Y : Type*} [AddCommGroup Y] [Module Λ Y] [Module.Free Λ Y]
  [Module.Finite Λ Y] {G : Type*} [Group G] [Fintype G]

/-- `(G ⧸ C) × C ≃ G`, `(q, c) ↦ q.out * c`. -/
def quotProdEquiv (C : Subgroup G) : (G ⧸ C) × C ≃ G where
  toFun p := p.1.out * p.2
  invFun g := ((g : G ⧸ C), ⟨(Quotient.out (g : G ⧸ C))⁻¹ * g,
    QuotientGroup.leftRel_apply.mp (@Quotient.exact' _ (QuotientGroup.leftRel C) _ _ <| Quotient.out_eq' _)⟩)
  left_inv p := by
    obtain ⟨q, c⟩ := p
    have h1 : ((q.out * c : G) : G ⧸ C) = q := by
      rw [QuotientGroup.mk_mul_of_mem _ c.2, QuotientGroup.out_eq']
    refine Prod.ext h1 (Subtype.ext ?_)
    dsimp only
    rw [h1, ← mul_assoc, inv_mul_cancel, one_mul]
  right_inv g := by simp

end Res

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

/-- `x ↦ x ^ t` on a group whose elements commute. -/
def powHom {C : Type*} [Group C] (hC : ∀ a b : C, a * b = b * a) (t : ℕ) : C →* C where
  toFun x := x ^ t
  map_one' := one_pow t
  map_mul' x y := (show Commute x y from hC x y).mul_pow t

theorem zpowers_comm {G : Type*} [Group G] (g : G) : ∀ a b : Subgroup.zpowers g, a * b = b * a := by
  rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
  exact Subtype.ext (zpow_mul_comm g i j)

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_GOSF =====
section

/-!
# S4-GOS-C, part GOSF: the abstract GOS combination and integrality

* `int_eq_of_forall_zmod`: integers congruent modulo every `l ^ n` (`l ≥ 2`) are equal;
* **`sum_Phi_mul_beta`**: if `Φ g = Σ_Q Σ_{j<J} [g ∈ W Q j] deg Q` for `g ≠ 1`, `Σ_g Φ g = |G| c`, `β 1 = d₀` and
  `Σ_{g ∈ W Q j} β g = |W Q j| d Q j`, then `Σ_g Φ g β g = |G| c d₀ - Σ_Q Σ_j deg Q |W Q j| (d₀ - d Q j)`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.GOS

open Finset

/-- Integers congruent modulo all powers `l ^ n` (`l ≥ 2`) are equal. -/
theorem int_eq_of_forall_zmod {l : ℕ} (hl : 2 ≤ l) {a b : ℤ}
    (h : ∀ n : ℕ, 0 < n → ((a : ZMod (l ^ n)) = (b : ZMod (l ^ n)))) : a = b := by
  by_contra hab
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  set n := (b - a).natAbs + 1 with hn
  have hd : ((l ^ n : ℕ) : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (l ^ n)).mp (h n (by omega))
  have hdvd : l ^ n ∣ (b - a).natAbs := by
    have h' := Int.natAbs_dvd_natAbs.mpr hd
    rwa [Int.natAbs_natCast] at h'
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
  have hlt : n < l ^ n := Nat.lt_pow_self (by omega)
  omega

variable {G : Type*} [Group G] [Fintype G] {Λ : Type*} [CommRing Λ] {S : Type*} [Fintype S]

/-- **The abstract GOS combination.** -/
theorem sum_Phi_mul_beta [DecidableEq G] (Φ : G → ℤ) (deg : S → ℤ) (J : ℕ) (W : S → ℕ → Finset G)
    (hΦ : ∀ g, g ≠ 1 → Φ g = ∑ Q, ∑ j ∈ range J, if g ∈ W Q j then deg Q else 0)
    (c : ℤ) (hsum : ∑ g, Φ g = Fintype.card G * c) (β : G → Λ) (d0 : ℤ) (hβ1 : β 1 = d0) (d : S → ℕ → ℤ)
    (hβW : ∀ Q, ∀ j ∈ range J, ∑ g ∈ W Q j, β g = ((W Q j).card : Λ) * d Q j) :
    ∑ g, (Φ g : Λ) * β g = ((Fintype.card G * c * d0 -
      ∑ Q, ∑ j ∈ range J, deg Q * (W Q j).card * (d0 - d Q j) : ℤ) : Λ) := by
  set Φ' : G → ℤ := fun g => ∑ Q, ∑ j ∈ range J, if g ∈ W Q j then deg Q else 0 with hΦ'
  have hind : ∀ Q j, ∑ g : G, (if g ∈ W Q j then deg Q else 0) = deg Q * (W Q j).card := by
    intro Q j
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hindΛ : ∀ Q j, ∑ g : G, (((if g ∈ W Q j then deg Q else 0 : ℤ) : Λ) * β g) =
      (deg Q : Λ) * ∑ g ∈ W Q j, β g := by
    intro Q j
    simp only [apply_ite (Int.cast : ℤ → Λ), Int.cast_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have hΦ'sum : ∑ g, Φ' g = ∑ Q, ∑ j ∈ range J, deg Q * (W Q j).card := by
    simp only [hΦ']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hind Q j
  have hΦ'β : ∑ g, (Φ' g : Λ) * β g = ∑ Q, ∑ j ∈ range J, (deg Q : Λ) * ((W Q j).card * d Q j) := by
    simp only [hΦ', Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hindΛ, hβW Q j hj]
  have e1 : ∑ g, (Φ g - Φ' g) = Φ 1 - Φ' 1 := Finset.sum_eq_single 1
    (fun g _ hg => by rw [hΦ g hg, sub_self]) (fun h => absurd (Finset.mem_univ _) h)
  have e2 : ∑ g, ((Φ g : Λ) - Φ' g) * β g = ((Φ 1 : Λ) - Φ' 1) * β 1 := Finset.sum_eq_single 1
    (fun g _ hg => by rw [hΦ g hg, sub_self, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at e1
  simp only [sub_mul, Finset.sum_sub_distrib] at e2
  have hsplit : ∑ g, (Φ g : Λ) * β g = ∑ g, (Φ' g : Λ) * β g + ((Φ 1 : Λ) - Φ' 1) * β 1 := by
    linear_combination e2
  have hΦ1 : Φ 1 - Φ' 1 = Fintype.card G * c - ∑ Q, ∑ j ∈ range J, deg Q * (W Q j).card := by
    rw [← e1, hsum, hΦ'sum]
  have hΦ1Λ : ((Φ 1 : Λ) - Φ' 1) = ((Fintype.card G * c - ∑ Q, ∑ j ∈ range J, deg Q * (W Q j).card : ℤ) : Λ) := by
    rw [← hΦ1]; push_cast; ring
  rw [hsplit, hΦ'β, hβ1, hΦ1Λ]
  have A : ∑ Q, ∑ j ∈ range J, (deg Q : Λ) * ((W Q j).card : Λ) * ((d0 : Λ) - d Q j) =
      (∑ Q, ∑ j ∈ range J, (deg Q : Λ) * (W Q j).card) * d0 -
        ∑ Q, ∑ j ∈ range J, (deg Q : Λ) * ((W Q j).card * d Q j) := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun j _ => by ring
  push_cast
  rw [A]
  ring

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

open GalCover CurveCoh Representation Lefschetz

section Transfer

variable {G Gf : Type*} [Group G] [Group Gf] [Fintype G] {Λ : Type*} [AddCommMonoid Λ]

theorem sum_finset_comp_map (e : G →* Gf) (he : Function.Injective e) (H : Subgroup G) [Fintype (H.map e)]
    (s : Finset G) (hs : ∀ g, g ∈ s ↔ g ∈ H) (f : Gf → Λ) :
    ∑ g ∈ s, f (e g) = ∑ h : H.map e, f h := by
  classical
  rw [Finset.sum_subtype s hs (fun g => f (e g))]
  exact Fintype.sum_equiv (H.equivMapOfInjective e he) _ _
    (fun x => congrArg f (Subgroup.coe_equivMapOfInjective_apply H e he x).symm)

theorem cast_natCast_mul_eq {Λ : Type*} [CommRing Λ] {A : ℕ} {X B : ℤ} (h : (A : Λ) * (X : Λ) = (B : Λ)) :
    (((A : ℤ) * X : ℤ) : Λ) = (B : Λ) := by
  rw [Int.cast_mul, Int.cast_natCast]
  exact h

end Transfer

section GOSI

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p]
variable {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf] [IsGalois (RatFunc Fq) Mf] {Gf : Type} [Group Gf] [Fintype Gf]

theorem finrank_coinvariants_bot {l : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod (l ^ 1)) M]
    (τ : Representation (ZMod (l ^ 1)) Gf M) :
    Module.finrank (ZMod (l ^ 1)) (Coinvariants (τ.comp (⊥ : Subgroup Gf).subtype)) =
      Module.finrank (ZMod (l ^ 1)) M := by
  have hker : Coinvariants.ker (τ.comp (⊥ : Subgroup Gf).subtype) = ⊥ := by
    rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
    rintro _ ⟨⟨g, x⟩, rfl⟩
    show τ (g : Gf) x - x = 0
    rw [Subgroup.mem_bot.mp g.2, map_one, Module.End.one_apply, sub_self]
  exact (Submodule.quotEquivOfEqBot _ hker).finrank_eq

end GOSI

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_C_EUL =====
section

/-!
# S4-GOS-C, part EUL: the Euler characteristic of the perfect complex is `h²_c - h¹_c`

`finrank_euler3`: for a complex `K⁰ → K¹ → K²` of finite-dimensional spaces with `d⁰` injective,
`dim K⁰ - dim K¹ + dim K² = dim H² - dim H¹`. With the term isomorphisms `pcIso0/1/2`, `H¹ = H¹_c` (`hc1Equiv`) and
`H² ≅ H²_c` (`h2Equiv_lisse`): **`chi_eq_h2c_sub_h1c`**: `Σ_i (-1)^i dim (PC i ⊗ M)_{Gf} = h²_c(M) - h¹_c(M)` over `ℤ/l`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open GalCover CurveCoh Representation Lefschetz

section Dim

variable {k : Type*} [Field k] {K0 K1 K2 : Type*} [AddCommGroup K0] [Module k K0] [AddCommGroup K1]
  [Module k K1] [AddCommGroup K2] [Module k K2] [FiniteDimensional k K0] [FiniteDimensional k K1]
  [FiniteDimensional k K2]

theorem alt_sum_three {b0 b1 b2 : ℕ} {c : ℤ} (f : ℕ → ℕ) (h0 : f 0 = b0) (h1 : f 1 = b1) (h2 : f 2 = b2)
    (hE : (b0 : ℤ) - b1 + b2 = c) : ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i * (f i : ℤ) = c := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, ← hE]
  ring

end Dim

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_C_GOSF2 =====
section

/-!
# S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`

`K = 𝔽_q(x)`, `M_f/K` the trivialising cover with group `G ≅ Gf`, `τ` a representation of `Gf` on a finite
`ℤ/l`-module `M` (`l ∤ q`). From `gos_int`, `χ = h²_c - h¹_c` (`chi_eq_h2c_sub_h1c`), `|I_Q| Sw_Q = Σ_j ...`
(`card_mul_swanQ`), the places over `∞` being conjugate (one place of `K` over `∞`) and
`Σ_Q deg Q |I_Q| = |G|` (`χ_c(𝔸¹) = 1`, `chiC_rat`):
**`gos_A1`**: `h²_c(M) - h¹_c(M) = dim M - Sw_{Q₀}(M)` for any place `Q₀ | ∞` of `M_f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.GOS

noncomputable section

open GalCover CurveCoh Representation Lefschetz

/-- The algebra closing `gos_A1`. -/
theorem gos_alg {X chi S : ℤ} {h2 h1 dM cG cGf : ℕ} {sw : ℚ} (hE : X = (h2 : ℤ) - h1)
    (hG : (cGf : ℤ) * X = (cG : ℤ) * chi * dM - S) (hchi : chi = 1) (hS : (S : ℚ) = sw * cG)
    (hc : cGf = cG) (hpos : 0 < cG) : ((h2 : ℚ) - h1) = dM - sw := by
  subst hchi hE
  rw [hc] at hG
  have hG' := congrArg (Int.cast : ℤ → ℚ) hG
  push_cast at hG'
  rw [hS] at hG'
  have hc0 : (cG : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  apply mul_left_cancel₀ hc0
  linear_combination hG'

section GOSF2

end GOSF2

end

end RamanujanPetersson.GOS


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

/-- The average `⅟|G| • Σ_g ρ(g)`. -/
def avgM : V →ₗ[k] V := ⅟(Fintype.card G : k) • ∑ g : G, ρ g

theorem avgM_apply (v : V) : avgM ρ v = ⅟(Fintype.card G : k) • ∑ g : G, ρ g v := by
  simp [avgM, LinearMap.sum_apply]

theorem avgM_comp (h : G) (v : V) : avgM ρ (ρ h v) = avgM ρ v := by
  rw [avgM_apply, avgM_apply]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [map_mul, Module.End.mul_apply]

theorem avgM_mem (v : V) : avgM ρ v ∈ invariants ρ := fun h => by
  rw [avgM_apply, map_smul, map_sum]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [map_mul, Module.End.mul_apply]

theorem avgM_inv (v : V) (hv : v ∈ invariants ρ) : avgM ρ v = v := by
  rw [avgM_apply]
  simp only [(mem_invariants ρ v).1 hv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]

theorem sub_avgM_mem (v : V) : v - avgM ρ v ∈ Coinvariants.ker ρ := by
  have h : v - avgM ρ v = ⅟(Fintype.card G : k) • ∑ g : G, -(ρ g v - v) := by
    have hv : ⅟(Fintype.card G : k) • ∑ _g : G, v = v := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]
    rw [avgM_apply, Finset.sum_congr rfl (fun g _ => neg_sub (ρ g v) v), Finset.sum_sub_distrib, smul_sub, hv]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
    Submodule.neg_mem _ (Coinvariants.sub_mem_ker g v))

end Avg

section H2

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] {Gf : Type} [Group Gf]
  {M : Type} [AddCommGroup M] [Module k M] (τ : Representation k Gf M) (π : G →* Gf) (Γ : Subgroup G)

theorem coinvKer_eq_of_geo (h : Γ.map π = ⊤) :
    Coinvariants.ker ((τ.comp π).comp Γ.subtype) = Coinvariants.ker τ := by
  apply le_antisymm
  · rw [Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, y⟩, rfl⟩
    exact Coinvariants.sub_mem_ker (π g) y
  · rw [Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, y⟩, rfl⟩
    have hg : g ∈ Γ.map π := h ▸ Subgroup.mem_top g
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
    exact Coinvariants.sub_mem_ker (ρ := (τ.comp π).comp Γ.subtype) ⟨γ, hγ⟩ y

end H2

end RamanujanPetersson.EtOrth

end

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

open CurveCoh

section Ring

end Ring

/-- A representation viewed over `ℤ`. -/
def toIntRep {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W] {H : Type} [Monoid H]
    (ρ : Representation k H W) : Representation ℤ H W where
  toFun g := (ρ g).toAddMonoidHom.toIntLinearMap
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

theorem toIntRep_apply {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W] {H : Type} [Monoid H]
    (ρ : Representation k H W) (g : H) (x : W) : toIntRep ρ g x = ρ g x := rfl

/-- A representation on an `l`-torsion group viewed over `ℤ/l`. -/
def toZModRep {n : ℕ} {W : Type} [AddCommGroup W] [Module (ZMod n) W] {H : Type} [Monoid H]
    (ρ : Representation ℤ H W) : Representation (ZMod n) H W where
  toFun g := (ρ g).toAddMonoidHom.toZModLinearMap n
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

section Dev

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Gf : Type} [Group Gf] (π : G →* Gf) (hπ : IsOpen (π.ker : Set G))

include hπ in
theorem isOpen_ker_comp {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
    (τ : Representation k Gf W) : IsOpen ((τ.comp π).ker : Set G) :=
  Subgroup.isOpen_mono (fun g (hg : π g = 1) => show τ (π g) = 1 by rw [hg, map_one]) hπ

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

open CurveCoh

noncomputable section

/-- `|B| = |A|·|C|` for a short exact sequence of additive groups. -/
theorem card_eq_mul_of_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (p : B →+ C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) : Nat.card B = Nat.card A * Nat.card C := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup p.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective p hp).toEquiv, mul_comm]
  congr 1
  rw [← Nat.card_range_of_injective hi]
  exact Nat.card_congr (Equiv.setCongr (Set.ext fun b =>
    (SetLike.mem_coe.trans AddMonoidHom.mem_ker).trans (hex b)))

section Ring

end Ring

section Pull

end Pull

end

end RamanujanPetersson.EtOrth


end

-- ===== S4.Def_RP_EtOrth_Fib =====
section

/-!
# S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S = A^1_K ×_K S` with the
compactification `A1.cptOver K gS`.
* `fibSec K gS s : A^1_K ⟶ A^1_S`, the fibre at a `K`-rational geometric point `s` (through `fibA1Iso`);
  `fibSec_fst : fibSec ≫ pr_1 = 𝟙`, `fibSec_snd : fibSec ≫ pr_2 = (_ ⟶ Spec Ω) ≫ s.pt`;
* **`isZero_rshriek_A1_of_fib`**: if `H^q_c(A^1_K, fibSec^* F) = 0` at every `K`-rational `s`, then `R^q pr_! F = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C2

section Sec

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) (s : GeomPt S)
  [IsIso (s.pt ≫ gS)]

/-- The fibre section `A^1_K ≅ (A^1_S)_s ⟶ A^1_S` at a `K`-rational geometric point `s`. -/
def fibSec : A1 K ⟶ pullback (A1.toSpecK K) gS :=
  (fibA1Iso K gS s).eX.inv ≫ cptιX (A1.cptOver K gS) s

theorem fibSec_fst : fibSec K gS s ≫ pullback.fst (A1.toSpecK K) gS = 𝟙 (A1 K) := by
  have h := fibBCIso_eX (A1.cpt K) gS s
  change (fibBCIso (A1.cpt K) gS s).eX.inv ≫ cptιX ((A1.cpt K).baseChange gS) s ≫
    pullback.fst (A1.toSpecK K) gS = 𝟙 (A1 K)
  rw [← h, Iso.inv_hom_id]

end Sec

section Van

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

omit [IsAlgClosed K] [IsNoetherianRing Λ] [Finite Λ] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
/-- `H^q_c` of the fibre at `s` vanishes if `H^q_c(A^1_K, fibSec^* F)` does. -/
theorem subsingleton_fib_of_sec (s : GeomPt S) [IsIso (s.pt ≫ gS)]
    (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (q : ℕ)
    (h : Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull (fibSec K gS s) Λ).obj F) q)) :
    Subsingleton ((fibCpt (A1.cptOver K gS) s).Hc Λ Set.univ
      ((pull (cptιX (A1.cptOver K gS) s) Λ).obj F) q) := by
  have e2 : (pull (fibA1Iso K gS s).eX.hom Λ).obj ((pull (fibSec K gS s) Λ).obj F) ≅
      (pull (cptιX (A1.cptOver K gS) s) Λ).obj F :=
    (pullCompIso Λ (fibA1Iso K gS s).eX.hom (fibSec K gS s)).symm.app F ≪≫
      (pullCongr Λ (by simp [fibSec])).app F
  exact ((hcIso Λ (fibCpt (A1.cptOver K gS) s) e2 q).symm.trans
    (hcTr (fibA1Iso K gS s) Λ ((pull (fibSec K gS s) Λ).obj F) q).symm).injective.subsingleton

end Van

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_Swap =====
section

/-!
# S4-EtOrth, part 9: the swap of a product of compactifications

For `c₁ : Cpt f₁`, `c₂ : Cpt f₂` over the same base, **`prodSwap c₁ c₂ : CptIso (c₁.prod c₂) (c₂.prod c₁)`** (all four
isomorphisms are `pullbackSymmetry` / `Iso.refl`), and with S4-EtPBC-C2 `hcTr`:
* **`hcSwap c₁ c₂ Λ F n : H^n_c(X₂ ×_B X₁, F) ≃+ H^n_c(X₁ ×_B X₂, swap^* F)`**;
* `subsingleton_hc_swap`: vanishing transports along the swap (generic, so the kernel checks it once).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2

universe u

variable {B X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ B} {f₂ : X₂ ⟶ B} (c₁ : Cpt f₁) (c₂ : Cpt f₂)

/-- **The swap of a product of compactifications**: `c₁ × c₂ ≅ c₂ × c₁` over `B`. -/
def prodSwap : CptIso (c₁.prod c₂) (c₂.prod c₁) where
  eX := pullbackSymmetry f₁ f₂
  eB := Iso.refl B
  eZ := pullbackSymmetry (c₁.i ≫ c₁.fbar) (c₂.i ≫ c₂.fbar)
  eP := pullbackSymmetry c₁.fbar c₂.fbar
  hj := by
    apply pullback.hom_ext <;>
      simp only [Cpt.prod, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  hi := by
    apply pullback.hom_ext <;>
      simp only [Cpt.prod, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  hf := by
    simp only [Cpt.prod, Iso.refl_hom, Category.comp_id, pullbackSymmetry_hom_comp_snd_assoc]
    exact pullback.condition.symm

end RamanujanPetersson.EtOrth

end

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C2 Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [Algebra Fq K]

theorem appTop_comp_apply {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_FovRel =====
section

/-!
# S4-EtOrth, part 8: FOV-REL in degrees `≤ 1`

`S` noetherian, locally of finite type over `K` (algebraically closed, `F_q ⊆ K`), `g h ∈ Γ(S, ⊤)`, `M` on `S` with
free closed stalks of positive finite rank, `K_S := L_psi(g + t·h) ⊗ pr^* M` on `A^1_S` (`fovSh`). Given
`LpsiLin` (COUNT, `N = 1`):
* **`fovRel_isZero`**: `R^q pr_! K_S = 0` for every `q ≠ 2` (`q ≤ 1`: fibrewise, `L_psi(a + T·b)` with `b ≠ 0` by
  `LpsiLin`, `b = 0` by `lpsiConst_hc`, then the projection formula; `q ≥ 3`: relative dimension one);
* **`fovRel_hc`**: hence `H^n_c(A^1 × S, K_S) = 0` for `n < 2` (one-row Leray, S4-EtLeray `hc_eq_zero_of_lt`), for any
  compactification `d` of `S` with noetherian `Z_d` of finite type over `K` (`good_prZ_A1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- PBC at the closed points of `Z_d` for `P^1 ×_K Z_d ⟶ Z_d` (any compactification `d` with noetherian
`Z_d` locally of finite type over `K`). -/
theorem good_prZ_A1 {Y : Scheme.{0}} {gY : Y ⟶ Spec (CommRingCat.of K)} (d : Cpt gY) [IsNoetherian d.Z]
    [LocallyOfFiniteType (d.i ≫ d.fbar)] (x : d.Z) (hx : IsClosed ({x} : Set d.Z)) :
    PBCGood Λ (prZ (A1.cpt K) d) (geomPtAt x) :=
  haveI := isIso_geomPtAt (d.i ≫ d.fbar) x hx
  good_cptOver K Λ p l hl m hΛ (d.i ≫ d.fbar) (geomPtAt x)

end RamanujanPetersson.EtOrth

end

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

end Gen

/-- `|H ⧸ K| ≤ |Y|` for a linear map `π : H → Y` with `ker π ≤ K` and `Y` finite. -/
theorem card_quot_le_of_ker_le {R H Y : Type} [Ring R] [AddCommGroup H] [Module R H] [AddCommGroup Y]
    [Module R Y] (π : H →ₗ[R] Y) (hY : Nat.card Y ≠ 0) {K : Submodule R H} (hK : LinearMap.ker π ≤ K) :
    Nat.card (H ⧸ K) ≤ Nat.card Y := by
  haveI := Nat.finite_of_card_ne_zero hY
  haveI : Finite (H ⧸ LinearMap.ker π) := Finite.of_equiv _ (LinearMap.quotKerEquivRange π).symm.toEquiv
  calc Nat.card (H ⧸ K) ≤ Nat.card (H ⧸ LinearMap.ker π) :=
        Nat.card_le_card_of_surjective _ (Submodule.factor_surjective hK)
    _ = Nat.card (LinearMap.range π) := Nat.card_congr (LinearMap.quotKerEquivRange π).toEquiv
    _ ≤ Nat.card Y := Nat.card_le_card_of_injective _ Subtype.val_injective

section Alg

open IsLocalRing TensorProduct

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

/-- `|W ⧸ 𝔪W| = |κ|^r` for `W` free of rank `r` over a local ring. -/
theorem card_quot_smul_top_of_basis {W : Type} [AddCommGroup W] [Module Λ W] {ι : Type} [Fintype ι]
    (b : Module.Basis ι Λ W) :
    Nat.card (W ⧸ (maximalIdeal Λ) • (⊤ : Submodule Λ W)) =
      Nat.card (ResidueField Λ) ^ Fintype.card ι := by
  let e := TensorProduct.quotTensorEquivQuotSMul W (maximalIdeal Λ)
  let b' := Algebra.TensorProduct.basis (ResidueField Λ) b
  calc Nat.card (W ⧸ (maximalIdeal Λ) • (⊤ : Submodule Λ W))
      = Nat.card (ResidueField Λ ⊗[Λ] W) := (Nat.card_congr e.toEquiv).symm
    _ = Nat.card (ResidueField Λ) ^ Fintype.card ι := by
      rw [Nat.card_congr b'.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]

/-- **Counting criterion for freeness**: a module `H` over a finite local ring with `|H| = |Λ|^d` and
`|H ⧸ 𝔪H| ≤ |κ|^d` is free of rank `d`. -/
theorem nonempty_basis_of_card [Finite Λ] {H : Type} [AddCommGroup H] [Module Λ H] (d : ℕ)
    (hH : Nat.card H = Nat.card Λ ^ d)
    (hQ : Nat.card (H ⧸ (maximalIdeal Λ) • (⊤ : Submodule Λ H)) ≤ Nat.card (ResidueField Λ) ^ d) :
    Nonempty (Module.Basis (Fin d) Λ H) := by
  classical
  haveI : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact pow_ne_zero _ Nat.card_pos.ne')
  haveI : Module.Finite Λ H := Module.Finite.of_finite
  haveI : Finite (ResidueField Λ) := Finite.of_surjective _ (residue_surjective (R := Λ))
  let e := TensorProduct.quotTensorEquivQuotSMul H (maximalIdeal Λ)
  have hcard : Nat.card (ResidueField Λ ⊗[Λ] H) =
      Nat.card (ResidueField Λ) ^ Module.finrank (ResidueField Λ) (ResidueField Λ ⊗[Λ] H) :=
    Module.natCard_eq_pow_finrank
  have hk1 : 1 < Nat.card (ResidueField Λ) := Finite.one_lt_card
  have hd' : Module.finrank (ResidueField Λ) (ResidueField Λ ⊗[Λ] H) ≤ d := by
    refine (pow_le_pow_iff_right₀ hk1).1 ?_
    rw [← hcard]
    exact (Nat.card_congr e.toEquiv).trans_le hQ
  let b := Module.finBasisOfFinrankEq (ResidueField Λ) (ResidueField Λ ⊗[Λ] H) rfl
  have hlift : ∀ i, ∃ v : H, (1 : ResidueField Λ) ⊗ₜ[Λ] v = b i := by
    intro i
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (e (b i))
    exact ⟨v, e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ v).trans hv)⟩
  choose v hv using hlift
  have hsurj : Function.Surjective (Fintype.linearCombination Λ v) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_eq_top_of_tmul_eq_basis v b hv
  have hle : Nat.card (Fin (Module.finrank (ResidueField Λ) (ResidueField Λ ⊗[Λ] H)) → Λ) ≤ Nat.card H := by
    rw [Nat.card_fun, Nat.card_fin, hH]
    exact Nat.pow_le_pow_right Nat.card_pos hd'
  have hbij := hsurj.bijective_of_nat_card_le hle
  have hdd : Module.finrank (ResidueField Λ) (ResidueField Λ ⊗[Λ] H) = d := by
    have h1 := Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [Nat.card_fun, Nat.card_fin, hH] at h1
    exact Nat.pow_right_injective (Finite.one_lt_card (α := Λ)) h1
  exact ⟨(Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ hbij).symm).reindex (finCongr hdd)⟩

end Alg

end

end RamanujanPetersson.EtOrth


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

/-- The ambient conjugation `(c, b) ↦ (c, (ρ γ_s b_s - c γ_s)_s)`. -/
def ambConj : ((Γ → M) × (S → M)) ≃ₗ[k] ((Γ → M) × (S → M)) where
  toFun p := (p.1, fun s => ρ (γ s) (p.2 s) - p.1 (γ s))
  invFun p := (p.1, fun s => ρ ((γ s)⁻¹ : Γ) (p.2 s + p.1 (γ s)))
  map_add' p q := by
    refine Prod.ext rfl (funext fun s => ?_)
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add]
    abel
  map_smul' a p := by
    refine Prod.ext rfl (funext fun s => ?_)
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply]
  left_inv p := by
    refine Prod.ext rfl (funext fun s => ?_)
    show ρ ((γ s)⁻¹ : Γ) (ρ (γ s) (p.2 s) - p.1 (γ s) + p.1 (γ s)) = p.2 s
    rw [sub_add_cancel, ← Module.End.mul_apply, ← map_mul]
    simp
  right_inv p := by
    refine Prod.ext rfl (funext fun s => ?_)
    show ρ (γ s) (ρ ((γ s)⁻¹ : Γ) (p.2 s + p.1 (γ s))) - p.1 (γ s) = p.2 s
    rw [← Module.End.mul_apply, ← map_mul]
    simp

theorem ambConj_fst (p : (Γ → M) × (S → M)) : (ambConj ρ Γ γ p).1 = p.1 := rfl

theorem ambConj_snd (p : (Γ → M) × (S → M)) (s : S) :
    (ambConj ρ Γ γ p).2 s = ρ (γ s) (p.2 s) - p.1 (γ s) := rfl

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

variable {S S' : Type} (σ : S' ≃ S)

variable (k M) in
/-- The ambient transport of relative cochains `(c, b) ↦ (c ∘ e⁻¹, b ∘ σ⁻¹)`. -/
def ambTr : ((Γ' → M) × (S' → M)) ≃ₗ[k] ((Γ → M) × (S → M)) :=
  (LinearEquiv.funCongrLeft k M e.symm.toMulEquiv.toEquiv).prodCongr
    (LinearEquiv.funCongrLeft k M σ.symm)

theorem ambTr_fst (p : (Γ' → M) × (S' → M)) (g : Γ) : (ambTr k M e σ p).1 g = p.1 (e.symm g) := rfl

theorem ambTr_snd (p : (Γ' → M) × (S' → M)) (s : S) : (ambTr k M e σ p).2 s = p.2 (σ.symm s) := rfl

include he in
theorem ambTr_mem_Z1 (c : Γ' → M) :
    (fun g => c (e.symm g)) ∈ Z1 ρ Γ ↔ c ∈ Z1 (ρ.comp φ) Γ' := by
  rw [mem_Z1, mem_Z1]
  refine and_congr ⟨fun h => ?_, fun h => h.comp_continuous e.symm.continuous⟩ ⟨fun h g g' => ?_, fun h g g' => ?_⟩
  · have h2 : IsLocallyConstant ((fun g => c (e.symm g)) ∘ e) := h.comp_continuous e.continuous
    have h3 : ((fun g => c (e.symm g)) ∘ e) = c := funext fun x => congrArg c (e.symm_apply_apply x)
    rwa [h3] at h2
  · have h1 := h (e g) (e g')
    rw [← map_mul, ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply,
      ContinuousMulEquiv.symm_apply_apply, he] at h1
    exact h1
  · rw [map_mul]
    have h1 := h (e.symm g) (e.symm g')
    rw [MonoidHom.comp_apply, ← he, ContinuousMulEquiv.apply_symm_apply] at h1
    exact h1

end Tr

end RamanujanPetersson.EtPi1Geo

end


end


