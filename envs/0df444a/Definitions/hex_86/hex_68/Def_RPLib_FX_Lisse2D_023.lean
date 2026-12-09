-- Prove2me | Definitions.hex_86.hex_68.Def_RPLib_FX_Lisse2D_023
-- name    : RPLib_FX_Lisse2D_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:01:25.322357+00:00
-- url     : https://prove2.me/theorems/8668eb42-3f96-5a02-a8ab-b32373d16fd2
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 023
-- statement:
--   File 023 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GalCover`: S4-GalCover draft v1: Galois etale covers and Frobenius (S4_DESIGN section 1)
--   * `S4.Def_RP_CurveCoh_Pair`: S4-CurveCoh, part 1: cohomology of a pair `(Γ, {I_s})` in the `π₁` model (generic algebra)
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
--   * `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
--   * `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
--   * `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
--   * `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
--   * `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
--   * `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
--   * `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
--   * `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_DegPoly_Data`: Degree polynomiality, part 2: (D2) in `DegreeData` form (unit S4-DegPoly, L37)
--   * `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
--   * `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
--   * `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
--   * `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
--   * `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
--   * `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
--   * `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
--   * `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
--   * `S4.Def_RP_IntersectB_Fam1`: S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)
--   * `S4.Def_RP_IntersectB_Pen6`: S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)
--   * `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
--   * `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Zero`: S4-ThetaCube, T8z: the input `hzero` of DegPoly for the theta divisor
--   * `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
--   * `S4.Def_RP_ThetaCube_Hook`: S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
--   * `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
--   * `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
--   * `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
--   * `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
--   * `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
--   * `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
--   * `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
--   * `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
--   * `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
--   * `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
--   * `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
--   * `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
--   * `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
--   * `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
--   * `S4.Def_RP_Swan_RepQ`: S4-Swan (K2), part 4: Swan conductor as an upper-numbering integral; quotient compatibility
--   * `S4.Def_RP_Cone_ResCard`: S4-PD (4), E4B part 3a: residue field cardinalities at a level
--   * `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
--   * `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
--   * `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
--   * `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
--   * `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
--   * `S4.Def_RP_Lefschetz_ConeMapG`: S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients
--   * `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
--   * `S4.Def_RP_Lefschetz_BlockCone1`: S4-Lefschetz, L3e1a: the block decomposition of the perfect complex
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--   * `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
--   * `S4.Def_RP_Lefschetz_ConeComp`: S4-Lefschetz, L3a: composition law for the cone Frobenius
--   * `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
--   * `S4.Def_RP_Lefschetz_ConeEuler`: S4-Lefschetz, L3e2a: Euler characteristic of the cone Frobenius
--   * `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
--   * `S4.Def_RP_Lefschetz_BlockPt`: S4-Lefschetz, L3f2b: one fixed block counts the points of its cover
--   * `S4.Def_RP_Lefschetz_Pow`: S4-Lefschetz L0: the Lefschetz trace formula for the powers of the Frobenius
--   * `S4.Def_RP_GOS_B_Shf`: S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)
--   * `S4.Def_RP_GOS_B_Lvl`: S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)
--   * `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_17.Def_RPLib_FX_Lisse2D_021
import Definitions.hex_ff.hex_a3.Def_RPLib_FX_Lisse2D_022

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 023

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
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S3.ExpSum`: Exponential polynomials: uniqueness, growth and sign lemmas
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_CoreA_Rank`: S4-CoreA part Rank: helpers for the main assembly
* `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
* `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
* `S4.Def_RP_CP4a_Les`: S4-CP4a, part d2: traces along `0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0` (constant coefficients)
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacChunkA_Trans`: Group chunk A1 (unit S4-JacChunkA): translations of a strict group chunk
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_JacChunkA_Germ`: Group chunk A2, part 2 (unit S4-JacChunkA): the germ group and the translation subgroup
* `S4.Def_RP_JacChunkA_Dom`: Group chunk A3 (unit S4-JacChunkA): maximal domains, iso domains and the cocycle
* `S4.Def_RP_JacChunkA_Glue`: Group chunk A4 (unit S4-JacChunkA): gluing copies of `X` from pointwise data
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
* `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacSymB_ChartDed`: S4-JacSymB, file F3: the chart rings are finitely generated; the singleton charts are Dedekind (L12)
* `S4.Def_RP_JacComplete_RfinSyn`: The Jacobian (unit S4-JacComplete), part `RfinSyn`: chart rings are finite rings of the chart synonyms
* `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_DegPoly_Data`: Degree polynomiality, part 2: (D2) in `DegreeData` form (unit S4-DegPoly, L37)
* `S4.Def_RP_JacDivisors_H`: S4-JacDivisors H (O11: Weil divisors on integral locally Noetherian schemes)
* `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `S4.Def_RP_IntersectA_Cons`: S4-IntersectA, file Cons: generic flatness of a finite morphism
* `S4.Def_RP_IntersectB_Aff`: S4-IntersectB, file Aff: affine charts for finite subschemes (L33, part 2)
* `S4.Def_RP_IntersectB_Gen`: S4-IntersectB, file Gen: the generator `u`, the multiplier `s`, the weak NZD criterion (L33, part 3b)
* `S4.Def_RP_JacDivisors_B`: S4-JacDivisors B (O3b, O5): change of rings and Serre's easy direction
* `S4.Def_RP_IntersectB_Pen1`: S4-IntersectB, O9 part 1: fibres of the pencil family over the affine line
* `S4.Def_RP_IntersectB_Pen2`: S4-IntersectB, O9 part 2: flatness of the pencil family at fibre points
* `S4.Def_RP_IntersectB_Fam1`: S4-IntersectB, file Fam1: flat neighbourhoods of finite fibres (O8, part 1)
* `S4.Def_RP_IntersectB_Pen6`: S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)
* `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
* `S4.Def_RP_IsogDegB_Der`: S4-IsogDegB, tangent vectors from the cotangent space (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanA`: S4-IsogDegB, the tangent space at the identity (lemma L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanB`: S4-IsogDegB, differentials on stalks and tangent vectors from stalk maps (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_TanC`: S4-IsogDegB, the group law on tangent vectors is addition (L27 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Zero`: S4-ThetaCube, T8z: the input `hzero` of DegPoly for the theta divisor
* `S4.Def_RP_ThetaCube_Val`: S4-ThetaCube, file Val (D-C1, part 1): values of rational functions at `K`-points
* `S4.Def_RP_ThetaCube_Hook`: S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_PerfectCx_Alg`: S4-PD (5), E2 set-up and E2(a): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ`-free
* `S4.Def_RP_PerfectCx_Tensor`: S4-PD (5), E2(c) part 1: the evaluation map `(E ⊗ M)_{Gf} → Z¹(Γ; M)`
* `S4.Def_RP_PerfectCx_TensorIso`: S4-PD (5), E2(c) part 2: `(E ⊗ M)_{Gf} ≃ Z¹(Γ; M)`
* `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
* `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
* `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
* `S4.Def_RP_PerfectCx_Frob`: S4-PD (5), E3: the Frobenius chain map on the cone complex
* `S4.Def_RP_PerfectCx_Proj`: S4-PD (5), E2(b): the cocycle module `E = Z¹(Γ; Λ[Gf])` is `Λ[Gf]`-projective
* `S4.Def_RP_PerfectCx_CxH`: S4-PD (5), E3: the cohomology of the cone complex
* `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
* `S4.Def_RP_Cone_E4SLoc`: S4-PD E4S, part 5a: local residue hypotheses from normalised generators
* `S4.Def_RP_PerfectCx_CoinvG`: S4-PD (4), E4 part 2: `(Λ[Gf]_Γ ⊗ M)_{Gf} ≃ M_Γ`
* `S4.Def_RP_PerfectCx_Top`: S4-PD (4), E4 part 1: the top degree of the perfect complex is right exact
* `S4.Def_RP_Cone_E4SFrob`: S4-PD E4frob (generic): the Frobenius on the top term of the cone
* `S4.Def_RP_Swan_HerbQ`: S4-Swan (K2), part 2: Herbrand's theorem from the quotient formula
* `S4.Def_RP_Swan_RepQ`: S4-Swan (K2), part 4: Swan conductor as an upper-numbering integral; quotient compatibility
* `S4.Def_RP_Cone_ResCard`: S4-PD (4), E4B part 3a: residue field cardinalities at a level
* `S4.Def_RP_Cone_ResCos`: S4-PD E4S arithmetic ResA, part 3: cover points as cosets (pure group theory)
* `S4.Def_RP_Cone_E4SDat`: S4-PD E4S, part 5b: the residue hypotheses from local and cover-level data
* `S4.Def_RP_GOS_B_Loc2`: S4-GOS-B, part Loc2: sharpness of the trace bound (F4) and residue approximation (R)
* `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_BlockGrp`: S4-Lefschetz, L3d3a: the block subgroup `H_ω`
* `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
* `S4.Def_RP_Lefschetz_ConeMapG`: S4-Lefschetz, L3c: cone maps for coefficient maps that are only `Γ`-equivariant, across ambients
* `S4.Def_RP_Lefschetz_BlockIso`: S4-Lefschetz, L3d2: a block of `Λ[Gf]` as a coinduced module
* `S4.Def_RP_Lefschetz_BlockCone1`: S4-Lefschetz, L3e1a: the block decomposition of the perfect complex
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
* `S4.Def_RP_Lefschetz_FrobCong`: S4-Lefschetz, L4h part 1: congruences for the Frobenius on `H¹_c` and `H²_c`
* `S4.Def_RP_Lefschetz_ConeComp`: S4-Lefschetz, L3a: composition law for the cone Frobenius
* `S4.Def_RP_Lefschetz_Euler`: S4-Lefschetz L1: Euler characteristic of traces for a three-term complex
* `S4.Def_RP_Lefschetz_ConeEuler`: S4-Lefschetz, L3e2a: Euler characteristic of the cone Frobenius
* `S4.Def_RP_Lefschetz_H2Sh`: S4-Lefschetz, L4i3: `H²_c` of an induced trivial module
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_PerfectCx_RedPC`: S4-PD (5), E3: the perfect complex mod `t` (`Pₙ ⊗ Λₘ ≅ Pₘ`)
* `S4.Def_RP_Lefschetz_BlockPt`: S4-Lefschetz, L3f2b: one fixed block counts the points of its cover
* `S4.Def_RP_Lefschetz_Pow`: S4-Lefschetz L0: the Lefschetz trace formula for the powers of the Frobenius
* `S4.Def_RP_GOS_B_Shf`: S4-GOS-B, part Shf: integer linear recurrences through the shift operator (O6d, algebra)
* `S4.Def_RP_GOS_B_Lvl`: S4-GOS-B, part Lvl: `𝔽_{q^m}`-points as Frobenius-fixed points (O6c, generic)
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

/-- The inertia group at a place over `∞`. -/
noncomputable def infInertia (P : Ideal (infChart Fq L)) : Subgroup C.G :=
  C.chartInertia (RatFunc Fq) L (Places.Oinf Fq) P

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

/-- Frobenius on `H¹_c`. -/
noncomputable def frobH1c (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h) :
    H1c ρ Γ I →ₗ[k] H1c ρ Γ I :=
  Submodule.mapQ _ _ ((twistc ρ Γ ψ τ h).restrict (fun p hp => twistc_mem_Z1c ρ Γ I ψ τ h hI hp))
    (fun p hp => twistc_mem_B1c ρ Γ I ψ τ h hI hp)

/-! ### Frobenius commutes with the exact sequence -/

theorem frobH1c_bdryToH1c (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h) (b : bdryInv ρ Γ I) :
    frobH1c ρ Γ I ψ τ h hI (bdryToH1c ρ Γ I b) = bdryToH1c ρ Γ I (frobBdry ρ Γ I ψ τ h hI b) := by
  rw [bdryToH1c_apply, bdryToH1c_apply]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  refine Prod.ext (funext fun g => ?_) (funext fun s => ?_)
  · show ρ ψ ((0 : Γ → M) (conjΓ Γ ψ g)) = 0
    simp
  · show ρ ψ (ρ (h s) (b.1 (τ s)) - (0 : Γ → M) (h s)) = ρ ψ (ρ (h s) (b.1 (τ s)))
    simp

theorem h1cToH1_frobH1c (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h) (x : H1c ρ Γ I) :
    h1cToH1 ρ Γ I (frobH1c ρ Γ I ψ τ h hI x) = frobH1 ρ Γ ψ (h1cToH1 ρ Γ I x) := by
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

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

/-- **Geometric Frobenius on Kummer classes** (review R4). For an arithmetic Frobenius `φ` (`φ ζ = ζ ^ q`, `q`
invertible mod `N`), the geometric Frobenius `F = T_{φ⁻¹}` acts by `F [kchar α] = q • [kchar (φ⁻¹ α)]`. -/
theorem geomFrob_kclass (φ : E ≃ₐ[K] E) {q : ℕ} {q' : ZMod N} (hφ : φ ζ = epow ζ (q : ZMod N))
    (hq : (q : ZMod N) * q' = 1) {α : Eˣ} (hα : α ∈ rad Γ N) :
    frobH1 (triv K E N) Γ φ⁻¹ (kclass hζ hζΓ hα) = (q : ZMod N) • kclass hζ hζΓ (rad_map φ⁻¹ hα) :=
  frobH1_kclass hζ hζΓ φ⁻¹ (inv_apply_zeta hζ φ hφ hq) hq hα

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

/-- Stabilizers are open: they contain `Gal(K_U/K(x))` with `K(x)/K` finite. -/
theorem fixElt_isOpen (x : maxUnram A K) : IsOpen (fixElt A K x : Set (Pi1 A K)) := by
  have hx : IsIntegral K x := (Algebra.IsSeparable.isSeparable K x).isIntegral
  haveI : FiniteDimensional K (IntermediateField.adjoin K {x}) := IntermediateField.adjoin.finiteDimensional hx
  refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin K {x}).fixingSubgroup) ?_
    (IntermediateField.fixingSubgroup_isOpen _)
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact hσ x (IntermediateField.subset_adjoin K {x} (Set.mem_singleton x))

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

instance : IsScalarTower Fq[X] (RatFunc Fq) (GalE Fq F n) :=
  isScalarTower_of_towers Fq[X] (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n)

instance : IsScalarTower Fq Fq[X] (GalE Fq F n) :=
  isScalarTower_of_towers Fq Fq[X] (GalE0 Fq F) (GalE Fq F n)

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

/-- **(d)** core, along `m = d * N`: real coefficients that are `≥ 0` beyond modulus `R` and an
`O(R ^ m)` exponential polynomial force those coefficients to vanish. (A fibre `w ^ d = v` has
constant modulus, so the grouped coefficient is a sum of nonnegative terms.) -/
theorem coeff_eq_zero_of_nonneg_ap (s : Finset ℂ) (c : ℂ → ℝ) {R : ℝ} (hR : 0 ≤ R) {d : ℕ}
    (hd : 0 < d) (hc : ∀ z ∈ s, R < ‖z‖ → 0 ≤ c z)
    (h : (fun N : ℕ => ∑ z ∈ s, (c z : ℂ) * z ^ (d * N)) =O[atTop]
      (fun N : ℕ => R ^ (d * N))) :
    ∀ z ∈ s, R < ‖z‖ → c z = 0 := by
  intro z₀ hz₀ hlt
  by_contra hne
  have hfib : ∀ w ∈ s.filter (fun w => w ^ d = z₀ ^ d), R < ‖w‖ := by
    intro w hw
    have hn : ‖w‖ ^ d = ‖z₀‖ ^ d := by rw [← norm_pow, (Finset.mem_filter.1 hw).2, norm_pow]
    rwa [(pow_left_inj₀ (norm_nonneg w) (norm_nonneg z₀) hd.ne').1 hn]
  have hpos : 0 < ∑ w ∈ s with w ^ d = z₀ ^ d, c w :=
    Finset.sum_pos' (fun w hw => hc w (Finset.mem_filter.1 hw).1 (hfib w hw))
      ⟨z₀, Finset.mem_filter.2 ⟨hz₀, rfl⟩, lt_of_le_of_ne (hc z₀ hz₀ hlt) (Ne.symm hne)⟩
  have hC : (∑ w ∈ s with w ^ d = z₀ ^ d, (c w : ℂ) * w ^ 0) ≠ 0 := by
    simp only [pow_zero, mul_one]
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  have h' : (fun N : ℕ => ∑ z ∈ s, (c z : ℂ) * z ^ (d * N + 0)) =O[atTop]
      (fun N : ℕ => R ^ (d * N)) := by simpa only [add_zero] using h
  exact absurd (norm_le_of_expSum_isBigO_ap s (fun z => (c z : ℂ)) hR hd 0 h' z₀ hz₀ hC)
    (not_le.2 hlt)

/-! ### (c) Multisets and integer multiplicities -/

/-! ### Sanity checks -/

end RamanujanPetersson.ExpSum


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

variable {Fq Ω} in
theorem mem_Lc {n : ℕ} {x : Ω} : x ∈ Lc Fq Ω n ↔ x ^ Fintype.card Fq ^ n = x := by
  show x ∈ AlgHom.equalizer (frobPow Fq Ω n) (AlgHom.id Fq Ω) ↔ _
  rw [AlgHom.mem_equalizer, frobPow_apply, AlgHom.id_apply]

theorem mem_Lc_iff_rootSet {n : ℕ} (hn : n ≠ 0) {x : Ω} :
    x ∈ Lc Fq Ω n ↔ x ∈ (galPoly Fq n).rootSet Ω := by
  rw [mem_Lc, mem_rootSet]
  have e : aeval x (galPoly Fq n) = x ^ Fintype.card Fq ^ n - x := by
    rw [galPoly, map_sub, map_pow, aeval_X]
  rw [e, sub_eq_zero]
  exact ⟨fun h => ⟨galPoly_ne_zero Fq hn, h⟩, fun h => h.2⟩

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

variable (hA : Function.Injective (algebraMap A F)) (hli : LinearIndependent F fun j => algebraMap L F' (c j)) (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j))) (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔ ∀ j, f j ∈ (algebraMap A F).range)

include hA hli in
theorem tensorMap_injective : Function.Injective (tensorMap Fq L F F' A) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨a, rfl⟩ := exists_sum_tmul c t
  rw [tensorMap_sum] at ht
  have h0 := Fintype.linearIndependent_iff.1 hli _ ht
  have : ∀ j, a j = 0 := fun j => hA (by rw [h0 j, map_zero])
  simp [this]

include hc in
theorem tensorMap_mem (t : L ⊗[Fq] A) :
    tensorMap Fq L F F' A t ∈ (IsScalarTower.toAlgHom L A' F').range := by
  obtain ⟨a, rfl⟩ := exists_sum_tmul c t
  rw [tensorMap_sum]
  obtain ⟨y, hy⟩ := (hc _).2 fun j => ⟨a j, rfl⟩
  exact ⟨y, hy⟩

include hsp hc in
theorem exists_tensorMap_eq (y : A') : ∃ t : L ⊗[Fq] A, tensorMap Fq L F F' A t = algebraMap A' F' y := by
  have hy : algebraMap A' F' y ∈ Submodule.span F (Set.range fun j => algebraMap L F' (c j)) :=
    hsp Submodule.mem_top
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hy
  have hmem : ∀ j, f j ∈ (algebraMap A F).range := (hc f).1 (hf ▸ ⟨y, rfl⟩)
  choose a ha using hmem
  exact ⟨∑ j, c j ⊗ₜ a j, by rw [tensorMap_sum, ← hf]; simp only [ha]⟩

end TensorIso

section Instances

end Instances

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

/-- `σ ↦ conj σ` is a group homomorphism. -/
def conjHom : Gal (GenBr.genPt A) →* ((genS A).Ω ≃ₐ[A] (genS A).Ω) where
  toFun := conj A
  map_one' := AlgEquiv.ext fun x => (sepE A).apply_symm_apply x
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun y => sepE A (σ y)) ((sepE A).symm_apply_apply (ρ ((sepE A).symm x))).symm

theorem conj_left (σ : Gal (GenBr.genPt A)) :
    galSpec (GenBr.genPt A) σ ≫ Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) =
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) ≫
      Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)) := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  refine congrArg Spec.map ?_
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  exact ((sepE A).symm_apply_apply (σ ((sepE A).symm x))).symm

theorem galH_eS (σ : Gal (GenBr.genPt A)) : galH A σ ≫ (eS A).inv = (eS A).inv ≫ conjH A σ := by
  apply CategoryTheory.Over.OverMorphism.ext
  have h := conj_left A σ
  rw [← eS_inv_left A] at h
  exact h

/-- **Conjugation across `etaS`**: `σ` on `η̄` corresponds to `conj σ` on `genS`. -/
theorem autHom_etaS (σ : Gal (GenBr.genPt A)) :
    (geomPtAt (GenBr.genPt A)).autHom (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ) ≫ etaS A =
      etaS A ≫ (genS A).autHom (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
        (genS A).Ω →+* (genS A).Ω))) (tau_w (genS A) (genS_pt A) (conj A σ)) := by
  apply GrothendieckTopology.Point.hom_ext
  ext U a
  have h : ∀ a' : CategoryTheory.Over.mk (genS A).pt ⟶ (Scheme.Etale.forget (Spec (CommRingCat.of A))).obj U,
      galH A σ ≫ (eS A).inv ≫ a' = (eS A).inv ≫ conjH A σ ≫ a' := fun a' => by
    rw [← Category.assoc, galH_eS, Category.assoc]
  exact h a

end Conj

section Stab

variable (A : Type) [CommRing A] [IsDomain A] (t : Spec (CommRingCat.of A))

/-- **The inertia subgroup** of `Gal(Ω_η/κ(η))` at the closed point `t` (through `conjHom`). -/
def II : Subgroup (Gal (GenBr.genPt A)) := (stabPP A t).comap (conjHom A)

theorem mem_II (σ : Gal (GenBr.genPt A)) :
    σ ∈ II A t ↔ ∀ b, galB (conj A σ) b ∈ PP A t ↔ b ∈ PP A t := Iff.rfl

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_DecInst =====
section

/-!
# S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ

`Gal(η)` acts on `integralClosure A Ω_genS` through `conjHom` (`actB`); the action is continuous for the discrete
topology. For `m` in the generic stalk fixed by `II A t`, its stabilizer `H` is open and contains `II A t`, so
`DecSep.exists_sep` gives `x ∈ PP A t`, fixed by `H`, with `galB (conj σ) x ∉ PP A t` for `σ ∉ H`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Act

variable (A : Type) [CommRing A] [IsDomain A]

/-- `Gal(η)` acts on `integralClosure A Ω_genS` through `conjHom`. -/
abbrev actB : MulSemiringAction (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) :=
  MulSemiringAction.compHom (integralClosure A (genS A).Ω) (conjHom A)

end Act

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- **C4b**: a separating element of `PP A t` for the stabilizer of an `II`-fixed generic germ. -/
theorem exists_sep_PP {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    (m : stalk Λ F (GenBr.genPt A)) (hm : ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m) :
    ∃ x : integralClosure A (genS A).Ω, x ∈ PP A t ∧
      (∀ σ : Gal (GenBr.genPt A), galRep Λ F (GenBr.genPt A) σ m = m → galB (conj A σ) x = x) ∧
      ∀ σ : Gal (GenBr.genPt A), galRep Λ F (GenBr.genPt A) σ m ≠ m → galB (conj A σ) x ∉ PP A t := by
  let _ : MulSemiringAction (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) := actB A
  let _ : TopologicalSpace (integralClosure A (genS A).Ω) := ⊥
  have : DiscreteTopology (integralClosure A (genS A).Ω) := ⟨rfl⟩
  have e : ∀ (σ : Gal (GenBr.genPt A)) (b : integralClosure A (genS A).Ω), galB (conj A σ) b = σ • b :=
    fun σ b => Subtype.ext rfl
  have : SMulCommClass (Gal (GenBr.genPt A)) A (integralClosure A (genS A).Ω) :=
    ⟨fun σ a b => Subtype.ext (by
      change conj A σ (a • (b : (genS A).Ω)) = a • conj A σ (b : (genS A).Ω)
      exact map_smul _ _ _)⟩
  have : ContinuousSMul (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun b => ?_
    let y := (sepE A).symm (b : (genS A).Ω)
    have hy : IsIntegral ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) y :=
      Algebra.IsIntegral.isIntegral y
    have : FiniteDimensional ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
        (IntermediateField.adjoin ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) {y}) :=
      IntermediateField.adjoin.finiteDimensional hy
    refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin
      ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) {y}).fixingSubgroup) (fun σ hσ => ?_)
      (IntermediateField.fixingSubgroup_isOpen _)
    have h1 : σ y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y
      (IntermediateField.mem_adjoin_simple_self _ y)
    refine MulAction.mem_stabilizer_iff.2 (Subtype.ext ?_)
    change sepE A (σ ((sepE A).symm (b : (genS A).Ω))) = (b : (genS A).Ω)
    rw [h1]
    exact (sepE A).apply_symm_apply _
  -- the stabilizer of `m`
  let H : Subgroup (Gal (GenBr.genPt A)) :=
    { carrier := {σ | galRep Λ F (GenBr.genPt A) σ m = m}
      mul_mem' := fun {σ ρ} hσ hρ => by
        change galRep Λ F (GenBr.genPt A) (σ * ρ) m = m
        rw [map_mul, Module.End.mul_apply]
        rw [show galRep Λ F (GenBr.genPt A) ρ m = m from hρ]
        exact hσ
      one_mem' := by
        change galRep Λ F (GenBr.genPt A) 1 m = m
        rw [map_one, Module.End.one_apply]
      inv_mem' := fun {σ} hσ => by
        change galRep Λ F (GenBr.genPt A) σ⁻¹ m = m
        have h2 : galRep Λ F (GenBr.genPt A) σ m = m := hσ
        conv_lhs => rw [← h2]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  obtain ⟨H0, hH0o, hH0⟩ := exists_open_fix Λ F (GenBr.genPt A) m
  have hHo : IsOpen (H : Set (Gal (GenBr.genPt A))) := Subgroup.isOpen_mono (fun σ hσ => hH0 σ hσ) hH0o
  have : (PP A t).IsPrime := (exists_PP A t).choose_spec.1
  have : (PP A t).IsMaximal := by
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) (PP A t) ?_
    rw [← PP_ker A t]
    exact RingHom.ker_isMaximal_of_surjective _ (chi_surjective k A t ht)
  have hD : ∀ g : Gal (GenBr.genPt A), g • PP A t = PP A t → g ∈ H := by
    intro g hg
    refine hm g ((mem_II A t g).2 fun b => ?_)
    rw [e]
    conv_lhs => rw [← hg]
    exact Ideal.smul_mem_pointwise_smul_iff
  obtain ⟨x, hxP, hxH, hxout⟩ := DecSep.exists_sep (A := A) (PP A t) H hHo hD
  refine ⟨x, hxP, fun σ hσ => (e σ x).trans (hxH ⟨σ, hσ⟩), fun σ hσ h => hxout σ (fun h' => hσ h') ?_⟩
  rw [← e]
  exact h

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_StkEq =====
section

/-!
# S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`

`k = k̄`, `A` a normal noetherian domain of finite type over `k`, `t` a closed point of `Spec A`, `j : U ⟶ Spec A` a
nonempty open, `G` lisse on `U`, `M = (j_* G)_η̄` the generic stalk with its `Gal(η)`-action, `II A t` the inertia
group at `t` (SpInv).

* `invII A t F`: the `II A t`-invariants of the generic stalk of `F`.
* `spInv`: the specialization map `F_t̄ → F_η̄` into the invariants (C2: `galRep_spEta`).
* **`stalkEquiv`** (b2): for `F = j_* G` it is a linear equivalence (C3 `spEta_injective`, C4 `fixed_mem_range`).
* `stalkEquiv_germ` (C5): on germs of sections it is the generic germ (`spEta_germ`); for a section over `Spec A`
  (i.e. `y ∈ H⁰(U, G)`) this is the inclusion `M^{π₁} ⊆ M^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) {Λ : Type} [CommRing Λ]

/-- The `II A t`-invariants of the generic stalk. -/
def invII (F : EtSh Λ (Spec (CommRingCat.of A))) : Submodule Λ (stalk Λ F (GenBr.genPt A)) where
  carrier := {m | ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m}
  add_mem' {a b} ha hb σ hσ := by
    rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := map_zero _
  smul_mem' c a ha σ hσ := by
    rw [map_smul, ha σ hσ]

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_SpOne =====
section

/-!
# S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`

* `toId`, `restr_eq`, `restr1`-`restr3`: restrictions of a global section `z` only depend on the source object;
* section formulas `unit_sec`, `counit_sec`, `pushResBC_sec` (all `rfl`);
* `chainIso_gg`, `trIso_gg`, `genIso_gg`: the generic-stalk transport on global germs;
* **`spHom'_gg`**: `κ_F (gg s F z) = gg (j η) F z` for `κ_F = unit_s ≫ spHom' ≫ resTrIso j η` and global `z`;
* `oneStalk_gg`, **`spOne`**: `κ` sends `1_s̄` to `1_{j η̄}` for the constant sheaf `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpOne

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtCompact.SpPr

section Restr

end Restr

section Sec

end Sec

section Chain

variable {Λ : Type u} [CommRing Λ] {X Y Z U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y)
  [IsOpenImmersion i] (j : Y ⟶ Z) [IsOpenImmersion j] (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z))) (η : U')

/-- **`chainIso` on global germs** (of restrictions of a global section `z` on `Z`). -/
theorem chainIso_gg (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId X))) ⟶ etId Z)
    (m' : (etComp j).obj (etId Y) ⟶ etId Z) :
    (chainIso j' i Λ ((res j Λ).obj F) η).hom.hom
        (gg (geomPtAt (j' η)) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt (i η)) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) := by
  have e1 := resTrIso_inv_gg j' η ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F)))
    (toId ((etComp j').obj (etId U'))) ((F.obj.map m.op).hom z)
  have e2 := map_gg (geomPtAt η) ((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F)))
    ((((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))).obj.map (toId ((etComp j').obj (etId U'))).op).hom
      ((F.obj.map m.op).hom z))
  have e3 : ((((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F))).hom.app (op (etId U'))).hom
      ((((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))).obj.map (toId ((etComp j').obj (etId U'))).op).hom
        ((F.obj.map m.op).hom z))) =
      (((res j Λ).obj F).obj.map (toId ((etComp i).obj (etId U'))).op).hom ((F.obj.map m'.op).hom z) :=
    (restr2 F z ((etComp j).map ((etComp i).map ((etCompAdj j').unit.app (etId U'))))
      ((etComp j).map ((etComp i).map ((etPull j').map (toId ((etComp j').obj (etId U')))))) m (toId _)).trans
      (restr1 F z ((etComp j).map (toId ((etComp i).obj (etId U')))) m' (toId _)).symm
  have e4 := resTrIso_gg i η ((res j Λ).obj F) (toId ((etComp i).obj (etId U'))) ((F.obj.map m'.op).hom z)
  rw [chainIso_hom]
  exact (congrArg (resTrIso i η Λ ((res j Λ).obj F)).hom.hom
    ((congrArg (((geomPtAt η).stalkF Λ).map ((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F)))).hom
      e1).trans (e2.trans (congrArg (gg (geomPtAt η) ((res i Λ).obj ((res j Λ).obj F))) e3)))).trans e4

end Chain

section Gen

variable {Λ : Type} [CommRing Λ] (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]
  {Z : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Z) [IsOpenImmersion j] (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z)))

omit [IsDomain A0] [IsDomain A] in
theorem trIso_gg (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId (Spec (CommRingCat.of A0))))) ⟶ etId Z)
    (m' : (etComp j).obj (etId (Spec (CommRingCat.of A))) ⟶ etId Z) :
    (trIso A0 A j' i Λ ((res j Λ).obj F) η h0 h1).hom.hom
        (gg (geomPtAt x0) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt x1) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) := by
  subst h0 h1
  exact chainIso_gg j' i j F z η m m'

/-- **`genIso` on global germs.** -/
theorem genIso_gg [Nonempty U']
    (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId (Spec (CommRingCat.of A0))))) ⟶ etId Z)
    (m' : (etComp j).obj (etId (Spec (CommRingCat.of A))) ⟶ etId Z) :
    (genIso A0 A j' i Λ ((res j Λ).obj F)).hom.hom
        (gg (geomPtAt (GenBr.genPt A0)) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt (GenBr.genPt A)) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) :=
  trIso_gg A0 A j' i j F z _ _ _ m m'

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.SpOne

end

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

section Mat

end Mat

/-- **Rank identity.** Two-sided control `w n ≤ nu n ≤ w n + K0` of the fixed-point exponents by
`w n = v det (1 - M^n)`, together with linear growth `nu (d l^j) = C' + e j`, forces `s = e`. -/
theorem rank_eq_of_growth {l : ℕ} [hl : Fact l.Prime] {s : ℕ} (M F : Matrix (Fin s) (Fin s) ℤ_[l]) (m0 : ℕ)
    (hm0 : 0 < m0) (hM : M ^ m0 = 1 + (l ^ 2) • F) (nu : ℕ → ℕ) (e K0 : ℕ)
    (hw : ∀ n, 0 < n → (1 - M ^ n).det ≠ 0 ∧ (1 - M ^ n).det.valuation ≤ nu n ∧
      nu n ≤ (1 - M ^ n).det.valuation + K0)
    (hgrow : ∃ d0, 0 < d0 ∧ ∀ d, 0 < d → d0 ∣ d → ∃ C', ∀ j, nu (d * l ^ j) = C' + e * j) : s = e := by
  obtain ⟨d0, hd0, hg⟩ := hgrow
  obtain ⟨C', hC'⟩ := hg (d0 * m0) (Nat.mul_pos hd0 hm0) (dvd_mul_right d0 m0)
  obtain ⟨Fk, hFk⟩ := pow_eq_one_add_nsmul l hM d0
  have hX : M ^ (d0 * m0) = 1 + (l ^ 2) • Fk := by
    rw [show d0 * m0 = m0 * d0 from mul_comm _ _, pow_mul, hFk]
  have hdet := (hw (d0 * m0) (Nat.mul_pos hd0 hm0)).1
  have key : ∀ j, (1 - M ^ (d0 * m0 * l ^ j)).det.valuation = (1 - M ^ (d0 * m0)).det.valuation + s * j := by
    intro j
    rw [show M ^ (d0 * m0 * l ^ j) = (M ^ (d0 * m0)) ^ (l ^ j) from pow_mul M (d0 * m0) (l ^ j)]
    exact (det_one_sub_pow_prime_pow l hX hdet j).2
  have hb : ∀ j, (1 - M ^ (d0 * m0)).det.valuation + s * j ≤ C' + e * j ∧
      C' + e * j ≤ (1 - M ^ (d0 * m0)).det.valuation + s * j + K0 := by
    intro j
    have hpos : 0 < d0 * m0 * l ^ j := Nat.mul_pos (Nat.mul_pos hd0 hm0) (pow_pos hl.out.pos j)
    obtain ⟨-, h1, h2⟩ := hw _ hpos
    rw [key, hC'] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨h0a, h0b⟩ := hb 0
  obtain ⟨h1a, h1b⟩ := hb (K0 + 1)
  rcases lt_trichotomy s e with h | h | h
  · have h2 : (s + 1) * (K0 + 1) ≤ e * (K0 + 1) := by gcongr; omega
    nlinarith
  · exact h
  · have h2 : (e + 1) * (K0 + 1) ≤ s * (K0 + 1) := by gcongr; omega
    nlinarith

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

/-- `Phi = 0` iff `#A[l] = l ^ s`, where `#D[l] = l ^ s`. -/
theorem card_tors_iff [Fact l.Prime] (hfin : {x : A | l • x = 0}.Finite) {s : ℕ}
    (hs : Nat.card (smulHom (smulHom A (l ^ k0)).range l).ker = l ^ s) :
    Nat.card {x : A // l • x = 0} = l ^ s ↔ (smulHom A (l ^ k0)).range = ⊤ := by
  have : Finite {y : A // l • y = 0} := hfin.to_subtype
  constructor
  · intro hc
    have hbij := (kerToTors_injective (A := A) (l ^ k0) l).bijective_of_nat_card_le (by rw [hc, hs])
    rw [AddSubgroup.eq_top_iff']
    refine mem_of_torsion_le hk0 htors (fun x hx => ?_)
    obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
    have hyx : ((y : (smulHom A (l ^ k0)).range) : A) = x := congrArg Subtype.val hy
    rw [← hyx]
    exact (y : (smulHom A (l ^ k0)).range).2
  · intro htop
    rw [← hs]
    refine (Nat.card_congr (Equiv.ofBijective _ ⟨kerToTors_injective (l ^ k0) l, fun y => ?_⟩)).symm
    have hy : y.1 ∈ (smulHom A (l ^ k0)).range := by rw [htop]; exact AddSubgroup.mem_top _
    refine ⟨⟨⟨y.1, hy⟩, ?_⟩, rfl⟩
    rw [AddMonoidHom.mem_ker, smulHom_apply]
    exact Subtype.ext (by rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact y.2)

end Top

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_PicDescent_E1 =====
section

/-!
# S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools

* `hos_ext_ord`, `place_ext_ord`: a place is determined by its order function (and its side);
* `ringHom_ext_of_constExt`: a ring map out of `F' = L ⊗ F` is determined on `F` and on `L`;
* for `n ∣ N` (instance `Fact (n ∣ N)`): `Lc_le`, `Fc_le`, the inclusion algebras `L_n → L_N`, `F_n → F_N`,
  `L_n → F_N` with their towers, `pbLL : PowerBasis L_n L_N`, and
  **`isConstExt_pair hk : RR.IsConstExt L_n F_n L_N F_N (pbLL ..).basis`** (`F_N / F_n` is again a constant
  field extension, so all of parts C and D apply to it);
* Frobenius bookkeeping: `frobL_LL_apply` (`x ↦ x ^ (q ^ n)`), `frobL_pow_apply`, `frobL_algebraMap_LL`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section ExtTools

end ExtTools

section Pair

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable {n N : ℕ}

variable {Fq Ω} in
theorem Lc_le (hnN : n ∣ N) : Lc Fq Ω n ≤ Lc Fq Ω N := by
  intro x hx
  rw [mem_Lc] at hx ⊢
  obtain ⟨k, rfl⟩ := hnN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_mul x (Fintype.card Fq ^ (n * k)) (Fintype.card Fq ^ n), ih, hx]

end Pair

section PairFF

end PairFF

end RamanujanPetersson.PicDescent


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

/-- `H¹_c → H¹_par` (the corestriction of `h1cToH1` to its range). -/
noncomputable def h1cToH1par : H1c (Representation.trivial k G k) Γ I →ₗ[k] H1par (Representation.trivial k G k) Γ I :=
  LinearMap.codRestrict _ (h1cToH1 (Representation.trivial k G k) Γ I) fun c => by
    rw [← range_h1cToH1]
    exact LinearMap.mem_range_self _ c

end Pair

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

theorem isIntegral_fp (x : F) : IsIntegral (fp K F p) x :=
  ⟨_, monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, by rw [← aeval_def]; exact aeval_fp K F p x⟩

end Fp

section Pinsep

end Pinsep

section Main

end Main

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

theorem ratHom_X (hh : Transcendental K h) : ratHom K hh RatFunc.X = h := by
  rw [← RatFunc.algebraMap_X, ratHom_algebraMap, aeval_X]

theorem ratHom_mem (hh : Transcendental K h) (r : RatFunc K) : ratHom K hh r ∈ K⟮h⟯ := by
  have e : r = algebraMap K[X] (RatFunc K) r.num / algebraMap K[X] (RatFunc K) r.denom :=
    (RatFunc.num_div_denom r).symm
  rw [e, map_div₀, ratHom_algebraMap, ratHom_algebraMap]
  exact div_mem (aeval_mem_adjoin K _) (aeval_mem_adjoin K _)

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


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

theorem baseAway_apply (u : T) (x : Localization.Away u →ₐ[K] K) (t : T) :
    baseAway u x t = x (algebraMap T _ t) := rfl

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

lemma TransData.partialIso_hom [IrreducibleSpace X] (H : TransData Ω Φ m i π)
    (hne : ((i ⁻¹ᵁ Ω : X.Opens) : Set X).Nonempty) :
    (H.partialIso hne).toPartialMap.hom = trR i Ω ≫ m :=
  H.fwdHom_ι

lemma TransData.partialIso_isOver [IrreducibleSpace X] (H : TransData Ω Φ m i π)
    (hne : ((i ⁻¹ᵁ Ω : X.Opens) : Set X).Nonempty) {S : Scheme.{u}} (sX : X ⟶ S)
    (hover : m ≫ sX = Ω.ι ≫ π ≫ sX) : (H.partialIso hne).IsOver sX sX := by
  change H.fwdHom ≫ (i ⁻¹ᵁ Φ.opensRange).ι ≫ sX = (i ⁻¹ᵁ Ω).ι ≫ sX
  rw [H.fwdHom_ι_assoc, hover, trR_ι_assoc, reassoc_of% H.sec]

end Generic

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]

namespace StrictChunk

end StrictChunk

namespace StrictChunk

variable (C : StrictChunk sX)

variable [IrreducibleSpace X]

/-- The left translation `λ_a : x ↦ m(a, x)` by a closed point `a`, as a partial isomorphism of `X`. -/
noncomputable def lam (a : X) (ha : IsClosed {a}) : X.PartialIso X :=
  (C.transL a ha).partialIso (C.lam_ne a ha)

/-- The right translation `ρ_b : x ↦ m(x, b)` by a closed point `b`, as a partial isomorphism of `X`. -/
noncomputable def rho (b : X) (hb : IsClosed {b}) : X.PartialIso X :=
  (C.transR b hb).partialIso (C.rho_ne b hb)

lemma lam_source (a : X) (ha : IsClosed {a}) : (C.lam a ha).source = secL a ha ⁻¹ᵁ C.Ω := rfl

lemma rho_source (b : X) (hb : IsClosed {b}) : (C.rho b hb).source = secR b hb ⁻¹ᵁ C.Ω := rfl

lemma lam_hom (a : X) (ha : IsClosed {a}) :
    (C.lam a ha).toPartialMap.hom = trR (secL a ha) C.Ω ≫ C.m :=
  (C.transL a ha).partialIso_hom _

lemma rho_hom (b : X) (hb : IsClosed {b}) :
    (C.rho b hb).toPartialMap.hom = trR (secR b hb) C.Ω ≫ C.m :=
  (C.transR b hb).partialIso_hom _

lemma lam_isOver (a : X) (ha : IsClosed {a}) : (C.lam a ha).IsOver sX sX :=
  (C.transL a ha).partialIso_isOver _ sX C.m_over'

lemma rho_isOver (b : X) (hb : IsClosed {b}) : (C.rho b hb).IsOver sX sX :=
  (C.transR b hb).partialIso_isOver _ sX C.m_over

end StrictChunk

end Chunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

end Nest

section NestC

end NestC

section TT

variable (K : Type u) [Field K] (S : Type u) [CommRing S] [Algebra K S]

/-- `S → S ⊗ S`, first factor. -/
noncomputable abbrev iLg : S →ₐ[K] TT K S := includeLeft

/-- `S → S ⊗ S`, second factor. -/
noncomputable abbrev iRg : S →ₐ[K] TT K S := includeRight

end TT

section Inst

namespace LawData

end LawData

end Inst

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

lemma toBir_val (f : X.PartialIso X) (hf : f.IsOver (X ↘ Spec (.of k)) (X ↘ Spec (.of k))) :
    (toBir f hf).1.1 = f.toRationalMap := rfl

lemma toBir_inv_val (f : X.PartialIso X) (hf : f.IsOver (X ↘ Spec (.of k)) (X ↘ Spec (.of k))) :
    (toBir f hf)⁻¹.1.1 = f.symm.toRationalMap := rfl

end PartialIso

section Chunk

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

variable [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] in
lemma lam_apply (a : X) (ha : IsClosed {a}) (x : X) (hx : x ∈ (C.lam a ha).toPartialMap.domain) :
    (C.lam a ha).toPartialMap.hom ⟨x, hx⟩ = C.m ⟨secL a ha x, hx⟩ :=
  (congrArg (fun φ => φ (⟨x, hx⟩ : (secL a ha ⁻¹ᵁ C.Ω).toScheme)) (C.lam_hom a ha)).trans
    (congrArg C.m (Subtype.ext (val_eq_of_comp_ι (trR_ι (secL a ha) C.Ω) _)))

omit [IsReduced X] [IsSeparated (X ↘ Spec (.of k))] in
lemma rho_apply (b : X) (hb : IsClosed {b}) (x : X) (hx : x ∈ (C.rho b hb).toPartialMap.domain) :
    (C.rho b hb).toPartialMap.hom ⟨x, hx⟩ = C.m ⟨secR b hb x, hx⟩ :=
  (congrArg (fun φ => φ (⟨x, hx⟩ : (secR b hb ⁻¹ᵁ C.Ω).toScheme)) (C.rho_hom b hb)).trans
    (congrArg C.m (Subtype.ext (val_eq_of_comp_ι (trR_ι (secR b hb) C.Ω) _)))

/-- Left translation `λ_a` in `Bir k X`. -/
noncomputable def lamB (a : X) (ha : IsClosed {a}) : Bir k X := toBir (C.lam a ha) (C.lam_isOver a ha)

/-- Right translation `ρ_b` in `Bir k X`. -/
noncomputable def rhoB (b : X) (hb : IsClosed {b}) : Bir k X := toBir (C.rho b hb) (C.rho_isOver b hb)

lemma lamB_comm_rhoB (a : X) (ha : IsClosed {a}) (b : X) (hb : IsClosed {b}) :
    C.lamB a ha * C.rhoB b hb = C.rhoB b hb * C.lamB a ha := by
  haveI := pi_isDominant (C.lam a ha); haveI := pi_isDominant (C.rho b hb)
  haveI := pi_isOver _ (C.lam_isOver a ha); haveI := pi_isOver _ (C.rho_isOver b hb)
  refine Units.ext (Subtype.ext ?_)
  change (C.rho b hb).toRationalMap.comp (C.lam a ha).toRationalMap =
    (C.lam a ha).toRationalMap.comp (C.rho b hb).toRationalMap
  refine comp_eq_comp_of_apply (k := k) _ _ _ _ ?_
  intro x hx hx' hy hy' hc
  refine (C.lam_apply a ha _ hx').trans (Eq.trans ?_ (C.rho_apply b hb _ hy').symm)
  refine (C.assoc ⟨secL a ha x, hy⟩ ⟨secR b hb x, hx⟩ ⟨secR b hb _, hy'⟩ ⟨secL a ha _, hx'⟩
    (secL_isClosed a ha x hc) (secR_isClosed b hb x hc)
    (secR_isClosed b hb _ (isClosed_hom_apply (k := k) _ x hy hc))
    (secL_isClosed a ha _ (isClosed_hom_apply (k := k) _ x hx hc)) ?_ ?_ ?_ ?_ ?_).symm
  · exact (secL_apply_snd a ha x).trans (secR_apply_fst b hb x).symm
  · exact (secR_apply_fst b hb _).trans (C.lam_apply a ha x hy)
  · exact (secR_apply_snd b hb _).trans (secR_apply_snd b hb x).symm
  · exact (secL_apply_fst a ha _).trans (secL_apply_fst a ha x).symm
  · exact (secL_apply_snd a ha _).trans (C.rho_apply b hb x hx)

/-- The subgroup of `Bir k X` generated by the left translations. -/
noncomputable def H : Subgroup (Bir k X) :=
  Subgroup.closure (Set.range fun a : {a : X // IsClosed ({a} : Set X)} => C.lamB a.1 a.2)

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

/-- Cocycle, domain part: for `ρ = τ σ` and `x ∈ W σ ∩ W ρ`, `σ x ∈ W τ`. -/
lemma mem_W_cocycle (σ τ ρ : Bir k X) (e : ρ = τ * σ) (x : X) (hσ : x ∈ W σ) (hρ : x ∈ W ρ)
    (hx : x ∈ (rep σ).domain) : (rep σ).hom ⟨x, hx⟩ ∈ W τ := by
  obtain ⟨hx0, hy1⟩ := mem_W.1 hσ
  obtain ⟨hxρ, hz1⟩ := mem_W.1 hρ
  have hv1 := inv_apply_apply σ x hx hy1
  have hv2 := inv_apply_apply ρ x hxρ hz1
  obtain ⟨hyτ, hvτ⟩ := rep_comp_apply σ⁻¹ ρ τ (by rw [e, mul_inv_cancel_right]) _ hy1 (by rw [hv1]; exact hxρ)
  obtain ⟨hzτ, -⟩ := rep_comp_apply ρ⁻¹ σ τ⁻¹ (by rw [e, mul_inv_rev, mul_inv_cancel_left]) _ hz1
    (by rw [hv2]; exact hx)
  refine mem_W.2 ⟨hyτ, ?_⟩
  rw [hvτ, hom_congr (rep ρ) hv1 _ hxρ]
  exact hzτ

/-- Cocycle, value part: for `ρ = τ σ` and `x ∈ W σ ∩ W ρ`, `τ (σ x) = ρ x`. -/
lemma apply_cocycle (σ τ ρ : Bir k X) (e : ρ = τ * σ) (x : X) (hσ : x ∈ W σ) (hx : x ∈ (rep σ).domain)
    (hy : (rep σ).hom ⟨x, hx⟩ ∈ (rep τ).domain) (hxρ : x ∈ (rep ρ).domain) :
    (rep τ).hom ⟨(rep σ).hom ⟨x, hx⟩, hy⟩ = (rep ρ).hom ⟨x, hxρ⟩ := by
  obtain ⟨hx0, hy1⟩ := mem_W.1 hσ
  have hv1 := inv_apply_apply σ x hx hy1
  obtain ⟨hyτ, hvτ⟩ := rep_comp_apply σ⁻¹ ρ τ (by rw [e, mul_inv_cancel_right]) _ hy1 (by rw [hv1]; exact hxρ)
  exact hvτ.trans (hom_congr (rep ρ) hv1 _ hxρ)

/-- The transition map `W σ ⟶ W τ`, `x ↦ σ x`, for `τ = σ⁻¹`. -/
noncomputable def tW (σ τ : Bir k X) (h : τ = σ⁻¹) : (W σ).toScheme ⟶ (W τ).toScheme :=
  liftO (W τ) (X.homOfLE (W_le σ) ≫ (rep σ).hom) (fun x => by
    refine (congrArg (· ∈ W τ) (homOfLE_comp_apply (W_le σ) (rep σ).hom x)).mpr ?_
    subst h
    exact mem_W_cocycle σ σ⁻¹ 1 (inv_mul_cancel σ).symm x.1 x.2 (mem_W_one x.1) _)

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

/-- The glue data. -/
noncomputable def toGlueData : Scheme.GlueData.{u} where
  J := D.J
  U _ := X
  V p := (D.V p.1 p.2).toScheme
  f i j := (D.V i j).ι
  f_id i := by
    change IsIso (D.V i i).ι
    rw [D.V_self i]
    exact ⟨X.topIso.inv, Scheme.ι_toIso_inv X, Scheme.toIso_inv_ι X⟩
  t := D.t
  t_id i := by
    change D.t i i = 𝟙 _
    refine (cancel_mono (D.V i i).ι).1 ?_
    refine ext_X ((D.V i i).ι ≫ X ↘ Spec (.of k)) _ _ ?_ ?_ ?_
    · rw [Category.assoc, D.t_over]
    · rw [Category.id_comp]
    · intro x _
      exact D.t_self i x
  t' := D.t'
  t_fac i j l := D.t'_snd i j l
  cocycle i j l := by
    change D.t' i j l ≫ D.t' j l i ≫ D.t' l i j = 𝟙 _
    refine pullback.hom_ext ?_ ?_
    · rw [Category.id_comp, Category.assoc, Category.assoc]
      exact D.cocycle_fst i j l
    · refine (cancel_mono (D.V i l).ι).1 ?_
      simp only [Category.assoc, Category.id_comp]
      rw [← pullback.condition, D.cocycle_fst_assoc]
  f_open i j := inferInstance

end PtGlue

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

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma lam_mem_rho (x : X) (hx : IsClosed {x}) (z : X) (hz : IsClosed {z})
    (h : z ∈ (C.lam x hx).toPartialMap.domain) : x ∈ (C.rho z hz).toPartialMap.domain := by
  have h' : secL x hx z ∈ C.Ω := (Scheme.Hom.mem_preimage _).1 h
  change x ∈ secR z hz ⁻¹ᵁ C.Ω
  rw [Scheme.Hom.mem_preimage, ← secL_eq_secR x hx z hz]
  exact h'

lemma lam_eq_rho (x : X) (hx : IsClosed {x}) (z : X) (hz : IsClosed {z})
    (h : z ∈ (C.lam x hx).toPartialMap.domain) :
    (C.rho z hz).toPartialMap.hom ⟨x, C.lam_mem_rho x hx z hz h⟩ = (C.lam x hx).toPartialMap.hom ⟨z, h⟩ :=
  (C.rho_apply z hz x _).trans (Eq.trans (congrArg C.m (Subtype.ext (secL_eq_secR x hx z hz).symm))
    (C.lam_apply x hx z h).symm)

lemma lamB_takes (a : X) (ha : IsClosed {a}) (z : X) (hz : z ∈ (C.lam a ha).toPartialMap.domain) :
    Takes (C.lamB a ha) z ((C.lam a ha).toPartialMap.hom ⟨z, hz⟩) := by
  haveI := pi_isOver _ (C.lam_isOver a ha)
  exact rep_of_rep _ (C.lamB a ha) rfl z hz

lemma rhoB_takes (b : X) (hb : IsClosed {b}) (z : X) (hz : z ∈ (C.rho b hb).toPartialMap.domain) :
    Takes (C.rhoB b hb) z ((C.rho b hb).toPartialMap.hom ⟨z, hz⟩) := by
  haveI := pi_isOver _ (C.rho_isOver b hb)
  exact rep_of_rep _ (C.rhoB b hb) rfl z hz

lemma lamB_inv_takes (a : X) (ha : IsClosed {a}) (z : X) (hz : z ∈ (C.lam a ha).toPartialMap.domain) :
    Takes (C.lamB a ha)⁻¹ ((C.lam a ha).toPartialMap.hom ⟨z, hz⟩) z := by
  haveI := pi_isOver _ (C.lam_isOver a ha).symm
  obtain ⟨h, e⟩ := rep_of_rep (C.lam a ha).symm.toPartialMap (C.lamB a ha)⁻¹ rfl _ (pi_mem_target _ z hz)
  exact ⟨h, e.trans (pi_symm_apply _ z hz _)⟩

lemma rhoB_inv_takes (b : X) (hb : IsClosed {b}) (z : X) (hz : z ∈ (C.rho b hb).toPartialMap.domain) :
    Takes (C.rhoB b hb)⁻¹ ((C.rho b hb).toPartialMap.hom ⟨z, hz⟩) z := by
  haveI := pi_isOver _ (C.rho_isOver b hb).symm
  obtain ⟨h, e⟩ := rep_of_rep (C.rho b hb).symm.toPartialMap (C.rhoB b hb)⁻¹ rfl _ (pi_mem_target _ z hz)
  exact ⟨h, e.trans (pi_symm_apply _ z hz _)⟩

end StrictChunk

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

open Classical in
/-- `lamB` as a total function (value `1` away from closed points). -/
noncomputable def lamT (x : X) : Bir k X := if hx : IsClosed {x} then C.lamB x hx else 1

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

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IrreducibleSpace X]

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- For a commutative law, the left and right translations by a closed point agree. -/
theorem lamB_eq_rhoB (hc : ChunkComm C) (a : X) (ha : IsClosed {a}) : C.lamB a ha = C.rhoB a ha := by
  have := pi_isOver _ (C.lam_isOver a ha)
  have := pi_isOver _ (C.rho_isOver a ha)
  refine Units.ext (Subtype.ext ?_)
  change (C.lam a ha).toPartialMap.toRationalMap = (C.rho a ha).toPartialMap.toRationalMap
  refine toRationalMap_eq_of_apply (k := k) fun x hf hg hx => ?_
  rw [C.lam_apply a ha x hf, C.rho_apply a ha x hg]
  exact hc ⟨secL a ha x, hf⟩ ⟨secR a ha x, hg⟩ (secL_isClosed a ha x hx) (secR_isClosed a ha x hx)
    ((secR_apply_fst (sX := X ↘ Spec (.of k)) a ha x).trans (secL_apply_snd a ha x).symm)
    ((secR_apply_snd (sX := X ↘ Spec (.of k)) a ha x).trans (secL_apply_fst a ha x).symm)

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

variable {C : StrictChunk (X ↘ Spec (.of k))} {A : Type*} [AddCommGroup A] {ψ : X → A}

lemma lam_add (hψ : ChunkAdd C ψ) (a : X) (ha : IsClosed {a}) (z : X)
    (hz : z ∈ (C.lam a ha).toPartialMap.domain) (hzc : IsClosed {z}) :
    ψ ((C.lam a ha).toPartialMap.hom ⟨z, hz⟩) = ψ a + ψ z := by
  rw [C.lam_apply a ha z hz, hψ ⟨secL a ha z, hz⟩ (secL_isClosed a ha z hzc),
    secL_apply_fst (sX := X ↘ Spec (.of k)) a ha z, secL_apply_snd (sX := X ↘ Spec (.of k)) a ha z]

/-- `ψ` is rigid at the outputs of the law: a closed point with the same value is that output. -/
def ChunkRigid (C : StrictChunk (X ↘ Spec (.of k))) (ψ : X → A) : Prop :=
  ∀ (a : X) (ha : IsClosed {a}) (z : X) (hz : z ∈ (C.lam a ha).toPartialMap.domain), IsClosed {z} →
    ∀ y : X, IsClosed {y} → ψ y = ψ ((C.lam a ha).toPartialMap.hom ⟨z, hz⟩) →
      y = (C.lam a ha).toPartialMap.hom ⟨z, hz⟩

lemma lamB_congr (C : StrictChunk (X ↘ Spec (.of k))) {u v : X} (hu : IsClosed {u}) (hv : IsClosed {v})
    (e : u = v) : C.lamB u hu = C.lamB v hv := by
  subst e; rfl

end PicH

end RamanujanPetersson.JacComplete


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

theorem finiteType_chartRing (hx : Transcendental k x) {A : Finset k} (hA : A.Nonempty) :
    Algebra.FiniteType k (chartRing x A) := by
  classical
  obtain ⟨c0, hc0⟩ := hA
  exact (Subalgebra.fg_iff_finiteType _).mp (fg_chartRing hx hc0)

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

/-- `B_{c} ≃ₐ[K]` the `x'`-integers of the chart synonym. -/
noncomputable def rfinSynEquiv : JacSym.chartRing (algebraMap K[X] F X) {c} ≃ₐ[K]
    (integralClosure K[X] (SynF K F c)).restrictScalars K :=
  ((synEquiv K F c).subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (chartRing_map_synEquiv c))

theorem rfinSynEquiv_coe (y : JacSym.chartRing (algebraMap K[X] F X) {c}) :
    ((rfinSynEquiv c y : (integralClosure K[X] (SynF K F c)).restrictScalars K) : SynF K F c) =
      synEquiv K F c y := rfl

end RfinSyn

end RamanujanPetersson.JacComplete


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

theorem ratK_algebraMap (p : Fq[X]) :
    ratK Fq Ω (algebraMap Fq[X] (RatFunc Fq) p) =
      algebraMap (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) (p.map (algebraMap Fq (kbar Fq Ω))) := by
  have h := ratK_div Fq Ω p 1
  rwa [map_one, div_one, Polynomial.map_one, map_one, div_one] at h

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

/-- `ρ` acting on `O_∞(K)`. -/
noncomputable def oinfMap (ρ : K →+* K) : Oinf K →+* Oinf K :=
  (ratFr ρ).restrict (Oinf K) (Oinf K) fun _ hz => ratFr_mem_Oinf ρ hz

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

/-- `ρ` acting on `O_∞`. -/
noncomputable def oinfHom (ρ : K →+* K') : Oinf K →+* Oinf K' :=
  (ratHom ρ).restrict (Oinf K) (Oinf K') fun _ hz => ratHom_mem_Oinf ρ hz

theorem coe_oinfHom (ρ : K →+* K') (z : Oinf K) : ((oinfHom ρ z : Oinf K') : RatFunc K') = ratHom ρ z :=
  RingHom.coe_restrict_apply _ _ _ _ _

variable (ψ : L →+* L') (ρ : K →+* K') (hc : ∀ c, ψ (algebraMap K L c) = algebraMap K' L' (ρ c))
  (hx : ψ (algebraMap K[X] L X) = algebraMap K'[X] L' X)

include hc hx

theorem gen_comp_oinf : (algebraMap (Oinf K') L').comp (oinfHom ρ) = ψ.comp (algebraMap (Oinf K) L) := by
  refine RingHom.ext fun z => ?_
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply (Oinf K') (RatFunc K') L',
    IsScalarTower.algebraMap_apply (Oinf K) (RatFunc K) L z]
  exact RingHom.congr_fun (gen_comp_rat ψ ρ hc hx) (z : RatFunc K)

end Gen

section Lev

end Lev

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_DegPoly_Data =====
section

/-!
# Degree polynomiality, part 2: (D2) in `DegreeData` form (unit S4-DegPoly, L37)

For `R = ℤ[X]` (where `c F` is the class of `F(π_J)^* D` and `deg F` the degree of `F(π_J)`), the quadratic-relation
data of `Def_RP_DegPoly` gives the fields `deg_one`, `deg_natCast` and `deg_poly` of `JacAlg.DegreeData`.
`degreeDataOfQuad` assembles a `DegreeData` from that data together with (D1) multiplicativity and (D3).
-/

set_option autoImplicit false

namespace RamanujanPetersson.DegPoly

open Polynomial RamanujanPetersson.JacAlg

variable {A : Type*} [AddCommGroup A] {M : Type*} [AddCommGroup M] {g : ℕ}

/-- (D2), first half, in the exact shape of the field `DegreeData.deg_poly`. -/
theorem deg_poly_zsmul (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ) (c : ℤ[X] → M) (deg : ℤ[X] → ℕ)
    (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ F, I (fun _ => c F) = deg F * I (fun _ => c 1))
    (hquad : ∀ F G : ℤ[X], ∃ e : M, ∀ n : ℤ,
      c (n * F + G) - (n ^ 2 • c F + n • e + c G) ∈ numKer I)
    (F G : ℤ[X]) : ∃ P : ℚ[X], P.natDegree ≤ 2 * g ∧
      ∀ n : ℤ, (deg (n • F + G) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨P, h1, h2⟩ := deg_poly_of_quad I c deg hD hproj hquad F G
  exact ⟨P, h1, fun n => by rw [zsmul_eq_mul]; exact h2 n⟩

/-- **L37 output.** A `DegreeData` from the quadratic-relation data ((D2) and `deg 1 = 1`), multiplicativity and
(D3). -/
def degreeDataOfQuad (π : Module.End ℤ A) (g p : ℕ) (I : MultilinearMap ℤ (fun _ : Fin g => M) ℤ)
    (c : ℤ[X] → M) (deg : ℤ[X] → ℕ) (hD : I (fun _ => c 1) ≠ 0)
    (hproj : ∀ F, I (fun _ => c F) = deg F * I (fun _ => c 1))
    (hquad : ∀ F G : ℤ[X], ∃ e : M, ∀ n : ℤ,
      c (n * F + G) - (n ^ 2 • c F + n • e + c G) ∈ numKer I)
    (hzero : c 0 ∈ numKer I)
    (deg_mul : ∀ F G : ℤ[X], deg (F * G) = deg F * deg G)
    (deg_eq_zero_iff : ∀ F : ℤ[X], deg F = 0 ↔ (LinearMap.ker (aeval π F) : Set A).Infinite)
    (deg_eq_card_ker : ∀ F : ℤ[X], ¬ (p : ℤ) ∣ F.coeff 0 →
      deg F = Nat.card (LinearMap.ker (aeval π F))) :
    DegreeData π g p where
  deg := deg
  deg_one := deg_one_of_proj I c deg hD hproj
  deg_mul := deg_mul
  deg_natCast := deg_natCast_of_quad I c deg hD hproj hquad hzero
  deg_poly := deg_poly_zsmul I c deg hD hproj hquad
  deg_eq_zero_iff := deg_eq_zero_iff
  deg_eq_card_ker := deg_eq_card_ker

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

lemma locallyFinite_ord (f : X.functionField) (z : X) :
    ∃ t ∈ 𝓝 z, (t ∩ Function.support (fun z => Scheme.ord f z)).Finite := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have : Nonempty U := ⟨⟨z, hzU⟩⟩
  exact ⟨U, U.isOpen.mem_nhds hzU, finite_support_ord_inter hU f⟩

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

variable {S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)

/-- E1': into a target satisfying the valuative existence criterion, a partial map from a locally factorial
integral `X` is defined at every point of codimension at most one. -/
theorem mem_domain_of_coheight_le_one [IsIntegral X] [IsLocallyNoetherian X] [LocallyOfFiniteType sY]
    (hY : ValuativeCriterion.Existence sY) (f : X.PartialMap Y) (hf : f.hom ≫ sY = f.domain.ι ≫ sX)
    {z : X} (hz : coheight z ≤ 1) [UniqueFactorizationMonoid (X.presheaf.stalk z)] :
    z ∈ f.toRationalMap.domain := by
  rcases lt_or_eq_of_le hz with h0 | h1
  · have hmax : IsMax z := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp h0)
    have hgz : genericPoint X ⤳ z := (genericPoint_spec X).specializes trivial
    have hzg : z ⤳ genericPoint X := hmax (show z ≤ genericPoint X from hgz)
    rw [(inseparable_iff_specializes_and.mpr ⟨hzg, hgz⟩).eq]
    exact genericPoint_mem_domain f
  · exact mem_domain_of_coheight_eq_one sX sY hY f hf h1

end

section

end

end RamanujanPetersson.JacDivisors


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

/-- Proper with one finite fibre, over an integral locally Noetherian base (generic flatness). -/
theorem goodNbhd_of_isProper {Z Y : Scheme.{u}} (p : Z ⟶ Y) [IsProper p] [IsIntegral Y]
    [IsLocallyNoetherian Y] (y : Y) (hy : (p ⁻¹' {y}).Finite) : GoodNbhd p := by
  obtain ⟨V, hyV, hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton p y hy
  haveI := hV
  haveI : Nonempty V := ⟨⟨y, hyV⟩⟩
  haveI : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
  exact GoodNbhd.of_isPullback (isPullback_morphismRestrict p V).flip
    (goodNbhd_of_isFinite (p ∣_ V))

end RamanujanPetersson.IntersectA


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

/-- (a) Finitely many points of a group scheme lie in one affine open. -/
theorem exists_affine_mem [GrpObj A] [IsAlgClosed k] [LocallyOfFiniteType A.hom]
    [IrreducibleSpace A.left] (S : Finset A.left) :
    ∃ V : A.left.affineOpens, ∀ x ∈ S, x ∈ (V : A.left.Opens) := by
  obtain ⟨x0⟩ : Nonempty A.left := inferInstance
  obtain ⟨_, ⟨V0, hV0, rfl⟩, hx0, -⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x0) isOpen_univ
  have hD : IsClosed (V0 : Set A.left)ᶜ := V0.isOpen.isClosed_compl
  have hne : (V0 : Set A.left)ᶜ ≠ Set.univ := by
    intro h
    have h1 : x0 ∈ (V0 : Set A.left)ᶜ := h ▸ Set.mem_univ x0
    exact h1 hx0
  obtain ⟨a, ha⟩ := exists_good A S _ hD hne
  have := isIso_translL A a
  refine ⟨⟨(transl A a).left ⁻¹ᵁ V0, hV0.preimage_of_isIso _⟩, fun x hx => ?_⟩
  have := ha x hx
  simpa using this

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

/-- O3b: the generator and the multiplier for `finrank_quot_mul`. -/
theorem exists_gen_quot (k : Type*) [Field k] [Infinite k] [Algebra k R] [IsDomain R]
    (I' X : Ideal R) [Module.Finite k (R ⧸ X)]
    (hloc : ∀ m : Ideal R, m.IsMaximal → X ≤ m → LocPrinAt I' m) :
    ∃ u ∈ I', ∃ s, IsUnit (Ideal.Quotient.mk X s) ∧ ∀ y ∈ I', s * y ∈ span ({u} : Set R) := by
  obtain ⟨u, hu, s, hs, hsu⟩ := exists_gen k I' _ (finite_maximal_of_finite k X)
    (fun m hm => hm.1) (fun m hm => hloc m hm.1 hm.2)
  exact ⟨u, hu, s, isUnit_mk_of_forall (fun m hm hXm => hs m ⟨hm, hXm⟩), hsu⟩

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

/-- O5 (Serre, easy direction): over a regular local ring every finite module has finite
projective dimension (induction on the number of generators of `m`). -/
theorem exists_hasPDLT_of_spanFinrank : ∀ (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    (maximalIdeal R).spanFinrank = d → ∀ (M : ModuleCat.{u} R), Module.Finite R M →
      ∃ n : ℕ, HasProjectiveDimensionLT M n := by
  intro d
  induction d with
  | zero =>
    intro R _ _ h M _
    have hb : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp h
    let := ((isField_iff_maximalIdeal_eq).mpr hb).toField
    have : Module.Free R M := Module.Free.of_divisionRing R M
    have : Projective M := ModuleCat.projective_of_free (Module.Free.chooseBasis R M)
    exact ⟨1, inferInstance⟩
  | succ d ih =>
    intro R _ _ h M _
    obtain ⟨x, hx, hx2⟩ := exists_mem_maximalIdeal_not_mem_sq (R := R) (by omega)
    have : IsLocalRing (R ⧸ span {x}) := isLocalRing_quotient_span hx
    obtain ⟨hreg, hcard⟩ := isRegularLocalRing_quotient hx hx2
    have := hreg
    have hx0 : x ≠ 0 := fun h0 => hx2 (h0 ▸ zero_mem _)
    have hxR : IsSMulRegular R x := IsSMulRegular.of_ne_zero hx0
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R M
    have hS := LinearMap.shortExact_shortComplexKer hf
    have hxK : IsSMulRegular (LinearMap.ker f) x := IsSMulRegular.of_ne_zero hx0
    have : Module.Finite (R ⧸ span {x}) (QuotSMulTop x (LinearMap.ker f)) :=
      Module.Finite.of_restrictScalars_finite R _ _
    obtain ⟨m, hm⟩ := ih (R ⧸ span {x}) (by omega)
      (ModuleCat.of (R ⧸ span {x}) (QuotSMulTop x (LinearMap.ker f))) inferInstance
    have h1 : HasProjectiveDimensionLT
        (ModuleCat.of (R ⧸ span {x}) (QuotSMulTop x (LinearMap.ker f))) (m + 1) :=
      hasProjectiveDimensionLT_of_ge _ m (m + 1) (by omega)
    have := hasPDLT_restrict hxR m _ h1
    have h3 : HasProjectiveDimensionLT (ModuleCat.of R (QuotSMulTop x (LinearMap.ker f))) (m + 2) :=
      hasProjectiveDimensionLT_of_iso (restrictOfIso (span {x}) (QuotSMulTop x (LinearMap.ker f))
        (fun r q => Module.IsTorsionBy.mk_smul (Module.isTorsionBy_quotient_element_smul _ x) r q)) _
    have h3' := (projectiveDimension_le_iff _ (m + 1)).mpr h3
    have h4 := ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular
      (ModuleCat.of R (LinearMap.ker f)) x hxK hx
    have h5 := h4.symm.trans_le h3'
    have h6 : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (m + 1) :=
      projectiveDimension_lt_iff.mp (ENat.WithBot.add_one_le_natCast_iff.mp h5)
    have : Projective (ModuleCat.of R P) := ModuleCat.projective_of_free (Module.Free.chooseBasis R P)
    exact ⟨m + 2, hS.hasProjectiveDimensionLT_X₃ (m + 1) h6
      (hasProjectiveDimensionLT_of_ge (ModuleCat.of R P) 1 (m + 2) (by omega))⟩

end RamanujanPetersson.JacDivisors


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

/-- The fibre of the pencil family over the `l`-point of `𝔸¹_S` is the closed subscheme `J`. -/
theorem isPullback_fibre (g : Γ(X, O)) [QuasiCompact (gam C O g)] (l : Γ(S, ⊤))
    (J : X.IdealSheafData) (m : J.subscheme ⟶ (COo C O).toScheme)
    (hm : m ≫ ιCO C O = J.subschemeι)
    (hg : m.appTop (gCO C O g) = (J.subschemeι ≫ π).appTop l)
    (H : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.1 ∧ ∃ a h : Γ(X, W),
      J.ideal W ≤ Ideal.span {h} ⊔ C.ideal W ∧
      (ιCO C O).app W a * (COo C O).toScheme.presheaf.map (homOfLE le_top).op
        (gCO C O g - (ιCO C O ≫ π).appTop l) = (ιCO C O).app W h) :
    IsPullback (m ≫ (gam C O g).toImage) (J.subschemeι ≫ π) (famL π C O g) (ptL l) := by
  have h1 : J.subschemeι ≫ secL π l = (m ≫ (gam C O g).toImage) ≫ (gam C O g).imageι := by
    rw [Category.assoc, Scheme.Hom.toImage_imageι]
    refine AffineSpace.hom_ext ?_ ?_
    · simp only [Category.assoc, secL_prL, gam_prL, hm, Category.comp_id]
    · intro i
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        CommRingCat.comp_apply, secL, gam, AffineSpace.homOfVector_appTop_coord,
        AffineSpace.homOfVector_appTop_coord, hg, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h2 : (gam C O g).imageι.ker.comap (secL π l) = J.subschemeι.ker := by
    simp only [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
    refine le_antisymm ?_ ?_
    · rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      conv_rhs => rw [← Scheme.IdealSheafData.ker_subschemeι J]
      rw [Scheme.IdealSheafData.map_ker, h1, Category.assoc, Scheme.Hom.toImage_imageι]
      exact Scheme.Hom.le_ker_comp _ _
    · choose W hxW a h hJ hid using H
      refine Scheme.IdealSheafData.le_of_iSup_eq_top W ?_ fun x => ?_
      · exact top_le_iff.mp fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hxW y⟩
      refine (hJ x).trans (sup_le ?_ ?_)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        have hle : (W x).1 ≤ secL π l ⁻¹ᵁ (prL X ⁻¹ᵁ (W x).1) :=
          le_of_eq (by rw [← Scheme.Hom.comp_preimage, secL_prL] <;> rfl)
        have hE := appLE_mem_comap _ (secL π l) ⟨prL X ⁻¹ᵁ (W x).1, (W x).2.preimage _⟩ (W x) hle
          (mem_ker_gam π C O g l (W x) (a x) (h x) (hid x))
        have eA : ∀ r : Γ(X, (W x).1), (secL π l).appLE _ (W x).1 hle ((prL X).app (W x).1 r) = r := by
          intro r
          rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
            appLE_congr_hom (secL_prL π l)]
          change (X.presheaf.map (homOfLE (le_refl (W x).1)).op) r = r
          first
          | (rw [show (homOfLE (le_refl (W x).1)).op = 𝟙 (Opposite.op (W x).1) from rfl,
              CategoryTheory.Functor.map_id]; rfl)
          | exact congrArg (fun φ => (ConcreteCategory.hom φ) r)
              (X.presheaf.map_id (Opposite.op (W x).1))
        have eM : ∀ y : Γ(Ln X, ⊤), (secL π l).appLE _ (W x).1 hle
            ((Ln X).presheaf.map (homOfLE le_top).op y) =
            X.presheaf.map (homOfLE le_top).op ((secL π l).appTop y) := by
          intro y
          rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
          rfl
        have eT : (secL π l).appTop (AffineSpace.coord X PUnit.unit - (prL X ≫ π).appTop l) = 0 := by
          rw [map_sub, secL, AffineSpace.homOfVector_appTop_coord, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, ← Category.assoc, AffineSpace.homOfVector_over,
            Category.id_comp, sub_self]
        rw [map_sub, map_mul, eA, eA, eM, eT, map_zero, mul_zero, zero_sub] at hE
        exact (neg_mem_iff).mp hE
      · calc C.ideal (W x) ≤ ((C.comap (prL X)).comap (secL π l)).ideal (W x) :=
              le_of_eq (by rw [← Scheme.IdealSheafData.comap_comp, secL_prL,
                Scheme.IdealSheafData.comap_id])
          _ ≤ _ := Scheme.IdealSheafData.le_def.mp
              (Scheme.IdealSheafData.comap_mono (secL π l) (comap_prL_le_ker C O g)) (W x)
  exact (isPullback_of_isClosedImmersion J.subschemeι (gam C O g).imageι
    (m ≫ (gam C O g).toImage) (secL π l) h1 h2).flip.paste_vert (isPullback_secL π l)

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

section Graph
variable {X S : Scheme.{u}} (π : X ⟶ S) (C : X.IdealSheafData) (O : X.Opens)

/-- Flatness of the pencil family at the image of `x ∈ C ∩ O`, when the germ of `g - l` at `x`
is a non-zero-divisor in the maximal ideal. -/
theorem flat_famL [IsAffine S] {K : Type u} [Field K] (σ : K ≃+* Γ(S, ⊤)) (g : Γ(X, O))
    [QuasiCompact (gam C O g)] (l : K) (x : (COo C O).toScheme)
    (hy : ∀ b : (COo C O).toScheme.presheaf.stalk x,
      (COo C O).toScheme.presheaf.germ ⊤ x trivial
        (gCO C O g - (ιCO C O ≫ π).appTop (σ l)) * b = 0 → b = 0)
    (hm : (COo C O).toScheme.presheaf.germ ⊤ x trivial
        (gCO C O g - (ιCO C O ≫ π).appTop (σ l)) ∈ IsLocalRing.maximalIdeal _) :
    ((famL π C O g).stalkMap ((gam C O g).toImage x)).hom.Flat := by
  have hq : (gam C O g).toImage ≫ famL π C O g = gam C O g ≫ AffineSpace.map PUnit.{u+1} π := by
    rw [famL, Scheme.Hom.toImage_imageι_assoc]
  let e : K[X] ≃+* Γ(Ln S, ⊤) := (Polynomial.mapEquiv σ).trans (lineEquiv S)
  have he : e (Polynomial.X - Polynomial.C l) =
      AffineSpace.coord S PUnit.unit - (prL S).appTop (σ l) := by
    change lineEquiv S ((Polynomial.X - Polynomial.C l).map (σ : K →+* Γ(S, ⊤))) = _
    rw [lineEquiv_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rfl
  have hγ : ((gam C O g).toImage ≫ famL π C O g).appTop (e (Polynomial.X - Polynomial.C l)) =
      gCO C O g - (ιCO C O ≫ π).appTop (σ l) := by
    rw [he, map_sub, hq]
    congr 1
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord, gam,
        AffineSpace.homOfVector_appTop_coord]
    · have h2 : (gam C O g ≫ AffineSpace.map PUnit.{u+1} π) ≫ prL S = ιCO C O ≫ π := by
        simp [AffineSpace.map_over]
      rw [← h2, Scheme.Hom.comp_appTop _ (prL S), CommRingCat.comp_apply]
  have hflat : (((gam C O g).toImage ≫ famL π C O g).stalkMap x).hom.Flat := by
    refine stalkMap_flat_of_stalk _ ⊤ (isAffineOpen_top _) x trivial ?_
    letI := ((((gam C O g).toImage ≫ famL π C O g).stalkMap x).hom.comp
      ((Ln S).presheaf.germ ⊤ _ trivial).hom).toAlgebra
    have halg : algebraMap Γ(Ln S, ⊤) _ (e (Polynomial.X - Polynomial.C l)) =
        (COo C O).toScheme.presheaf.germ ⊤ x trivial (gCO C O g - (ιCO C O ≫ π).appTop (σ l)) := by
      change (((gam C O g).toImage ≫ famL π C O g).stalkMap x)
        ((Ln S).presheaf.germ ⊤ _ trivial (e (Polynomial.X - Polynomial.C l))) = _
      exact (Scheme.Hom.germ_stalkMap_apply ((gam C O g).toImage ≫ famL π C O g) ⊤ x trivial
        _).trans (congrArg ((COo C O).toScheme.presheaf.germ ⊤ x trivial) hγ)
    exact flat_of_poly e l (fun b hb => hy b (halg ▸ hb)) (halg ▸ hm)
  rw [Scheme.Hom.stalkMap_comp] at hflat
  have key : (famL π C O g).stalkMap ((gam C O g).toImage x) =
      ((famL π C O g).stalkMap ((gam C O g).toImage x) ≫ (gam C O g).toImage.stalkMap x) ≫
        inv ((gam C O g).toImage.stalkMap x) := by
    simp
  rw [key, CommRingCat.hom_comp]
  exact RingHom.Flat.comp hflat (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _))

end Graph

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

theorem exists_basicOpen_flat_stalk {X Y : Scheme.{u}} (p : X ⟶ Y) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (p ⁻¹ᵁ U)) (hfin : (p.app U).hom.Finite)
    [IsNoetherianRing Γ(Y, U)] (y : Y) (hy : y ∈ U)
    (hflat : ∀ x, p x = y → (p.stalkMap x).hom.Flat) :
    ∃ b : Γ(Y, U), y ∈ Y.basicOpen b ∧ ∀ x, p x ∈ Y.basicOpen b → (p.stalkMap x).hom.Flat := by
  letI := (p.app U).hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, p ⁻¹ᵁ U) := hfin
  have hcomap : ∀ x (hx : p x ∈ U), (hV.primeIdealOf ⟨x, hx⟩).asIdeal.comap
      (algebraMap Γ(Y, U) Γ(X, p ⁻¹ᵁ U)) = (hU.primeIdealOf ⟨p x, hx⟩).asIdeal := by
    intro x hx
    have h := IsAffineOpen.comap_primeIdealOf_appLE (f := p) U hU (p ⁻¹ᵁ U) hV le_rfl hx
    rw [Scheme.Hom.appLE_eq_app] at h
    exact congrArg PrimeSpectrum.asIdeal h
  have hsub : ∀ (q q' : PrimeSpectrum Γ(X, p ⁻¹ᵁ U)), q' = q →
      Module.Flat Γ(Y, U) (Localization.AtPrime q'.asIdeal) →
      Module.Flat Γ(Y, U) (Localization.AtPrime q.asIdeal) := by
    rintro _ _ rfl h; exact h
  have hfib : ∀ (𝔮 : Ideal Γ(X, p ⁻¹ᵁ U)) [𝔮.IsPrime],
      𝔮.comap (algebraMap Γ(Y, U) Γ(X, p ⁻¹ᵁ U)) = (hU.primeIdealOf ⟨y, hy⟩).asIdeal →
      Module.Flat Γ(Y, U) (Localization.AtPrime 𝔮) := by
    intro 𝔮 _ h𝔮
    let q : PrimeSpectrum Γ(X, p ⁻¹ᵁ U) := ⟨𝔮, inferInstance⟩
    have hxV : hV.fromSpec q ∈ p ⁻¹ᵁ U := by
      rw [← SetLike.mem_coe, ← hV.range_fromSpec]; exact ⟨q, rfl⟩
    have hq : hV.primeIdealOf ⟨hV.fromSpec q, hxV⟩ = q :=
      hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hxV⟩)
    have hpx : p (hV.fromSpec q) = y := by
      have h1 := hcomap _ hxV
      rw [hq] at h1
      have h2 : hU.primeIdealOf ⟨p (hV.fromSpec q), hxV⟩ = hU.primeIdealOf ⟨y, hy⟩ :=
        PrimeSpectrum.ext (h1.symm.trans h𝔮)
      have h3 := congrArg hU.fromSpec h2
      rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h3
    exact hsub q _ hq ((stalkMap_flat_iff p U hU hV _ hxV).mp (hflat _ hpx))
  obtain ⟨b, hb, H⟩ := exists_flat_basicOpen (B := Γ(Y, U)) (M := Γ(X, p ⁻¹ᵁ U))
    (hU.primeIdealOf ⟨y, hy⟩).asIdeal hfib
  refine ⟨b, (mem_basicOpen_iff_primeIdealOf hU y hy b).mpr hb, fun x hx => ?_⟩
  have hxU : p x ∈ U := Y.basicOpen_le b hx
  rw [stalkMap_flat_iff p U hU hV x hxU]
  refine H _ fun hmem => (mem_basicOpen_iff_primeIdealOf hU (p x) hxU b).mp hx ?_
  rw [← hcomap x hxU]
  exact hmem

end Scheme

section Const

end Const

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen6 =====
section

/-!
# S4-IntersectB, file Pen6: transport along isomorphisms (L34, B4)

* `flat_isFinite_len`: a closed subscheme with finite support inside an affine open is finite
  and flat over `k`.
* `len_comap_iso`, `len_comap_iso'`: the length is unchanged by pulling back along an
  automorphism over `Spec k`.
* `assSet_comap_iso`: associated points move with an isomorphism.
(Pullback of ideal sheaves preserves `⊔` for every morphism: Mathlib's
`Scheme.IdealSheafData.comap_sup`.)
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Len

variable {k : Type u} [Field k] (A : Over (Spec (.of k)))

/-- A closed subscheme with finite support inside an affine open is finite and flat over `k`. -/
theorem flat_isFinite_len [LocallyOfFiniteType A.hom] (J : A.left.IdealSheafData)
    (V : A.left.affineOpens) (hV : (J.support : Set A.left) ⊆ V)
    (hfin : (J.support : Set A.left).Finite) :
    Flat (J.subschemeι ≫ A.hom) ∧ IsFinite (J.subschemeι ≫ A.hom) := by
  letI := (algV A V).hom.toAlgebra
  obtain ⟨hmf, -⟩ := len_eq_finrank A J V hV hfin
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
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V)))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]; infer_instance
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(A.left, V) ⧸ J.ideal V)))) := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]; exact hmf
  rw [hg]
  exact ⟨inferInstance, inferInstance⟩

end Len

section AssIso

end AssIso

end RamanujanPetersson.IntersectB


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

/-- **Fibre = primes over.** -/
noncomputable def fiberPrimesEquiv :
    (f ⁻¹' {y}) ≃ primesOver' Γ(X, f ⁻¹ᵁ V) (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
  Equiv.ofBijective _ (fiberPrimes_bijective f hV hU halg y hy)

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

theorem toDual_fst (ev : R →ₐ[k] k) (l : R →ₗ[k] k)
    (hl : ∀ a b : R, ev a = 0 → ev b = 0 → l (a * b) = 0) (r : R) :
    (toDual ev l hl r).fst = ev r := toDualLin_fst ev l r

theorem toDual_snd (ev : R →ₐ[k] k) (l : R →ₗ[k] k)
    (hl : ∀ a b : R, ev a = 0 → ev b = 0 → l (a * b) = 0) (r : R) :
    (toDual ev l hl r).snd = dmap ev l r := toDualLin_snd ev l r

end Der

section Lambda

variable {k S R : Type*} [Field k] [CommRing S] [CommRing R] [IsLocalRing S] [IsLocalRing R]
  [Algebra S R] [IsLocalHom (algebraMap S R)] [Algebra k R]

/-- **Alg-1.** A non-surjective cotangent map gives a nonzero tangent vector killed by `S`. -/
theorem exists_tangent_of_not_le (ev : R →ₐ[k] k) (hm : ∀ r, ev r = 0 → r ∈ maximalIdeal R)
    (hJ : ¬ maximalIdeal R ≤ Ideal.map (algebraMap S R) (maximalIdeal S) ⊔ maximalIdeal R ^ 2) :
    ∃ h : R →ₐ[k] DualNumber k, (∀ r, (h r).fst = ev r) ∧
      (∀ s ∈ maximalIdeal S, (h (algebraMap S R s)).snd = 0) ∧ ∃ r, (h r).snd ≠ 0 := by
  set J := Ideal.map (algebraMap S R) (maximalIdeal S) ⊔ maximalIdeal R ^ 2
  obtain ⟨x, hxm, hxJ⟩ := Set.not_subset.1 hJ
  have hx : x ∉ J.restrictScalars k := hxJ
  obtain ⟨l, hlx, hlJ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hl0 : ∀ y ∈ J, l y = 0 := fun y hy ↦
    LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hlJ (show y ∈ J.restrictScalars k from hy))
  have hl : ∀ a b : R, ev a = 0 → ev b = 0 → l (a * b) = 0 := fun a b ha hb ↦
    hl0 _ (Ideal.mem_sup_right (by
      rw [pow_two]; exact Ideal.mul_mem_mul ((ev_eq_zero_iff ev hm a).1 ha)
        ((ev_eq_zero_iff ev hm b).1 hb)))
  refine ⟨toDual ev l hl, toDual_fst ev l hl, fun s hs ↦ ?_, x, ?_⟩
  · have hsm := algebraMap_mem_maximalIdeal (R := R) hs
    rw [toDual_snd, dmap_apply, (ev_eq_zero_iff ev hm _).2 hsm, map_zero, sub_zero]
    exact hl0 _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hs))
  · rw [toDual_snd, dmap_apply, (ev_eq_zero_iff ev hm _).2 hxm, map_zero, sub_zero]
    exact hlx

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

variable {A}

theorem dφ_val (φ : A ⟶ A) [IsMonHom φ] (t : Tan A) : (dφ φ t).1 = t.1 ≫ φ := rfl

/-- The stalk map `𝒪_{A,e} → k[ε]` of a tangent vector. -/
noncomputable def tvec (t : Tan A) : A.left.presheaf.stalk (pt A 1) ⟶ CommRingCat.of (DualNumber k) :=
  (exists_tvec t).choose

instance (t : Tan A) : IsLocalHom (tvec t).hom := (exists_tvec t).choose_spec.1

theorem tvec_spec (t : Tan A) : Spec.map (tvec t) ≫ A.left.fromSpecStalk (pt A 1) = t.1.left :=
  (exists_tvec t).choose_spec.2

variable (A) in
theorem exists_ev0 : ∃ g : A.left.presheaf.stalk (pt A 1) ⟶ CommRingCat.of k, IsLocalHom g.hom ∧
    Spec.map g ≫ A.left.fromSpecStalk (pt A 1) = (1 : 𝟙_ (Over (Spec (.of k))) ⟶ A).left :=
  exists_stalkLift (R := CommRingCat.of k) (1 : 𝟙_ (Over (Spec (.of k))) ⟶ A).left rfl

variable (A) in
/-- Evaluation at the identity point, `𝒪_{A,e} → k`. -/
noncomputable def ev0 : A.left.presheaf.stalk (pt A 1) ⟶ CommRingCat.of k := (exists_ev0 A).choose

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

theorem tvec_dφ (φ : A ⟶ A) [IsMonHom φ] (t : Tan A) : tvec (dφ φ t) = sharp φ ≫ tvec t := by
  have := isLocalHom_stalkLift φ.left (left_pt_one φ) (tvec t)
  apply stalkLift_injective
  rw [tvec_spec, dφ_val, Over.comp_left, stalkLift_comp φ.left (left_pt_one φ) (tvec t),
    ← Category.assoc, tvec_spec]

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

theorem tvec_of_comp (v : Tan A) {u : DM k (k × k) ⟶ A}
    (U : A.left.presheaf.stalk (pt A 1) ⟶ CommRingCat.of (K2 k)) [IsLocalHom U.hom]
    (hU : Spec.map U ≫ A.left.fromSpecStalk (pt A 1) = u.left) (f : k × k →ₗ[k] k)
    (hv : homOfMap k f ≫ u = v.1) : tvec v = U ≫ mapC k f := by
  have : IsLocalHom (U ≫ mapC k f).hom := by rw [CommRingCat.hom_comp]; infer_instance
  apply stalkLift_injective
  rw [tvec_spec, ← hv, Over.comp_left, Spec.map_comp, Category.assoc, hU]
  rfl

end GroupLaw

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_ThetaCube_Zero =====
section

/-!
# S4-ThetaCube, T8z: the input `hzero` of DegPoly for the theta divisor

* `polyEnd_zero`: `0(π) = 1` (the constant map to the origin).
* `cpull_eq_zero_of_eq_one`: the Cartier pull-back along a constant map `1 ≫ τ_b` is `0`.
* `hzero_Th`: `cTh (polyEnd π 0) ∈ numKer (formTh ..)` (it is the zero cycle).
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

theorem polyEnd_zero (π : A ⟶ A) : IsogDegB.polyEnd π 0 = 1 := by
  have h := IsogDegB.polyEnd_add π 0 0
  rw [add_zero] at h
  simpa using h.symm

end Poly

section Const

end Const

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

end Reg

section Comp

end Comp

section Agree

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **Rational functions regular with equal values at the `K`-points of a nonempty open are equal.** -/
theorem eq_of_kpt {X : Over (Spec (.of K))} [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (G H : X.left.functionField) {V : Set X.left} (hV : IsOpen V) (hne : V.Nonempty)
    (h : ∀ p : 𝟙_ (Over (Spec (.of K))) ⟶ X, p.left (genericPoint _) ∈ V →
      RegAt (p.left (genericPoint _)) G ∧ RegAt (p.left (genericPoint _)) H ∧ fpull p.left G = fpull p.left H) :
    G = H := by
  refine sub_eq_zero.mp (eq_zero_of_kpt (G - H) hV hne fun p hp => ?_)
  obtain ⟨hG, hH, e⟩ := h p hp
  obtain ⟨w, rfl⟩ := (regAt_iff _ _).mp hG
  obtain ⟨v, rfl⟩ := (regAt_iff _ _).mp hH
  refine ⟨w - v, map_sub _ _ _, ?_⟩
  rw [fpull_algebraMap, fpull_algebraMap] at e
  rw [map_sub, e, sub_self]

end Agree

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Hook =====
section

/-!
# S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`

For one translate `x0 ∉ W` and `c G := (polyEnd π G)^* D'` (`cD`):
* `hzero_D`, `hproj_D`, **`hD_D`** (`(D'^g) > 0` by multilinear expansion), `hsym_D` (exact);
* `CubePrincipal P0 x0`: a positive multiple of the cube divisor on `J^3` is principal;
* **`hcube_D`** and **`quad_D`** (the output of `DegPoly.quad_of_cube`), conditional on `CubePrincipal P0 x0`.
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

theorem polyEnd_neg (π : A ⟶ A) (G : ℤ[X]) : IsogDegB.polyEnd π (-G) = (IsogDegB.polyEnd π G)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← IsogDegB.polyEnd_add, neg_add_cancel, polyEnd_zero])

end Poly

section Theta

end Theta

end RamanujanPetersson.ThetaCube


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

/-- Step 1: the identity for all `m ≥ 1` is an identity in `ℤ[ℂˣ]`. -/
theorem onePoly_eq_of_prod_eq (A B : Multiset ℂˣ)
    (h : ∀ m : ℕ, 1 ≤ m →
      (A.map fun a : ℂˣ => 1 - (a : ℂ) ^ m).prod = (B.map fun b : ℂˣ => 1 - (b : ℂ) ^ m).prod) :
    onePoly A = onePoly B := by
  rw [← sub_eq_zero]
  apply eq_zero_of_evPow
  intro m hm
  rw [map_sub, evPow_onePoly, evPow_onePoly, h m hm, sub_self]

end Complex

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

theorem isTateMat_neg {φ : AddMonoid.End G} {M : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ M) : IsTateMat hdiv b1 hb1 (-φ) (-M) := by
  have h' := (isTateMat_zero hdiv b1 hb1).sub hdiv b1 hb1 h
  rwa [zero_sub, zero_sub] at h'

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

theorem unramSet_eq_tower : unramSet S K = unramSet R K := by
  ext L
  exact and_congr Iff.rfl (and_congr Iff.rfl (isUnramifiedSub_iff_tower R S K L))

theorem maxUnram_eq_tower : maxUnram S K = maxUnram R K := by
  rw [maxUnram_eq_sSup, maxUnram_eq_sSup, unramSet_eq_tower R S K]

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

variable (Fq : Type) [Field Fq] [Fintype Fq]

theorem maxUnram_rfin (F : Type) [Field F] [Algebra Fq[X] F] :
    maxUnram (FunctionField.ringOfIntegers Fq F) F = maxUnram Fq[X] F :=
  have : Algebra.IsIntegral Fq[X] (FunctionField.ringOfIntegers Fq F) :=
    integralClosure.AlgebraIsIntegral
  maxUnram_eq_tower Fq[X] (FunctionField.ringOfIntegers Fq F) F

end Apps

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

end ClassSum

section Higman

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]

variable {ρ : Representation R G P} {σ : Representation R G Q}

lemma isEquivariant_iff {f : P →ₗ[R] Q} :
    IsEquivariant ρ σ f ↔ ∀ g x, f (ρ g x) = σ g (f x) :=
  ⟨fun h => h.apply, fun h g => LinearMap.ext fun x => h g x⟩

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

theorem eRep_apply (h : Gf) (c : Z1 (regRep Λ π) Γ) (g : Γ) :
    (eRep π Γ h c : Γ → MonoidAlgebra Λ Gf) g = (c : Γ → MonoidAlgebra Λ Gf) g * single h⁻¹ 1 := rfl

/-- **E2(a)**: `E = Z¹(Γ; Λ[Gf])` is `Λ`-free (given `H² = 0` and finiteness of `E`). -/
theorem free_E [IsLocalRing Λ] [Finite Λ] [Finite Gf] {ϖ : Λ} (hϖ : maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ}
    (hn : ϖ ^ n = 0) (hn' : ∀ m < n, ϖ ^ m ≠ 0) {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
    (hall : H2All Λ G Γ l N) (hπ : IsOpen (π.ker : Set G)) [Module.Finite Λ (Z1 (regRep Λ π) Γ)] :
    Module.Free Λ (Z1 (regRep Λ π) Γ) := by
  haveI := finite_A Λ Gf
  refine free_of_torsion hϖ hn fun m hm z hz => ?_
  have hzv : ∀ g, (z : Γ → MonoidAlgebra Λ Gf) g ∈ (smulRep π ϖ).toSubmodule := fun g => by
    have h1 : ϖ ^ m • (z : Γ → MonoidAlgebra Λ Gf) g = 0 := by
      rw [← coe_smul_Z1, hz]
      rfl
    obtain ⟨b, hb⟩ := exists_smul_of_pow_smul hϖ (hn' m hm) _ h1
    exact ⟨b, by simp [hb]⟩
  obtain ⟨c, hc⟩ := lift_of_values (regRep Λ π) (regRep Λ π) Γ hall (nsmul_eq_zero_of_cast hΛ)
    (isOpen_regRep_ker π hπ) (LinearMap.lsmul Λ (MonoidAlgebra Λ Gf) ϖ) (fun g a => by simp)
    (smulRep π ϖ) (fun a => ⟨a, rfl⟩) (fun w hw => hw) z hzv
  refine ⟨c, Subtype.ext (funext fun g => ?_)⟩
  rw [coe_smul_Z1, ← hc g]
  rfl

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

theorem phi0_inv (h : Gf) : phi0 π Γ τ ∘ₗ ((eRep π Γ).tprod τ) h = phi0 π Γ τ := by
  refine TensorProduct.ext' fun c m => Subtype.ext (funext fun g => ?_)
  rw [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul, phi0_tmul, phi0_tmul,
    eRep_apply, map_mul, Module.End.mul_apply, Representation.asAlgebraHom_single_one]
  have hinv : τ h⁻¹ (τ h m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [hinv]

/-- Balancedness: `⟦(c · a) ⊗ m⟧ = ⟦c ⊗ (a · m)⟧` in `(E ⊗ M)_{Gf}`. -/
theorem mk_eMul_tmul (a : MonoidAlgebra Λ Gf) (D : Z1 (regRep Λ π) Γ) (m : M) :
    Representation.Coinvariants.mk ((eRep (Λ := Λ) π Γ).tprod τ) (eMul π Γ a D ⊗ₜ m) =
      Representation.Coinvariants.mk ((eRep (Λ := Λ) π Γ).tprod τ) (D ⊗ₜ τ.asAlgebraHom a m) := by
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    have h1 : eMul π Γ (of Λ Gf x) D = eRep π Γ x⁻¹ D := by
      refine Subtype.ext (funext fun g => ?_)
      rw [eMul_apply, eRep_apply, inv_inv, of_apply]
    have hinv : τ x⁻¹ (τ x m) = m := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [h1, Representation.asAlgebraHom_of]
    refine (Representation.Coinvariants.mk_eq_iff _).2
      (Representation.Coinvariants.mem_ker_of_eq x⁻¹ (D ⊗ₜ τ x m) _ ?_)
    rw [Representation.tprod_apply, TensorProduct.map_tmul, hinv]
  | add a b ha hb =>
    simp only [eMul_add, add_tmul, map_add, ha, hb, LinearMap.add_apply, tmul_add]
  | smul r a ha =>
    simp only [eMul_smul, ← smul_tmul', map_smul, ha, LinearMap.smul_apply, tmul_smul]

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

/-- `c ↦ (g ↦ Pi.single i (c g))` on cocycles. -/
def singleZ1 [DecidableEq ι] (i : ι) : Z1 (regRep Λ π) Γ →ₗ[Λ] Z1 (piRep Λ π ι) Γ :=
  z1Map (regRep Λ π) (piRep Λ π ι) Γ (LinearMap.single Λ (fun _ : ι => MonoidAlgebra Λ Gf) i)
    (single_regRep π ι i)

/-- The cocycle `g ↦ (c_i g)_i` assembled from a finite family of cocycles. -/
def assemble [Fintype ι] [DecidableEq ι] (c : ι → Z1 (regRep Λ π) Γ) : Z1 (piRep Λ π ι) Γ :=
  ∑ i, singleZ1 π Γ ι i (c i)

end Pi

section QMap

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

theorem qMap_apply [Fintype M] (f : M → MonoidAlgebra Λ Gf) :
    qMap τ f = ∑ m : M, τ.asAlgebraHom (f m) m := by
  rw [qMap, LinearMap.sum_apply]
  rfl

theorem qMap_equiv [Fintype M] (g : G) (f : M → MonoidAlgebra Λ Gf) :
    qMap τ (piRep Λ π M g f) = (τ.comp π) g (qMap τ f) := by
  rw [qMap_apply, qMap_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => act_single_mul τ (π g) (f m) m

theorem qMap_single [Fintype M] [DecidableEq M] (m : M) : qMap τ (Pi.single m 1) = m := by
  rw [qMap_apply, Fintype.sum_eq_single m fun m' hm' => by
    rw [Pi.single_eq_of_ne hm', map_zero, LinearMap.zero_apply], Pi.single_eq_same, map_one,
    Module.End.one_apply]

/-- `K = ker qMap`, a subrepresentation of `M → Λ[Gf]`. -/
def qKer [Fintype M] : Subrepresentation (piRep Λ π M) :=
  kerRep (piRep Λ π M) (τ.comp π) (qMap τ) (qMap_equiv π τ)

theorem mem_qKer [Fintype M] (f : M → MonoidAlgebra Λ Gf) : f ∈ (qKer π τ).toSubmodule ↔ qMap τ f = 0 :=
  LinearMap.mem_ker

end QMap

section Comb

variable {ι ι' : Type} [Fintype ι]

theorem combMap_apply (v : ι → ι' → MonoidAlgebra Λ Gf) (d : ι → MonoidAlgebra Λ Gf) (j : ι') :
    combMap v d j = ∑ i, d i * v i j := by
  rw [combMap, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

theorem combMap_equiv (v : ι → ι' → MonoidAlgebra Λ Gf) (g : G) (d : ι → MonoidAlgebra Λ Gf) :
    combMap v (piRep Λ π ι g d) = piRep Λ π ι' g (combMap v d) := by
  refine funext fun j => ?_
  rw [combMap_apply, piRep_apply, combMap_apply, regRep_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piRep_apply, regRep_apply, mul_assoc]

theorem combMap_single [DecidableEq ι] (v : ι → ι' → MonoidAlgebra Λ Gf) (i₀ : ι) :
    combMap v (Pi.single i₀ 1) = v i₀ := by
  refine funext fun j => ?_
  rw [combMap_apply, Fintype.sum_eq_single i₀ fun i hi => by rw [Pi.single_eq_of_ne hi, zero_mul],
    Pi.single_eq_same, one_mul]

theorem qMap_combMap {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M) [Fintype M]
    (v : ι → M → MonoidAlgebra Λ Gf) (d : ι → MonoidAlgebra Λ Gf) :
    qMap τ (combMap v d) = ∑ i, τ.asAlgebraHom (d i) (qMap τ (v i)) := by
  simp only [qMap_apply, combMap_apply, map_sum, LinearMap.sum_apply, map_mul, Module.End.mul_apply]
  exact Finset.sum_comm

end Comb

section Iso

variable {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

theorem Theta_apply [Fintype M] (c : M → Z1 (regRep Λ π) Γ) : Theta Λ π Γ M c = ∑ m : M, c m ⊗ₜ m := by
  rw [Theta, LinearMap.sum_apply]
  rfl

theorem Theta_surjective [Fintype M] [DecidableEq M] : Function.Surjective (Theta Λ π Γ M) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul e m =>
    refine ⟨Pi.single m e, ?_⟩
    rw [Theta_apply, Fintype.sum_eq_single m fun m' hm' => by rw [Pi.single_eq_of_ne hm', zero_tmul],
      Pi.single_eq_same]
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, hc, hd]⟩

theorem mk_sum_tmul [Fintype M] (D : Z1 (regRep Λ π) Γ) (f : M → MonoidAlgebra Λ Gf) :
    ∑ m : M, Representation.Coinvariants.mk ((eRep (Λ := Λ) π Γ).tprod τ) (D ⊗ₜ τ.asAlgebraHom (f m) m) =
      Representation.Coinvariants.mk ((eRep (Λ := Λ) π Γ).tprod τ) (D ⊗ₜ qMap τ f) := by
  rw [qMap_apply, tmul_sum, map_sum]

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
variable {ρ : Representation R G P} {σ : Representation R G Q} {τ : Representation R G T}

lemma IsEquivariant.comp_avg {π : Q →ₗ[R] T} (hπ : IsEquivariant σ τ π) (f : P →ₗ[R] Q) :
    π ∘ₗ avg ρ σ f = avg ρ τ (π ∘ₗ f) := by
  ext v
  simp [avg_apply, map_sum, hπ.apply]

lemma IsEquivariant.avg_comp {u : P →ₗ[R] Q} (hu : IsEquivariant ρ σ u) (f : P →ₗ[R] P) :
    avg ρ σ (u ∘ₗ f) = u ∘ₗ avg ρ ρ f := by
  ext v
  simp [avg_apply, map_sum, hu.apply]

lemma IsEquivariant.avg_comp_right {i : Q →ₗ[R] P} (hi : IsEquivariant σ ρ i) (f : P →ₗ[R] T) :
    avg σ τ (f ∘ₗ i) = avg ρ τ f ∘ₗ i := by
  ext v
  simp [avg_apply, hi.apply]

/-- An equivariant retract of a Higman representation is Higman. -/
theorem IsHigman.retract {E : P →ₗ[R] P} (hE : IsHigman ρ E) {i : Q →ₗ[R] P} {r : P →ₗ[R] Q}
    (hi : IsEquivariant σ ρ i) (hr : IsEquivariant ρ σ r) (hri : r ∘ₗ i = LinearMap.id) :
    IsHigman σ (r ∘ₗ E ∘ₗ i) := by
  refine LinearMap.ext fun v => ?_
  have key := hE.apply (i v)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
  calc ∑ h : G, σ h (r (E (i (σ h⁻¹ v)))) = r (∑ h : G, ρ h (E (ρ h⁻¹ (i v)))) := by
        simp [map_sum, hr.apply, hi.apply]
    _ = v := by rw [key]; exact LinearMap.congr_fun hri v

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
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}
variable [Module.Free R P] [Module.Finite R P]

/-- `Tr_R (ρ γ⁻¹ ∘ φ) = ∑_h hsFun E φ (h⁻¹ γ h)`. -/
theorem trace_inv_comp_eq_sum {E : P →ₗ[R] P} (hE : IsHigman ρ E) {φ : P →ₗ[R] P}
    (hφ : IsEquivariant ρ ρ φ) (γ : G) :
    trace R P (ρ γ⁻¹ ∘ₗ φ) = ∑ h : G, hsFun ρ E φ (h⁻¹ * γ * h) := by
  have hsplit : ρ γ⁻¹ ∘ₗ φ = ∑ h : G, (ρ γ⁻¹ ∘ₗ ρ h ∘ₗ φ ∘ₗ E) ∘ₗ ρ h⁻¹ := by
    refine LinearMap.ext fun v => ?_
    simp only [comp_apply, LinearMap.sum_apply]
    conv_lhs => rw [← hE.apply v]
    simp [map_sum, hφ.apply]
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [trace_comp_comm', hsFun, rep_conj_inv]
  rfl

end TraceRel

section Coinv

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {V : Type*} [AddCommGroup V] [Module R V]

/-- The endomorphism of the coinvariants induced by an equivariant endomorphism. -/
noncomputable def coinvMap (θ : Representation R G V) (F : V →ₗ[R] V) (hF : IsEquivariant θ θ F) :
    Representation.Coinvariants θ →ₗ[R] Representation.Coinvariants θ :=
  Representation.Coinvariants.lift θ (Representation.Coinvariants.mk θ ∘ₗ F) fun g =>
    LinearMap.ext fun x => by
      simp [hF.apply, Representation.Coinvariants.mk_self_apply]

end Coinv

section Twisted

end Twisted

section BaseChange

end BaseChange

section Conj

end Conj

end RamanujanPetersson.HattoriStallings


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

variable {G : Type} [Group G] {V0 V1 V2}

variable (ρ0 : Representation R G V0) (ρ1 : Representation R G V1) (ρ2 : Representation R G V2)

theorem triRep_zero : triRep ρ0 ρ1 ρ2 0 = ρ0 := rfl
theorem triRep_one : triRep ρ0 ρ1 ρ2 1 = ρ1 := rfl
theorem triRep_two : triRep ρ0 ρ1 ρ2 2 = ρ2 := rfl

variable [Fintype G]

variable {ρ0 ρ1 ρ2} in
theorem isProj_tri (h0 : IsProj ρ0) (h1 : IsProj ρ1) (h2 : IsProj ρ2) : ∀ i, IsProj (triRep ρ0 ρ1 ρ2 i)
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | _ + 3 => isProj_trivial_punit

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] {N : Type} [AddCommGroup N] [Module k N] (ρ : Representation k G M) (Γ : Subgroup G) [hΓ : Γ.Normal] {S : Type} (ψ : G) (t : S → S) (h : S → Γ)

variable (hρ : IsOpen (ρ.ker : Set G))

/-- Frobenius commutes with `d⁰`. -/
theorem cx0_frob : cx0 ρ Γ S hρ ∘ₗ ρ ψ = frob1 ρ Γ ψ t h ∘ₗ cx0 ρ Γ S hρ :=
  LinearMap.ext fun m => Prod.ext (Subtype.ext (funext fun g => by
    show ρ (g : G) (ρ ψ m) - ρ ψ m = ρ ψ (ρ (conjSub ψ (conj_mem_normal Γ ψ) g : G) m - m)
    rw [map_sub, rho_conjSub])) (funext fun s => by
    show ρ ψ m = ρ ψ (ρ (h s : G) m - (ρ (h s : G) m - m))
    rw [sub_sub_cancel])

end Frob

section Model

end Model

section TriMap

variable {R : Type} [CommRing R] {G : Type} [Group G] {V0 V1 V2 : Type} [AddCommGroup V0] [AddCommGroup V1]
  [AddCommGroup V2] [Module R V0] [Module R V1] [Module R V2]

theorem triMap_equiv {ρ0 : Representation R G V0} {ρ1 : Representation R G V1} {ρ2 : Representation R G V2}
    {f0 : V0 →ₗ[R] V0} {f1 : V1 →ₗ[R] V1} {f2 : V2 →ₗ[R] V2} (h0 : RamanujanPetersson.HattoriStallings.IsEquivariant ρ0 ρ0 f0)
    (h1 : RamanujanPetersson.HattoriStallings.IsEquivariant ρ1 ρ1 f1) (h2 : RamanujanPetersson.HattoriStallings.IsEquivariant ρ2 ρ2 f2) :
    ∀ i, RamanujanPetersson.HattoriStallings.IsEquivariant (triRep ρ0 ρ1 ρ2 i) (triRep ρ0 ρ1 ρ2 i) (triMap f0 f1 f2 i)
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | _ + 3 => fun _ => LinearMap.ext fun _ => rfl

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

end Norm

section Cocycles

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G)

variable [Finite Gf] (S : Subgroup Gf) [Fintype S]

theorem sum_eRep (y : Z1 (regRep Λ π) Γ) (g : Γ) :
    ((∑ s : S, eRep π Γ s y : Z1 (regRep Λ π) Γ) : Γ → MonoidAlgebra Λ Gf) g =
      (y : Γ → MonoidAlgebra Λ Gf) g * nS S := by
  rw [Submodule.coe_sum, Finset.sum_apply, mul_nS]
  rfl

/-- The norm step on cocycles: `x` with `s x - x ∈ ϖE` (`s ∈ S`) is a norm modulo `ϖE`. -/
theorem norm_E [Finite Λ] {ϖ : Λ} {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N)
    (hπ : IsOpen (π.ker : Set G)) (x : Z1 (regRep Λ π) Γ) (hx : ∀ s : S, ∃ z, eRep π Γ s x - x = ϖ • z) :
    ∃ y w, x - ∑ s : S, eRep π Γ s y = ϖ • w := by
  classical
  have := finite_A Λ Gf
  have hz : ∀ g, (x : Γ → MonoidAlgebra Λ Gf) g ∈ (normRep π S ϖ).toSubmodule := fun g =>
    (mem_normSub S ϖ _).2 fun s => by
      obtain ⟨z, hz⟩ := hx s
      exact ⟨(z : Γ → MonoidAlgebra Λ Gf) g,
        congrArg (fun c : Z1 (regRep Λ π) Γ => (c : Γ → MonoidAlgebra Λ Gf) g) hz⟩
  obtain ⟨c, hc⟩ := lift_of_values ((regRep Λ π).prod (regRep Λ π)) (regRep Λ π) Γ hall
    (nsmul_eq_zero_of_cast hΛ) (isOpen_prod_ker π hπ) (psi S ϖ) (psi_equiv π S ϖ) (normRep π S ϖ)
    (psi_mem S ϖ) (psi_surj S ϖ) x hz
  let y := z1Map ((regRep Λ π).prod (regRep Λ π)) (regRep Λ π) Γ (LinearMap.fst Λ _ _) (fun _ _ => rfl) c
  let w := z1Map ((regRep Λ π).prod (regRep Λ π)) (regRep Λ π) Γ (LinearMap.snd Λ _ _) (fun _ _ => rfl) c
  refine ⟨y, w, Subtype.ext (funext fun g => ?_)⟩
  rw [Submodule.coe_sub, Pi.sub_apply, sum_eRep, coe_smul_Z1, ← hc g, psi_apply]
  exact add_sub_cancel_left _ _

end Cocycles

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

/-- `ker d¹ → Z1c`, `(c, b) ↦ (c, b)`. -/
def kerToZ1c : LinearMap.ker (cx1 ρ Γ I hρ) →ₗ[k] Z1c ρ Γ I where
  toFun p := ⟨((p.1.1 : Γ → M), p.1.2), (mem_Z1c ρ Γ I _).2 ⟨p.1.1.2, fun s g hg => by
    have h : ((cx1 ρ Γ I hρ p.1 s : ↥(Γ ⊓ I s) → M)) ⟨g.1, Subgroup.mem_inf.2 ⟨g.2, hg⟩⟩ = 0 := by
      rw [LinearMap.mem_ker.1 p.2]
      rfl
    rw [cx1_apply] at h
    exact sub_eq_zero.1 h⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Z1c → ker d¹`, `(c, b) ↦ (c, b)`. -/
def z1cToKer : Z1c ρ Γ I →ₗ[k] LinearMap.ker (cx1 ρ Γ I hρ) where
  toFun p := ⟨(⟨p.1.1, ((mem_Z1c ρ Γ I _).1 p.2).1⟩, p.1.2), LinearMap.mem_ker.2 (funext fun s =>
    Subtype.ext (funext fun g => by
      rw [cx1_apply]
      exact sub_eq_zero.2 (((mem_Z1c ρ Γ I _).1 p.2).2 s ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩
        (Subgroup.mem_inf.1 g.2).2)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cx0_mem_ker (m : M) : cx0 ρ Γ S hρ m ∈ LinearMap.ker (cx1 ρ Γ I hρ) := by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, cx1_comp_cx0, LinearMap.zero_apply]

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

variable (Λ) in
/-- The Frobenius endomorphism of the perfect complex `PC`. -/
def frobPC : ∀ i, PC Λ π Γ I i →ₗ[Λ] PC Λ π Γ I i :=
  triMap (regRep Λ π ψ) (frob1 (regRep Λ π) Γ ψ t h) (frob2 (regRep Λ π) Γ I ψ t h hI)

end Model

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

variable {G : Type} [Group G] [TopologicalSpace G] {J I' : Subgroup G} {N : ℕ} [NeZero N] {τ : J}
  {M : Type*} [AddCommGroup M]

theorem LocGen.eq_zero (h : LocGen J I' N τ) (hM : ∀ m : M, N • m = 0) (ψ : J → M) (hψc : IsLocallyConstant ψ)
    (hψ : ∀ a b, ψ (a * b) = ψ a + ψ b) (h0 : ψ τ = 0) (j : J) : ψ j = 0 := by
  obtain ⟨θ, -, -, hθ1, -, hgen⟩ := h
  rw [eq_val_nsmul_of_gen hM hθ1 (fun χ hχc hχ => ⟨χ τ, hgen χ hχc hχ⟩) ψ hψc hψ j, h0, nsmul_zero]

theorem LocGen.conj (h : LocGen J I' N τ) (hM : ∀ m : M, N • m = 0) (ψ : J → M) (hψc : IsLocallyConstant ψ)
    (hψ : ∀ a b, ψ (a * b) = ψ a + ψ b) (g : G) (hg : g ∈ I') (hj : g * τ * g⁻¹ ∈ J) :
    ψ ⟨g * τ * g⁻¹, hj⟩ = ψ τ := by
  obtain ⟨θ, -, -, hθ1, hθc, hgen⟩ := h
  have hj' : g⁻¹⁻¹ * (τ : G) * g⁻¹ ∈ J := by rwa [inv_inv]
  have e : (⟨g * τ * g⁻¹, hj⟩ : J) = ⟨g⁻¹⁻¹ * τ * g⁻¹, hj'⟩ :=
    Subtype.ext (by show g * (τ : G) * g⁻¹ = g⁻¹⁻¹ * τ * g⁻¹; rw [inv_inv])
  have hθ : θ ⟨g * τ * g⁻¹, hj⟩ = 1 := by
    rw [e]
    exact (hθc g⁻¹ (I'.inv_mem hg) τ τ.2 hj').trans hθ1
  rw [eq_val_nsmul_of_gen hM hθ1 (fun χ hχc hχ => ⟨χ τ, hgen χ hχc hχ⟩) ψ hψc hψ ⟨g * τ * g⁻¹, hj⟩, hθ,
    one_val_nsmul hM]

/-- Transfer of a `ℤ/N`-valued vanishing statement to every abelian group killed by `N`
(characters `M → ℚ/ℤ`, as in `TameInertia.eq_val_nsmul_of_gen`). -/
theorem sum_eq_zero_of_zmod {H : Type*} [Mul H] [TopologicalSpace H] {T : Type*} [Fintype T] (y : T → H)
    (hR : ∀ χ : H → ZMod N, IsLocallyConstant χ → (∀ a b, χ (a * b) = χ a + χ b) → ∑ t, χ (y t) = 0)
    (hM : ∀ m : M, N • m = 0) (χ : H → M) (hχc : IsLocallyConstant χ)
    (hχ : ∀ a b, χ (a * b) = χ a + χ b) : ∑ t, χ (y t) = 0 := by
  classical
  refine CharacterModule.eq_zero_of_character_apply fun c => ?_
  have hex : ∀ σ, ∃ k : ZMod N, toQCircle N k = c (χ σ) := fun σ =>
    exists_toQCircle_eq N (by rw [← map_nsmul, hM, map_zero])
  let g : AddCircle (1 : ℚ) → ZMod N := fun z => if h : ∃ k, toQCircle N k = z then h.choose else 0
  have hg : ∀ σ, toQCircle N (g (c (χ σ))) = c (χ σ) := fun σ => by
    simp only [g, dif_pos (hex σ)]
    exact (hex σ).choose_spec
  have hgc : IsLocallyConstant (fun σ => g (c (χ σ))) := hχc.comp (fun m => g (c m))
  have hgm : ∀ σ τ, g (c (χ (σ * τ))) = g (c (χ σ)) + g (c (χ τ)) := fun σ τ =>
    toQCircle_injective N (by rw [map_add, hg, hg, hg, hχ, map_add])
  have h0 : ∑ t, g (c (χ (y t))) = 0 := hR _ hgc hgm
  rw [map_sum]
  calc ∑ t, c (χ (y t)) = ∑ t, toQCircle N (g (c (χ (y t)))) :=
        Finset.sum_congr rfl fun t _ => (hg (y t)).symm
    _ = toQCircle N (∑ t, g (c (χ (y t)))) := (map_sum _ _ _).symm
    _ = 0 := by rw [h0, map_zero]

end Gen

section Loc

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

/-- `⟦a⟧ ⊗ m ↦ ⟦a · m⟧`. -/
def gF : AΓ (Λ := Λ) π Γ ⊗[Λ] M →ₗ[Λ] Coinvariants ((τ.comp π).comp Γ.subtype) :=
  TensorProduct.lift (Coinvariants.lift _ (gB0 π Γ τ) (gB0_inv π Γ τ))

theorem gF_mk_tmul (a : MonoidAlgebra Λ Gf) (m : M) :
    gF π Γ τ (Coinvariants.mk _ a ⊗ₜ m) = Coinvariants.mk _ (τ.asAlgebraHom a m) := rfl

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

theorem cokB_apply (w : W) (m : M) :
    cokB f τ w m = Submodule.Quotient.mk (Coinvariants.mk (ρ.tprod τ) (w ⊗ₜ m)) := rfl

end RExact

section Top

end Top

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

theorem lftΓ_mk (ψ : G) (a : MonoidAlgebra Λ Gf) :
    lftΓ π Γ ψ (Coinvariants.mk _ a) = Coinvariants.mk _ (single (π ψ) (1 : Λ) * a) := rfl

end Lft

section Frob

namespace ResHyp

end ResHyp

end Frob

end

end PerfectCx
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

theorem mem_upper_iff_best (hq : QuotFormula R S π) {s : Q} (hs : s ≠ 1) (v : ℚ) :
    s ∈ S.upper v ↔ R.best hπ s ∈ R.upper v := by
  obtain ⟨a, ha1, ha⟩ := S.exists_i_eq hs
  have hta := R.toNat_i_eq S hπ hq hs
  rw [ha, ENat.toNat_coe] at hta
  have hj : ((S.jdx s : ℕ) : ℚ) = (R.restrict π.ker).phi (R.jdx (R.best hπ s)) := by
    rw [jdx, ha, ENat.toNat_coe, Nat.cast_sub ha1]; push_cast; linarith
  rw [S.mem_upper hs, R.mem_upper (R.best_ne_one hπ hs), R.phi_trans S hπ hq _ _ hj]

/-- **Herbrand's theorem**: upper numbering is compatible with quotients, `π(G^v) = Q^v`. -/
theorem map_upper (hq : QuotFormula R S π) (v : ℚ) : (R.upper v).map π = S.upper v := by
  ext s
  rw [Subgroup.mem_map]
  by_cases hs : s = 1
  · subst hs; exact ⟨fun _ => Subgroup.one_mem _, fun _ => ⟨1, Subgroup.one_mem _, map_one π⟩⟩
  rw [R.mem_upper_iff_best S hπ hq hs]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hle := (R.best_spec hπ (π σ)).2 σ (by simp [fib])
    have h1 : σ ≠ 1 := fun h => hs (by rw [h, map_one])
    show ((R.upperIdx v + 1 : ℕ) : ℕ∞) ≤ R.i (R.best hπ (π σ))
    exact le_trans hσ hle
  · intro h; exact ⟨_, h, R.map_best hπ s⟩

end RamFn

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

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

section Quot

variable {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q] (S : RamFn Q) {π : G →* Q}

theorem map_lower_idxR (hπ : Function.Surjective π) (hq : QuotFormula R S π) (v : ℝ) :
    (R.lower (R.idxR v)).map π = S.lower (S.idxR v) := by
  set q : ℚ := min (R.phi (R.idxR v)) (S.phi (S.idxR v))
  have hv : v ≤ (q : ℝ) := by
    rw [Rat.cast_min]
    exact le_min ((R.idxR_le_iff v _).1 le_rfl) ((S.idxR_le_iff v _).1 le_rfl)
  have hR : R.idxR q = R.idxR v := le_antisymm
    ((R.idxR_le_iff _ _).2 (by rw [Rat.cast_min]; exact min_le_left _ _)) (R.idxR_mono hv)
  have hS : S.idxR q = S.idxR v := le_antisymm
    ((S.idxR_le_iff _ _).2 (by rw [Rat.cast_min]; exact min_le_right _ _)) (S.idxR_mono hv)
  have h := R.map_upper S hπ hq q
  rw [upper, upper, ← R.idxR_ratCast, ← S.idxR_ratCast, hR, hS] at h
  exact h

variable {k' W : Type*} [Field k'] [AddCommGroup W] [Module k' W] [FiniteDimensional k' W]
  (ρ' : Representation k' Q W)

theorem codU_comp (hπ : Function.Surjective π) (hq : QuotFormula R S π) (v : ℝ) :
    R.codU (ρ'.comp π) v = S.codU ρ' v := by
  unfold codU
  rw [cod_comp, R.map_lower_idxR S hπ hq v]

/-- Quotient compatibility of the Swan conductor (Serre VI §2): inflation from `Q = G/H` preserves `Sw`,
over any field. -/
theorem swan_comp (hπ : Function.Surjective π) (hq : QuotFormula R S π) :
    R.swan (ρ'.comp π) = S.swan ρ' := by
  have h1 := R.swan_eq_integral (ρ'.comp π) (le_max_left (R.phi R.top : ℝ) (S.phi S.top))
  have h2 := S.swan_eq_integral ρ' (le_max_right (R.phi R.top : ℝ) (S.phi S.top))
  have h : (R.swan (ρ'.comp π) : ℝ) = S.swan ρ' := by
    rw [h1, h2]
    congr 1
    funext v
    exact R.codU_comp S ρ' hπ hq v
  exact_mod_cast h

end Quot

end RamFn

end

end Swan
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

/-- **Finite residue fields at a level containing `𝔽_{q^m}`** have `q^(m*k)` elements. -/
theorem card_quot_levelField {R M : Type} [CommRing R] [Field M] [Algebra R M] [Algebra Fq R] [Algebra Fq M]
    [IsScalarTower Fq R M] {m : ℕ} (hm : 0 < m) {ζ : M} (hζ : IsPrimitiveRoot ζ (Fintype.card Fq ^ m - 1))
    (y : Ideal (integralClosure R M)) [y.IsMaximal] [Finite (integralClosure R M ⧸ y)] :
    ∃ k : ℕ, Nat.card (integralClosure R M ⧸ y) = Fintype.card Fq ^ (m * k) := by
  let φ : levelField Fq M m →+* integralClosure R M :=
    { toFun := fun x => ⟨(x : M), isIntegral_of_mem_levelField (R := R) hm x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc := card_levelField (k0 := Fq) hm hζ
  haveI : Finite (levelField Fq M m) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  letI : Fintype (levelField Fq M m) := Fintype.ofFinite _
  obtain ⟨k, hk⟩ := card_quot_eq_pow φ y
  refine ⟨k, ?_⟩
  rw [hk, ← Nat.card_eq_fintype_card, hc, pow_mul]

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

/-- The lift represents its coset. -/
theorem cosX_mk (t : CosT π Γ I) :
    ((⟨π (cosX π Γ I t), cosX_map_mem t⟩ : Γ.map π) : (Γ.map π) ⧸ cosD π Γ I t.1) = t.2 := by
  by_cases h : t.2 = ((1 : Γ.map π) : (Γ.map π) ⧸ cosD π Γ I t.1)
  · have hx : cosX π Γ I t = 1 := by unfold cosX; rw [if_pos h]
    have he : (⟨π (cosX π Γ I t), cosX_map_mem t⟩ : Γ.map π) = 1 :=
      Subtype.ext (by show π (cosX π Γ I t) = 1; rw [hx, map_one])
    rw [he]
    exact h.symm
  · have hx : cosX π Γ I t = Classical.choose (Subgroup.mem_map.1 (Quotient.out t.2).2) := by
      unfold cosX; rw [if_neg h]
    have hx' : π (cosX π Γ I t) = ((Quotient.out t.2 : Γ.map π) : Gf) := by
      rw [hx]; exact (Classical.choose_spec (Subgroup.mem_map.1 (Quotient.out t.2).2)).2
    have he : (⟨π (cosX π Γ I t), cosX_map_mem t⟩ : Γ.map π) = Quotient.out t.2 := Subtype.ext hx'
    rw [he]
    exact QuotientGroup.out_eq' t.2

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

variable {π Γ I N T}

namespace ResDat

variable (D : ResDat π Γ I N T) {Λ : Type} [CommRing Λ] [Fintype (Γ.map π)]
  [∀ s, Fintype ((Γ ⊓ I s).map π)]

theorem conj_x (c : Z1 (regRep Λ π) Γ) (t : T) :
    single (π (D.x t)) (1 : Λ) * (c : Γ → MonoidAlgebra Λ Gf) (D.sG (D.sh t)) =
      resK π Γ D.ΓH D.hΓH c (D.y t) :=
  calc single (π (D.x t)) (1 : Λ) * (c : Γ → MonoidAlgebra Λ Gf) (D.sG (D.sh t))
      = (c : Γ → MonoidAlgebra Λ Gf) (⟨D.x t, D.hx t⟩ * D.sG (D.sh t) * ⟨D.x t, D.hx t⟩⁻¹) :=
        (cocycle_conj π c ⟨D.x t, D.hx t⟩ (D.sG (D.sh t)) (D.hσπ _)).symm
    _ = resK π Γ D.ΓH D.hΓH c (D.y t) :=
        congrArg (c : Γ → MonoidAlgebra Λ Gf) (Subtype.ext (D.hy t).symm)

end ResDat

end Dat

end

end PerfectCx
end RamanujanPetersson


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

end ValOne

section Sharp

variable {A K : Type*} {L : Type*} {B : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable [Module.Finite A B] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]

/-- **F4.** Sharpness of the trace bound: for `Q0` over `P` there is `y` with
`v_Q(y) ≤ exp (e_Q n + ord_Q (𝔇 Q0))` for every `Q` over `P` and `v_P(Tr y) = exp (n + 1)`. -/
theorem exists_val_trace_eq (P : HeightOneSpectrum A) (Q0 : HeightOneSpectrum B)
    (hQ0 : Q0.asIdeal.LiesOver P.asIdeal) (n : ℤ) :
    ∃ y : L, (∀ Q : HeightOneSpectrum B, Q.asIdeal.LiesOver P.asIdeal →
      Q.valuation L y ≤ exp ((P.asIdeal.ramificationIdx' Q.asIdeal : ℤ) * n +
        ordI Q (differentIdeal A B * Q0.asIdeal))) ∧
      P.valuation K (Algebra.trace K L y) = exp (n + 1) := by
  classical
  have hD : differentIdeal A B ≠ ⊥ := differentIdeal_ne_bot' (L := L) A K B
  have hI : differentIdeal A B * Q0.asIdeal ≠ ⊥ := mul_ne_zero hD Q0.ne_bot
  obtain ⟨x, hx, hTr⟩ := exists_trace_not_mem (A := A) (K := K) (L := L) (B := B) Q0
  have hPw : ∀ p ∈ P.asIdeal, Algebra.trace K L x * algebraMap A K p ∈ (algebraMap A K).range := by
    intro p hp
    have := hQ0
    have hp' : algebraMap A B p ∈ Q0.asIdeal := (Ideal.mem_of_liesOver Q0.asIdeal P.asIdeal p).1 hp
    have hmem : algebraMap A L p * x ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) := by
      rw [mem_dual_one_iff A K B]
      intro δ hδ
      have h3 := hx (δ * algebraMap A B p) (Ideal.mul_mem_mul hδ hp')
      convert h3 using 1
      rw [map_mul, ← IsScalarTower.algebraMap_apply A B L]
      ring
    obtain ⟨r, hr⟩ := trace_mem_of_mem_dual_one hmem
    refine ⟨r, ?_⟩
    rw [hr, IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
      mul_comm]
  have hw1 := val_eq_exp_one_of_mul_mem P hPw hTr
  obtain ⟨ϖ, hϖ⟩ := P.valuation_exists_uniformizer K
  set t : K := ϖ ^ (-n) with ht_def
  have ht : P.valuation K t = exp n := by
    rw [ht_def, map_zpow₀, hϖ, ← exp_zsmul, smul_neg, smul_eq_mul, mul_one, neg_neg]
  refine ⟨algebraMap K L t * x, fun Q hQ => ?_, ?_⟩
  · have := hQ
    have hc : Q.valuation L (algebraMap K L t) =
        exp ((P.asIdeal.ramificationIdx' Q.asIdeal : ℤ) * n) := by
      rw [← HeightOneSpectrum.valuation_liesOver L P Q, ht, ← exp_nsmul, nsmul_eq_mul]
    rw [map_mul, hc, exp_add]
    exact mul_le_mul' le_rfl (val_le_of_mul_mem L hI hx Q)
  · rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, map_mul, ht, hw1, ← exp_add]

end Sharp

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

instance infChart_finite : Module.Finite (Places.Oinf Fq) (infChart Fq L) :=
  IsIntegralClosure.finite (Places.Oinf Fq) (RatFunc Fq) L _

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

end Ext

section Mem

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- Every point of `K_U` lies in an `E`-unramified finite Galois subextension, for `E ⊆ K_U` finite over `K`. -/
theorem exists_unrIn_of_mem (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (hE : E ≤ maxUnram A K) (z : AlgebraicClosure K) (hz : z ∈ maxUnram A K) :
    ∃ L : IntermediateField E (AlgebraicClosure K), UnrIn A E (AlgebraicClosure K) L ∧ z ∈ L := by
  classical
  obtain ⟨M₁, hM₁, hz₁⟩ := (mem_maxUnram_iff A K z).1 hz
  let b := Module.finBasis K E
  let t : Finset (AlgebraicClosure K) := Finset.univ.image (fun i => ((b i : E) : AlgebraicClosure K))
  have hs : ∀ x ∈ t, x ∈ maxUnram A K := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hE (b i).2
  obtain ⟨N, hN, hadj⟩ := exists_unramSet_of_finite A K t hs
  have hEN : E ≤ N := by
    intro x hx
    apply hadj
    show ((⟨x, hx⟩ : E) : AlgebraicClosure K) ∈ IntermediateField.adjoin K (t : Set (AlgebraicClosure K))
    rw [← b.sum_repr ⟨x, hx⟩, IntermediateField.coe_sum]
    refine sum_mem (fun i _ => ?_)
    rw [IntermediateField.coe_smul]
    exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin K _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hM := sup_mem_unramSet A K hM₁ hN
  exact ⟨IntermediateField.extendScalars (hEN.trans le_sup_right),
    unrIn_extendScalars A (hEN.trans le_sup_right) hM, (le_sup_left : M₁ ≤ M₁ ⊔ N) hz₁⟩

end Mem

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

theorem ker_inf_le_blkH {N : ℕ} [NeZero N] (hζ : IsPrimitiveRoot ζ N) :
    π.ker ⊓ fixElt A K ζ ≤ blkH π g ζ hζ := fun x hx =>
  (mem_blkH π g ζ hζ).2 ⟨0, by rw [zpow_zero]; exact hx.1, by rw [zpow_zero, AlgEquiv.one_apply]; exact hx.2⟩

variable [Fintype Gf]

/-- **`H_ω` fixes `𝔽_{q^m}`**: every `τ ∈ H_ω` fixes every `y` with `y ^ (q ^ m) = y`. -/
theorem blkH_fix {q m : ℕ} (hq2 : 2 ≤ q) (hm : 0 < m)
    (hg : ∀ x : maxUnram A K, IsConst q x → g⁻¹ x = x ^ (q ^ m))
    [NeZero ((q ^ m) ^ Fintype.card Gf - 1)] (hζ : IsPrimitiveRoot ζ ((q ^ m) ^ Fintype.card Gf - 1))
    {τ : Pi1 A K} (hτ : τ ∈ blkH π g ζ hζ) {y : maxUnram A K} (hy : y ^ (q ^ m) = y) : τ y = y := by
  obtain ⟨k, -, hk⟩ := (mem_blkH π g ζ hζ).1 hτ
  have hyc : IsConst q y := ⟨m, hm, hy⟩
  have hgi : g⁻¹ ∈ fixElt A K y := by
    show g⁻¹ y = y
    rw [hg y hyc, hy]
  have hgy : g ∈ fixElt A K y := by simpa using inv_mem hgi
  have hgk : (g ^ k) y = y := Subgroup.zpow_mem _ hgy k
  by_cases h0 : y = 0
  · rw [h0, map_zero]
  have hQ1 : 1 ≤ (q ^ m) ^ Fintype.card Gf := Nat.one_le_pow _ _ (pow_pos (by omega) m)
  have hyQ : ∀ j : ℕ, y ^ ((q ^ m) ^ j) = y := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_one]
    | succ j ih => rw [pow_succ, pow_mul, ih, hy]
  have hyr : y ^ ((q ^ m) ^ Fintype.card Gf - 1) = 1 := by
    have e : y ^ ((q ^ m) ^ Fintype.card Gf - 1) * y = 1 * y := by
      rw [← pow_succ, Nat.sub_add_cancel hQ1, hyQ, one_mul]
    exact mul_right_cancel₀ h0 e
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hyr
  rw [← hi, map_pow, hk, ← map_pow, hi]
  exact hgk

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

end LiftHom

section PtLift

end PtLift

section BlkFix

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
variable {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 A K →* Gf) (g : Pi1 A K) (ζ : maxUnram A K)

/-- `x ζ = g⁻¹ ζ`: `x ∈ H_ω ↔ π x = π g⁻¹`. -/
theorem mem_blkH_of_ginv_iff {q m : ℕ} (hq2 : 2 ≤ q) (hm : 0 < m)
    (hg : ∀ x : maxUnram A K, IsConst q x → g⁻¹ x = x ^ (q ^ m))
    [NeZero ((q ^ m) ^ Fintype.card Gf - 1)] (hζ : IsPrimitiveRoot ζ ((q ^ m) ^ Fintype.card Gf - 1))
    {x : Pi1 A K} (hxζ : x ζ = g⁻¹ ζ) : x ∈ blkH π g ζ hζ ↔ π x = π g⁻¹ := by
  have hgx : (g * x) ζ = ζ := by
    rw [AlgEquiv.mul_apply, hxζ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [← (blkH π g ζ hζ).mul_mem_cancel_left (g_mem_blkH π g ζ hζ),
    mem_blkH_of_fix_iff π g ζ hq2 hm hg hζ hgx, map_mul, map_inv, mul_eq_one_iff_inv_eq, eq_comm]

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

variable {Γ : Subgroup A} {Γ' : Subgroup B} {S : Type} (I : S → Subgroup A) (I' : S → Subgroup B)
  (φ : Γ' →* Γ) (hφ : Continuous φ)
  (φs : ∀ s, ↥(Γ' ⊓ I' s) →* ↥(Γ ⊓ I s)) (hφs : ∀ s, Continuous (φs s))

variable (q : M →ₗ[k] N) (hq : ∀ (x : Γ') (m : M), q (ρ (φ x : A) m) = σ (x : B) (q m))
  (hqs : ∀ s (x : ↥(Γ' ⊓ I' s)) (m : M), q (ρ (φs s x : A) m) = σ (x : B) (q m))

variable (f : M →ₗ[k] M) (hf : ∀ (g : A) (m : M), f (ρ g m) = ρ g (f m))
  (f' : N →ₗ[k] N) (hf' : ∀ (g : B) (n : N), f' (σ g n) = σ g (f' n))
  (q' : M →ₗ[k] N) (hq' : ∀ (x : Γ') (m : M), q' (ρ (φ x : A) m) = σ (x : B) (q' m))
  (hqs' : ∀ s (x : ↥(Γ' ⊓ I' s)) (m : M), q' (ρ (φs s x : A) m) = σ (x : B) (q' m))
  (ψ : A) (ψ' : B) (t : S → S) (h : S → Γ) (h' : S → Γ')

theorem frob1_pull [Γ.Normal] [Γ'.Normal]
    (hconj : ∀ x : Γ', (φ (conjSub ψ' (conj_mem_normal Γ' ψ') x) : A) = ψ⁻¹ * (φ x : A) * ψ)
    (hh : ∀ s, φ (h' s) = h s) (hop : ∀ m, q (f (ρ ψ m)) = f' (σ ψ' (q' m))) :
    K1pull ρ σ φ hφ q hq ∘ₗ (K1map ρ ρ Γ f hf ∘ₗ frob1 ρ Γ ψ t h) =
      (K1map σ σ Γ' f' hf' ∘ₗ frob1 σ Γ' ψ' t h') ∘ₗ K1pull ρ σ φ hφ q' hq' :=
  LinearMap.ext fun p => Prod.ext (Subtype.ext (funext fun x => by
    have e : conjSub ψ (conj_mem_normal Γ ψ) (φ x) = φ (conjSub ψ' (conj_mem_normal Γ' ψ') x) :=
      Subtype.ext (by rw [conjSub_val, hconj])
    show q (f (ρ ψ ((p.1 : Γ → M) (conjSub ψ (conj_mem_normal Γ ψ) (φ x))))) =
      f' (σ ψ' (q' ((p.1 : Γ → M) (φ (conjSub ψ' (conj_mem_normal Γ' ψ') x)))))
    rw [e, hop])) (funext fun s => by
    have e : (h s : A) = (φ (h' s) : A) := by rw [hh]
    show q (f (ρ ψ (ρ (h s : A) (p.2 (t s)) - (p.1 : Γ → M) (h s)))) =
      f' (σ ψ' (σ (h' s : B) (q' (p.2 (t s))) - q' ((p.1 : Γ → M) (φ (h' s)))))
    rw [hop]
    simp only [map_sub]
    rw [e, hq', hh])

include hq' in
theorem frob2_pull [Γ.Normal] [Γ'.Normal] (hI : BdryCompat Γ I ψ t h) (hI' : BdryCompat Γ' I' ψ' t h')
    (hconj2 : ∀ s (x : ↥(Γ' ⊓ I' s)),
      (φs (t s) (conjSub (ψ' * h' s) (bdry_mem Γ' I' ψ' t h' hI' s) x) : A) =
        (ψ * h s)⁻¹ * (φs s x : A) * (ψ * h s))
    (hh : ∀ s, φ (h' s) = h s) (hop : ∀ m, q (f (ρ ψ m)) = f' (σ ψ' (q' m))) :
    K2pull ρ σ I I' φs hφs q hqs ∘ₗ (K2map ρ ρ Γ I f hf ∘ₗ frob2 ρ Γ I ψ t h hI) =
      (K2map σ σ Γ' I' f' hf' ∘ₗ frob2 σ Γ' I' ψ' t h' hI') ∘ₗ K2pull ρ σ I I' φs hφs q' hqs' :=
  LinearMap.ext fun e => funext fun s => Subtype.ext (funext fun x => by
    have e1 : conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (φs s x) =
        φs (t s) (conjSub (ψ' * h' s) (bdry_mem Γ' I' ψ' t h' hI' s) x) :=
      Subtype.ext (by rw [conjSub_val, hconj2])
    have e2 : (h s : A) = (φ (h' s) : A) := by rw [hh]
    show q (f (ρ (ψ * h s) ((e (t s) : ↥(Γ ⊓ I (t s)) → M)
        (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (φs s x))))) =
      f' (σ (ψ' * h' s) (q' ((e (t s) : ↥(Γ ⊓ I (t s)) → M)
        (φs (t s) (conjSub (ψ' * h' s) (bdry_mem Γ' I' ψ' t h' hI' s) x)))))
    rw [e1]
    simp only [map_mul, Module.End.mul_apply]
    rw [hop, e2, hq'])

end Pull

section Ids

end Ids

end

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

variable (σH : Representation k (H.subgroupOf G') k)

/-- `qB F y = F.coeff ((kap y)⁻¹ a)`: the coordinates of `F` on the block `π(Γ) a`, as a function on `G'`. -/
noncomputable def qB (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
    (hσ : ∀ h, σH h = 1) (a : Gf) : MonoidAlgebra k Gf →ₗ[k] coindV (H.subgroupOf G').subtype σH where
  toFun F := ⟨fun y => F.coeff ((kap π hcov y)⁻¹ * a), by
    rw [Representation.mem_coindV]
    intro h y
    rw [hσ, Module.End.one_apply]
    show F.coeff ((kap π hcov ((h : G') * y))⁻¹ * a) = F.coeff ((kap π hcov y)⁻¹ * a)
    rw [kap_mul_left π hHΓ hcov (h : G') y (Subgroup.mem_subgroupOf.1 h.2)]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => rfl)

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

variable {k : Type} [CommRing k] {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k A M) (Γ : Subgroup A) {S : Type}
  (I : S → Subgroup A)

variable {ρ Γ I}

theorem K1self_sum_eq {ι : Type} (T : Finset ι) {q : ι → M →ₗ[k] M} {q'' : M →ₗ[k] M} (e : ∑ i ∈ T, q i = q'')
    (hq : ∀ i (x : Γ) (m : M), q i (ρ (x : A) m) = ρ (x : A) (q i m))
    (hq'' : ∀ (x : Γ) (m : M), q'' (ρ (x : A) m) = ρ (x : A) (q'' m)) :
    ∑ i ∈ T, K1self ρ Γ (S := S) (q i) (hq i) = K1self ρ Γ q'' hq'' := by
  subst e
  exact K1pull_sum (ρ := ρ) (σ := ρ) (φ := MonoidHom.id Γ) (hφ := continuous_id) T q hq hq''

theorem K2self_sum_eq {ι : Type} (T : Finset ι) {q : ι → M →ₗ[k] M} {q'' : M →ₗ[k] M} (e : ∑ i ∈ T, q i = q'')
    (hq : ∀ i s (x : ↥(Γ ⊓ I s)) (m : M), q i (ρ (x : A) m) = ρ (x : A) (q i m))
    (hq'' : ∀ s (x : ↥(Γ ⊓ I s)) (m : M), q'' (ρ (x : A) m) = ρ (x : A) (q'' m)) :
    ∑ i ∈ T, K2self ρ Γ I (q i) (hq i) = K2self ρ Γ I q'' hq'' := by
  subst e
  exact K2pull_sum (ρ := ρ) (σ := ρ) (I := I) (I' := I) (φs := fun s => MonoidHom.id ↥(Γ ⊓ I s))
    (hφs := fun _ => continuous_id) T q hq hq''

end SelfPull

section Blocks

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

theorem PB_mul (ω ω' : Blk (Γ.map π)) :
    ∀ i, PB Λ π Γ I ω i * PB Λ π Γ I ω' i = if ω = ω' then PB Λ π Γ I ω i else 0
  | 0 => eB_mul (Γ.map π) ω ω'
  | 1 => by
    show K1self (regRep Λ π) Γ (S := S) (eB (Γ.map π) ω) (fun x m => eB_regRep π Γ ω x.2 m) *
        K1self (regRep Λ π) Γ (eB (Γ.map π) ω') (fun x m => eB_regRep π Γ ω' x.2 m) =
      if ω = ω' then K1self (regRep Λ π) Γ (eB (Γ.map π) ω) (fun x m => eB_regRep π Γ ω x.2 m) else 0
    split_ifs with hw
    · exact K1self_mul_eq (by rw [eB_mul, if_pos hw]) _ _ _
    · exact (K1self_mul_eq (q'' := 0) (by rw [eB_mul, if_neg hw]) _ _ (fun _ _ => by simp)).trans
        (K1self_eq_zero rfl _)
  | 2 => by
    show K2self (regRep Λ π) Γ I (eB (Γ.map π) ω)
          (fun _ x m => eB_regRep π Γ ω (Subgroup.mem_inf.1 x.2).1 m) *
        K2self (regRep Λ π) Γ I (eB (Γ.map π) ω')
          (fun _ x m => eB_regRep π Γ ω' (Subgroup.mem_inf.1 x.2).1 m) =
      if ω = ω' then K2self (regRep Λ π) Γ I (eB (Γ.map π) ω)
          (fun _ x m => eB_regRep π Γ ω (Subgroup.mem_inf.1 x.2).1 m) else 0
    split_ifs with hw
    · exact K2self_mul_eq (by rw [eB_mul, if_pos hw]) _ _ _
    · exact (K2self_mul_eq (q'' := 0) (by rw [eB_mul, if_neg hw]) _ _ (fun _ _ _ => by simp)).trans
        (K2self_eq_zero rfl _)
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

variable [Γ.Normal]

/-- Frobenius on the cone `KN`. -/
def frobKN (ψ' : G') (t : S → S) (h' : S → ↥(Γ.subgroupOf G'))
    (hI' : BdryCompat (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') ψ' t h') :
    ∀ i, Module.End Λ (KN Γ I σH i) :=
  triMap (σB σH ψ') (frob1 (σB σH) (Γ.subgroupOf G') ψ' t h')
    (frob2 (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') ψ' t h' hI')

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

theorem frobH1c_congr {ψ ψ' : G} {τ τ' : S → S} {h h' : S → Γ} (hψ : ψ = ψ') (hτ : τ = τ')
    (hh : h = h') (hI : BdryCompat Γ I ψ τ h) (hI' : BdryCompat Γ I ψ' τ' h') :
    frobH1c ρ Γ I ψ τ h hI = frobH1c ρ Γ I ψ' τ' h' hI' := by
  subst hψ hτ hh
  rfl

theorem frobH1c_comp {ψ ψ' : G} {τ τ' : S → S} {h h' : S → Γ} (hI : BdryCompat Γ I ψ τ h)
    (hI' : BdryCompat Γ I ψ' τ' h') :
    frobH1c ρ Γ I ψ τ h hI ∘ₗ frobH1c ρ Γ I ψ' τ' h' hI' =
      frobH1c ρ Γ I (ψ * ψ') (τ' ∘ τ) _ (bdryCompat_comp Γ I hI hI') := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun p => ?_)
  show H1c.mk ρ Γ I _ = H1c.mk ρ Γ I _
  exact congrArg (H1c.mk ρ Γ I) (Subtype.ext (twistc_comp ρ Γ ψ ψ' τ τ' h h' p.2.1))

/-! ## Inner twists act trivially -/

theorem frobH1c_inner (γ0 : Γ) :
    frobH1c ρ Γ I (γ0 : G) id (fun _ => γ0⁻¹) (bdryCompat_inner Γ I γ0) = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun p => ?_)
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk p
  have hc : (p : (Γ → M) × (S → M)).1 ∈ Z1 ρ Γ := p.2.1
  refine (Submodule.Quotient.eq _).mpr (Submodule.mem_comap.mpr ((mem_B1c ρ Γ I _).mpr
    ⟨(Z1c ρ Γ I).sub_mem (twistc_mem_Z1c ρ Γ I _ _ _ (bdryCompat_inner Γ I γ0) p.2) p.2, (p : (Γ → M) × (S → M)).1 γ0, fun g => ?_, fun s => ?_⟩))
  · change (twistc ρ Γ (γ0 : G) id (fun _ => γ0⁻¹) (p : (Γ → M) × (S → M)) - (p : (Γ → M) × (S → M))).1 g = _
    simp only [Prod.fst_sub, Pi.sub_apply, twistc_fst, twist_apply]
    have e : (γ0 * conjΓ Γ (γ0 : G) g : Γ) = g * γ0 := by
      ext
      simp [mul_assoc]
    have h1 := hc.2 γ0 (conjΓ Γ (γ0 : G) g)
    rw [e, hc.2 g γ0, eq_comm, ← sub_eq_iff_eq_add'] at h1
    rw [← h1]
    abel
  · have h2 := hc.2 γ0 γ0⁻¹
    rw [mul_inv_cancel, Z1_one ρ Γ hc] at h2
    change (twistc ρ Γ (γ0 : G) id (fun _ => γ0⁻¹) (p : (Γ → M) × (S → M)) - (p : (Γ → M) × (S → M))).2 s = _
    simp only [Prod.snd_sub, Pi.sub_apply, twistc_snd, id_eq, map_sub, Subgroup.coe_inv,
      Representation.self_inv_apply]
    rw [eq_neg_of_add_eq_zero_right h2.symm]
    abel

/-! ## Powers -/

/-! ## Changing the correcting elements inside the inertia -/

theorem frobH1c_congr_h (ψ : G) (τ : S → S) (h h' : S → Γ) (hh : ∀ s, (((h s)⁻¹ * h' s : Γ) : G) ∈ I (τ s))
    (hI : BdryCompat Γ I ψ τ h) (hI' : BdryCompat Γ I ψ τ h') :
    frobH1c ρ Γ I ψ τ h' hI' = frobH1c ρ Γ I ψ τ h hI := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun p => ?_)
  show H1c.mk ρ Γ I _ = H1c.mk ρ Γ I _
  exact congrArg (H1c.mk ρ Γ I) (Subtype.ext (twistc_congr_h ρ Γ I ψ τ h h' hh p.2))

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

theorem frob1_comp (ψ ψ' : G) (t t' : S → S) (h h' : S → Γ) :
    frob1 ρ Γ ψ t h ∘ₗ frob1 ρ Γ ψ' t' h' =
      frob1 ρ Γ (ψ * ψ') (t' ∘ t) (fun s => conjΓ Γ ψ' (h s) * h' (t s)) := by
  refine LinearMap.ext fun p => ?_
  have e := twistc_comp ρ Γ ψ ψ' t t' h h' (p := (((p.1 : Z1 ρ Γ) : Γ → M), p.2)) p.1.2
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext e1) e2

theorem frob1_pow_zero (ψ : G) (t : S → S) (h : S → Γ) :
    frob1 ρ Γ (ψ ^ 0) t^[0] (hpow Γ ψ t h 0) = LinearMap.id := by
  refine LinearMap.ext fun p => ?_
  have e := twistc_pow_zero ρ Γ ψ t h (p := (((p.1 : Z1 ρ Γ) : Γ → M), p.2)) p.1.2
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext e1) e2

theorem frob2_pow_zero {ψ : G} {t : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ t h) :
    frob2 ρ Γ I (ψ ^ 0) t^[0] (hpow Γ ψ t h 0) (bdryCompat_pow Γ I hI 0) = LinearMap.id := by
  refine LinearMap.ext fun e => funext fun s => ?_
  exact conjMap_one_eq ρ _ (by
    show ψ ^ 0 * ((1 : Γ) : G) = 1
    simp) _

end Gen

section Model

end Model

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

end Quot

section Euler

variable {R : Type*} [CommRing R] {K0 K1 K2 : Type*} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
  [AddCommGroup K2] [Module R K2] (d0 : K0 →ₗ[R] K1) (d1 : K1 →ₗ[R] K2) (hd : ∀ x, d1 (d0 x) = 0)

variable {d0 d1} {f0 : K0 →ₗ[R] K0} {f1 : K1 →ₗ[R] K1} {f2 : K2 →ₗ[R] K2}

/-- **Euler characteristic of traces** for a three-term complex of free finite modules over a local ring with
injective `d⁰` and free finite `H¹`, `H²`: `Tr f⁰ - Tr f¹ + Tr f² = Tr(f | H²) - Tr(f | H¹)`. -/
theorem euler3 [IsLocalRing R] [Module.Free R K0] [Module.Finite R K0] [Module.Free R K1] [Module.Finite R K1]
    [Module.Free R K2] [Module.Finite R K2] (hinj : Function.Injective d0)
    [Module.Free R (Hc1 d0 d1 hd)] [Module.Finite R (Hc1 d0 d1 hd)]
    [Module.Free R (K2 ⧸ LinearMap.range d1)] [Module.Finite R (K2 ⧸ LinearMap.range d1)]
    (h0 : ∀ x, f1 (d0 x) = d0 (f0 x)) (h1 : ∀ x, f2 (d1 x) = d1 (f1 x)) :
    trace R K0 f0 - trace R K1 f1 + trace R K2 f2 = trace R _ (mapH2 h1) - trace R _ (mapH1 hd h0 h1) := by
  -- `B = im d¹ ⊆ K²` with quotient `H²`
  obtain ⟨_, _⟩ := sub_free_finite (LinearMap.range d1)
  have T2 : trace R K2 f2 = trace R _ (f2.restrict (mem_range_d1 h1)) + trace R _ (mapH2 h1) :=
    trace_eq_restrict_add_quot _ f2 (mem_range_d1 h1)
  -- `K¹ ⧸ ker d¹ ≃ B`
  have : Module.Free R (K1 ⧸ LinearMap.ker d1) := Module.Free.of_equiv d1.quotKerEquivRange.symm
  have : Module.Finite R (K1 ⧸ LinearMap.ker d1) := Module.Finite.equiv d1.quotKerEquivRange.symm
  obtain ⟨_, _⟩ := sub_free_finite (LinearMap.ker d1)
  have T1 : trace R K1 f1 = trace R _ (fZ h1) +
      trace R _ (Submodule.mapQ _ _ f1 fun x hx => mem_ker_f1 h1 x hx) :=
    trace_eq_restrict_add_quot _ f1 (mem_ker_f1 h1)
  have TB : trace R (K1 ⧸ LinearMap.ker d1) (Submodule.mapQ _ _ f1 fun x hx => mem_ker_f1 h1 x hx) =
      trace R _ (f2.restrict (mem_range_d1 h1)) := by
    refine trace_intw d1.quotKerEquivRange fun v => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    apply Subtype.ext
    simp [h1]
  -- `im d⁰ ⊆ ker d¹` with quotient `H¹`, and `K⁰ ≃ im d⁰`
  have hinjZ : Function.Injective (d0Z d0 d1 hd) := fun a b h => hinj (congrArg Subtype.val h)
  have TZ : trace R _ (fZ h1) = trace R _ ((fZ h1).restrict (mem_range_d0Z hd h0 h1)) +
      trace R _ (mapH1 hd h0 h1) :=
    trace_eq_restrict_add_quot _ (fZ h1) (mem_range_d0Z hd h0 h1)
  have T0 : trace R K0 f0 = trace R _ ((fZ h1).restrict (mem_range_d0Z hd h0 h1)) :=
    trace_intw (LinearEquiv.ofInjective (d0Z d0 d1 hd) hinjZ) fun v => Subtype.ext (Subtype.ext (h0 v).symm)
  linear_combination T0 - T1 + T2 - TB - TZ

end Euler

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ConeEuler =====
section

/-!
# S4-Lefschetz, L3e2a: Euler characteristic of the cone Frobenius

For the cone `K(M) = [M → Z¹(Γ; M) × M^S → Π_s Z¹(Γ ⊓ I s; M)]` (`cx0`, `cx1`) with its Frobenius
(`ρ ψ`, `frob1`, `frob2`): `H¹` of the cone in the form of `Def_RP_Lefschetz_Euler` is `H¹_c` (`hc1Equiv`), and over a
local ring with free finite terms, `H¹_c` and `H²(K)`:
* `cone_euler`: `Tr(F | K⁰) - Tr(F | K¹) + Tr(F | K²) = Tr(frobH2K) - Tr(frobH1c)`;
* `cone_euler_tri`: the same as `Σ_{i<3} (-1)^i Tr(triMap .. i)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

theorem cx1_cx0 (m : M) : cx1 ρ Γ I hρ (cx0 ρ Γ S hρ m) = 0 :=
  LinearMap.congr_fun (cx1_comp_cx0 ρ Γ I hρ) m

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

include hσ hcov in
theorem sumMap_rho (g : G) (F : coindV H.subtype σ) : sumMap σ R (pushRep H σ g F) = sumMap σ R F := by
  have h : ∀ c : Γ, sumMap σ R (pushRep H σ g ((F : G → k) c • pushRep H σ ((c : G)⁻¹) (indH σ hσ))) =
      (F : G → k) c := by
    intro c
    rw [map_smul, map_smul, rep_mul_apply, sumMap_indH σ hσ R hcov, smul_eq_mul, mul_one]
  conv_lhs => rw [coind_decomp σ hσ R hcov F, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun c _ => h c]
  rfl

variable [IsTopologicalGroup G] [Γ.Normal]

include hcov in
theorem mk_eq_smul (F : coindV H.subtype σ) :
    Coinvariants.mk ((pushRep H σ).comp Γ.subtype) F =
      sumMap σ R F • Coinvariants.mk ((pushRep H σ).comp Γ.subtype) (indH σ hσ) := by
  conv_lhs => rw [coind_decomp σ hσ R hcov F]
  simp only [map_sum, map_smul, mk_rho_inv σ hσ]
  rw [← Finset.sum_smul]
  rfl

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

theorem redZ1_apply (Δ : Subgroup G) (c : Z1 (regRep Λ π) Δ) (g : Δ) :
    (redZ1 Λ Λ' π Δ c : Δ → MonoidAlgebra Λ' Gf) g = redA Λ Λ' Gf ((c : Δ → MonoidAlgebra Λ Gf) g) := rfl

/-- Reduction of cocycles is onto (`H2All`). -/
theorem redZ1_surjective [Finite Λ] [Finite Gf] (hsurj : Function.Surjective (algebraMap Λ Λ')) {l N : ℕ}
    (hΛ : ((l ^ N : ℕ) : Λ) = 0) (Δ : Subgroup G) (hall : H2All Λ G Δ l N) (hπ : IsOpen (π.ker : Set G)) :
    Function.Surjective (redZ1 Λ Λ' π Δ) := fun z => by
  have := finite_A Λ Gf
  obtain ⟨c, hc⟩ := z1Map_surjective_of_all (regRep Λ π) (regRepR Λ Λ' π) Δ hall (nsmul_eq_zero_of_cast hΛ)
    (isOpen_regRep_ker π hπ) (redA Λ Λ' Gf) (redA_regRep π) (redA_surjective hsurj)
    ⟨(z : Δ → MonoidAlgebra Λ' Gf), (mem_Z1 (regRepR Λ Λ' π) Δ _).2 ((mem_Z1 (regRep Λ' π) Δ _).1 z.2)⟩
  exact ⟨c, Subtype.ext (congrArg Subtype.val hc)⟩

/-- The kernel of the reduction of cocycles is `t • Z¹` (`H2All`). -/
theorem redZ1_ker [Finite Λ] [Finite Gf] {t : Λ} (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = t * s) {l N : ℕ}
    (hΛ : ((l ^ N : ℕ) : Λ) = 0) (Δ : Subgroup G) (hall : H2All Λ G Δ l N) (hπ : IsOpen (π.ker : Set G))
    (c : Z1 (regRep Λ π) Δ) (hc : redZ1 Λ Λ' π Δ c = 0) : ∃ d, c = t • d := by
  have := finite_A Λ Gf
  have hv : ∀ g, (c : Δ → MonoidAlgebra Λ Gf) g ∈ (smulRep π t).toSubmodule := fun g => by
    have h0 : redA Λ Λ' Gf ((c : Δ → MonoidAlgebra Λ Gf) g) = 0 := by
      have := congrArg (fun z : Z1 (regRep Λ' π) Δ => (z : Δ → MonoidAlgebra Λ' Gf) g) hc
      exact this
    obtain ⟨b, hb⟩ := redA_ker hk _ h0
    exact ⟨b, by simp [hb]⟩
  obtain ⟨d, hd⟩ := lift_of_values (regRep Λ π) (regRep Λ π) Δ hall (nsmul_eq_zero_of_cast hΛ)
    (isOpen_regRep_ker π hπ) (LinearMap.lsmul Λ (MonoidAlgebra Λ Gf) t) (fun g a => by simp)
    (smulRep π t) (fun a => ⟨a, rfl⟩) (fun w hw => hw) c hv
  refine ⟨d, Subtype.ext (funext fun g => ?_)⟩
  rw [coe_smul_Z1, ← hd g]
  rfl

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

variable (Λ Λ') in
/-- Reduction on `P² = Π_s E_s`. -/
def red2 : ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) →ₗ[Λ] ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) :=
  LinearMap.piMap fun s => redZ1 Λ Λ' π (Γ ⊓ I s)

theorem red2_rho2 (x : Gf) (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) :
    red2 Λ Λ' π Γ I (rho2 Λ π Γ I x e) = rho2 Λ' π Γ I x (red2 Λ Λ' π Γ I e) :=
  funext fun s => redZ1_eRep π (Γ ⊓ I s) x (e s)

section Frob

variable [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

theorem red1_frob (p : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) :
    red1 Λ Λ' π Γ (frob1 (regRep Λ π) Γ ψ t h p) = frob1 (regRep Λ' π) Γ ψ t h (red1 Λ Λ' π Γ p) :=
  Prod.ext (redZ1_conj π ψ (conj_mem_normal Γ ψ) p.1) (funext fun s => by
    show redA Λ Λ' Gf (regRep Λ π ψ (regRep Λ π (h s) (p.2 (t s)) - (p.1 : Γ → MonoidAlgebra Λ Gf) (h s))) =
      regRep Λ' π ψ (regRep Λ' π (h s) (redA Λ Λ' Gf (p.2 (t s))) -
        redA Λ Λ' Gf ((p.1 : Γ → MonoidAlgebra Λ Gf) (h s)))
    rw [redA_regRep, map_sub, redA_regRep])

theorem red2_frob (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) :
    red2 Λ Λ' π Γ I (frob2 (regRep Λ π) Γ I ψ t h hI e) = frob2 (regRep Λ' π) Γ I ψ t h hI (red2 Λ Λ' π Γ I e) :=
  funext fun s => redZ1_conj π (ψ * h s) (bdry_mem Γ I ψ t h hI s) (e (t s))

end Frob

section Red

variable [Finite Λ] [Fintype Gf] {ϖ : Λ} (hsurj : Function.Surjective (algebraMap Λ Λ')) (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = ϖ * s) {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N) (hπ : IsOpen (π.ker : Set G))

include hsurj hΛ hall hπ in
theorem red1_surjective : Function.Surjective (red1 Λ Λ' π Γ (S := S)) := fun p => by
  obtain ⟨c, hc⟩ := redZ1_surjective π hsurj hΛ Γ hall hπ p.1
  choose a ha using fun s => redA_surjective (Gf := Gf) hsurj (p.2 s)
  exact ⟨(c, a), Prod.ext hc (funext ha)⟩

include hsurj hΛ hallI hπ in
theorem red2_surjective : Function.Surjective (red2 Λ Λ' π Γ I) := fun e => by
  choose c hc using fun s => redZ1_surjective π hsurj hΛ (Γ ⊓ I s) (hallI s) hπ (e s)
  exact ⟨c, funext hc⟩

include hk hΛ hallI hπ in
theorem red2_ker (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) (he : red2 Λ Λ' π Γ I e = 0) : ∃ q, e = ϖ • q := by
  choose d hd using fun s => redZ1_ker π hk hΛ (Γ ⊓ I s) (hallI s) hπ (e s) (congrFun he s)
  exact ⟨d, funext hd⟩

end Red

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockPt =====
section

/-!
# S4-Lefschetz, L3f2b: one fixed block counts the points of its cover

For a block `[a]` of `Gf` fixed by `π(φ⁻¹^m) · γ`, with block data `c0 ∈ π₁^geo`, `g = c0⁻¹ φ⁻¹^m`, a cover `E` with
`#k'_E = q^m`, a Frobenius lift `σ` of `E` with `thetaE σ = g⁻¹` and `range thetaE ∩ π₁^geo = ker π ∩ π₁^geo`:
`Σ_i (-1)^i Tr(P_[a] ∘ ρPC γ⁻¹ ∘ frobPC^m | PC^i) = #(R_E →ₐ[k'_E] k'_E)` (`block_count`).
Route: `block_euler` in the ambient `G' = range thetaE ⊔ π₁^geo`, `frobH1c_sub_true` (the block Frobenius is the
canonical one of `thetaE σ⁻¹`), and `lefschetz_cover` at `m = 1`, `L = k'_E`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation
open scoped Pointwise

section BlockPt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p]

/-- Generic coercion of `upH (rangeElt r x)` (proved by `rfl` once, for any `r`; never unfold a concrete `thetaE`). -/
theorem coe_upH_rangeElt {A K' A' K'' : Type} [CommRing A] [Field K'] [Algebra A K'] [CommRing A'] [Field K'']
    [Algebra A' K''] (r : Pi1 A' K'' →* Pi1 A K') {G' : Subgroup (Pi1 A K')} (hH : r.range ≤ G') (x : Pi1 A' K'') :
    (((upH hH (rangeElt r x) : r.range.subgroupOf G') : G') : Pi1 A K') = r x := rfl

end BlockPt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pow =====
section

/-!
# S4-Lefschetz L0: the Lefschetz trace formula for the powers of the Frobenius

`lefschetz_frob` (S4-PD) is the twisted trace formula for the Frobenius `F` itself. Here it is extended to every power
`F^m`: equivariance is stable under powers (`isEquivariant_pow`), intertwinings iterate (`intertwine_pow`), the map
induced on coinvariants by `φ^m ⊗ id` is the `m`-th power of the map induced by `φ ⊗ id` (`coinvMap_tensor_pow`), so
`Tr(F^m | M) - Tr(F^m | K¹(M)) + Tr(F^m | K²(M)) = Σ_c L(frobPC^m)[c] · Tr(τ(c)⁻¹ | M)` (`lefschetz_frob_pow`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct PerfectCx

noncomputable section

section Gen

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G] {P : Type*} [AddCommGroup P] [Module R P]

/-- Equivariant endomorphisms are stable under powers. -/
theorem isEquivariant_pow {ρ : Representation R G P} {f : P →ₗ[R] P} (hf : RamanujanPetersson.HattoriStallings.IsEquivariant ρ ρ f) :
    ∀ m : ℕ, RamanujanPetersson.HattoriStallings.IsEquivariant ρ ρ (f ^ m)
  | 0 => by rw [pow_zero, Module.End.one_eq_id]; exact isEquivariant_id
  | m + 1 => fun g => by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, isEquivariant_pow hf m g,
      ← LinearMap.comp_assoc, hf g, LinearMap.comp_assoc]

end Gen

section Model

end Model

end

end Lefschetz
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

/-- The recurrence in the `Fin` form used by `sum_chiPC_eq_of_rec`, with `b_0` prime to every `l ∤ Q`. -/
theorem exists_rec_weil_fin {d : ℕ} (hd : 0 < d) (Q g : ℕ) (c : Multiset ℂ) (hprod : c.prod = (Q : ℂ) ^ g)
    (P0 : ℤ[X]) (hP0 : P0.map (Int.castRingHom ℂ) = (c.map fun r => X - C r).prod) (a : ℕ → ℤ)
    (ha : ∀ k, (a k : ℂ) = 1 + (Q : ℂ) ^ k - (c.map (· ^ k)).sum) {ι : Type} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (ê : ℕ → ℤ) (hê : ∀ m, ê m = dil d a m - ∑ i, if n i ∣ m then (n i : ℤ) else 0) :
    ∃ D : ℕ, ∃ b : Fin (D + 1) → ℤ, (∀ k, ∑ j, b j * ê (k + j) = 0) ∧
      ∀ l : ℕ, l.Prime → ¬ l ∣ Q → ¬ (l : ℤ) ∣ b 0 := by
  obtain ⟨P, ⟨σ, hσ, h0⟩, hP⟩ := exists_rec_weil hd Q g c hprod P0 hP0 a ha n hn
  have hê' : ê = dil d a - ∑ i, fun m => if n i ∣ m then (n i : ℤ) else 0 := by
    funext m
    rw [hê m, Pi.sub_apply, Finset.sum_apply]
  refine ⟨P.natDegree, fun j => P.coeff j, fun k => ?_, fun l hl hlQ hdvd => ?_⟩
  · have hk := congr_fun hP k
    rw [aeval_shiftE_apply, ← hê', Pi.zero_apply] at hk
    rw [← hk]
    exact Fin.sum_univ_eq_sum_range (fun j => P.coeff j * ê (k + j)) (P.natDegree + 1)
  · have hlp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    have h1 : (l : ℤ) ∣ σ * (Q : ℤ) ^ (g + 1) := by rw [← h0]; exact hdvd
    have h2 : (l : ℤ) ∣ (Q : ℤ) ^ (g + 1) := by
      have := dvd_mul_of_dvd_right h1 σ
      rwa [← mul_assoc, ← sq, hσ, one_mul] at this
    exact hlQ (Int.natCast_dvd_natCast.mp (hlp.dvd_of_dvd_pow h2))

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

theorem finrank_levelField_alg [IsAlgClosed Ω] {m : ℕ} (hm : 0 < m) :
    Module.finrank Fq (levelField Fq Ω m) = m := by
  obtain ⟨ζ, hζ⟩ := exists_prim_level_alg (Fq := Fq) (Ω := Ω) hm
  exact finrank_levelField hm hζ

end Lvl

end

end RamanujanPetersson.GOS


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

theorem h1cTr_mk (p : Z1c (ρ.comp φ) Γ' I') :
    h1cTr ρ φ e he σ I I' hI (H1c.mk (ρ.comp φ) Γ' I' p) = H1c.mk ρ Γ I (z1cTr ρ φ e he σ I I' hI p) := rfl

end Tr

end RamanujanPetersson.EtPi1Geo

end


end


