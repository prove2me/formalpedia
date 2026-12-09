-- Prove2me | Definitions.hex_58.hex_c2.Def_RPLib_FX_Lisse2D_066
-- name    : RPLib_FX_Lisse2D_066
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:28:41.367019+00:00
-- url     : https://prove2.me/theorems/58c2b3de-4454-55ac-9fc6-813bf9993269
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 066
-- statement:
--   File 066 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
--   * `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
--   * `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
--   * `S4.Def_RP_JacLaw_Exact`: S4-JacLaw, file O6a: exact poles from hyperplane conditions
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
--   * `S4.Def_RP_JacSymB_SymLoc`: S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)
--   * `S4.Def_RP_JacSymB_GenPoly`: S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)
--   * `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
--   * `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
--   * `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
--   * `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacChunkB_Smooth`: Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_JacDivisors_G`: S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
--   * `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
--   * `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
--   * `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
--   * `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
--   * `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
--   * `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_JacFrob_TanP`: S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)
--   * `S4.Def_RP_JacAlg_Zeta`: Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)
--   * `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
--   * `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_Cone_TwLoc`: S4-PD (4), arithmetic twist part A: the local twist of tame characters
--   * `S4.Def_RP_EtCompact_RelSq3`: S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`
--   * `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
--   * `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Lefschetz_ConeEuler`: S4-Lefschetz, L3e2a: Euler characteristic of the cone Frobenius
--   * `S4.Def_RP_Lefschetz_SubFrob`: S4-Lefschetz, L3e2b: the block Frobenius on `H¹_c` of an open subgroup is the canonical one
--   * `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
--   * `S4.Def_RP_GOS_B_Sub`: S4-GOS-B, part Sub: subgroup sums of the point counts (O6b, group theory)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8f.hex_75.Def_RPLib_FX_Lisse2D_058
import Definitions.hex_4b.hex_2e.Def_RPLib_FX_Lisse2D_059
import Definitions.hex_9f.hex_c6.Def_RPLib_FX_Lisse2D_060
import Definitions.hex_b0.hex_bf.Def_RPLib_FX_Lisse2D_061
import Definitions.hex_a8.hex_a9.Def_RPLib_FX_Lisse2D_062
import Definitions.hex_a7.hex_a5.Def_RPLib_FX_Lisse2D_063
import Definitions.hex_42.hex_2b.Def_RPLib_FX_Lisse2D_065

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 066

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
* `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
* `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
* `S4.Def_RP_JacLaw_Exact`: S4-JacLaw, file O6a: exact poles from hyperplane conditions
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
* `S4.Def_RP_JacSymB_SymLoc`: S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)
* `S4.Def_RP_JacSymB_GenPoly`: S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)
* `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
* `S4.Def_RP_JacChunkB_Ext`: Group chunk B0 (unit S4-JacChunkB): morphisms into `G` are determined by closed points and glue pointwise
* `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
* `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacChunkB_Smooth`: Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_JacDivisors_G`: S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
* `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
* `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
* `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
* `S4.Def_RP_IsogDegB_DomA`: S4-IsogDegB, file DomA: locally quasi-finite endomorphisms are dominant (O4, part 1)
* `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
* `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_JacFrob_TanP`: S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)
* `S4.Def_RP_JacAlg_Zeta`: Core B algebra, part 4: the zeta link (A5) and the roots of `P_π` (A6 applied)
* `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
* `S4.Def_RP_Cone_E4SEq`: S4-PD E4S, part 3: the top term of the cone is `A_Γ`
* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_Cone_TwLoc`: S4-PD (4), arithmetic twist part A: the local twist of tame characters
* `S4.Def_RP_EtCompact_RelSq3`: S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`
* `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
* `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Lefschetz_ConeEuler`: S4-Lefschetz, L3e2a: Euler characteristic of the cone Frobenius
* `S4.Def_RP_Lefschetz_SubFrob`: S4-Lefschetz, L3e2b: the block Frobenius on `H¹_c` of an open subgroup is the canonical one
* `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
* `S4.Def_RP_GOS_B_Sub`: S4-GOS-B, part Sub: subgroup sums of the point counts (O6b, group theory)
-/

set_option autoImplicit false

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

/-! #### Balls, adeles and Riemann-Roch spaces -/

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

variable [Fintype Fq]

variable {d}

/-- `ℓ(D') - ℓ(D) ≤ deg D' - deg D` for `D ≤ D'`, and the index of `A(D) + F` in `A(D') + F`. -/
theorem ell_sub_le (hd : d.Axioms0) {D D' : ι →₀ ℤ} (h : D ≤ D') :
    (d.ell D' : ℤ) - d.ell D ≤ d.degD D' - d.degD D ∧
    rI (d.AD D ⊔ d.Fs) (d.AD D' ⊔ d.Fs) =
      Fintype.card Fq ^ ((d.degD D' - d.degD D).toNat - (d.ell D' - d.ell D)) := by
  obtain ⟨hle, hr⟩ := ell_le_of_le hd h
  have := rI_LD_mul hd h
  rw [hr] at this
  obtain ⟨h1, h2⟩ := pow_eq_pow_mul (one_lt_q (Fq := Fq)) this
  refine ⟨?_, h2⟩
  have := d.degD_mono h
  omega

end Data

end RamanujanPetersson.RR


end

-- ===== S3.Places_B =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 4. Function fields over `Fq`: the two rings of places -/

section FunctionFieldSetup

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

instance : FiniteQuot (Rinf Fq F) where
  finite a ha := by
    have hN : Algebra.norm (Oinf Fq) a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
    apply Nat.finite_of_card_ne_zero
    rw [card_quot_eq_card_quot_norm (A := Oinf Fq) a ha, card_quot_Oinf Fq hN]
    exact pow_ne_zero _ Fintype.card_ne_zero

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

end FiniteFields

section PointCount

end PointCount

section FunctionFieldCount

end FunctionFieldCount

end RamanujanPetersson.Places

end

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

theorem mem_infPlaces (P : HeightOneSpectrum (Places.Rinf Fq F)) : P ∈ (finite_infPlaces Fq F).toFinset :=
  (Set.Finite.mem_toFinset _).mpr (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (piInfR_mem P)))

end FF

end RamanujanPetersson.ZetaSB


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

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))

theorem galRing_algebraMap_F (τ : L ≃ₐ[Fq] L) (f : F) :
    galRing hli hsp τ (algebraMap F F' f) = algebraMap F F' f := by
  rw [← tensorMap_one_tmul (Fq := Fq) (L := L), ← fieldEquiv_apply hli hsp, galRing_fieldEquiv, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  simp

/-- **The Galois action**: `gal τ = τ ⊗ id` on `F' = L ⊗ F`. -/
noncomputable def gal (τ : L ≃ₐ[Fq] L) : F' ≃ₐ[F] F' :=
  AlgEquiv.ofRingEquiv (f := galRing hli hsp τ) (galRing_algebraMap_F hli hsp τ)

theorem gal_fieldEquiv (τ : L ≃ₐ[Fq] L) (t : L ⊗[Fq] F) :
    gal hli hsp τ (fieldEquiv hli hsp t) =
      fieldEquiv hli hsp (Algebra.TensorProduct.congr τ (AlgEquiv.refl : F ≃ₐ[Fq] F) t) :=
  galRing_fieldEquiv hli hsp τ t

theorem gal_algebraMap_L (τ : L ≃ₐ[Fq] L) (l : L) :
    gal hli hsp τ (algebraMap L F' l) = algebraMap L F' (τ l) := by
  rw [← tensorMap_tmul_one (Fq := Fq) (F := F) (A := F) l,
    ← tensorMap_tmul_one (Fq := Fq) (F := F) (A := F) (τ l), ← fieldEquiv_apply hli hsp,
    ← fieldEquiv_apply hli hsp, gal_fieldEquiv, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  simp

section Rings

variable {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)

/-- `τ ⊗ id` on `A' ≃ L ⊗ A`. -/
noncomputable def galA' (τ : L ≃ₐ[Fq] L) : A' ≃+* A' :=
  ((tensorEquiv hA hA' hli hsp hc).toRingEquiv.symm.trans
    (Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[Fq] A)).toRingEquiv).trans
    (tensorEquiv hA hA' hli hsp hc).toRingEquiv

theorem algebraMap_toA' (a : A) :
    algebraMap A' F' (toA' hli hsp hA hA' hc a) = algebraMap F F' (algebraMap A F a) := by
  show algebraMap A' F' (tensorEquiv hA hA' hli hsp hc (1 ⊗ₜ a)) = _
  rw [algebraMap_tensorEquiv, tensorMap_tmul, map_one, Algebra.smul_def, mul_one]

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

end Push

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- **C4d**: sections of `j_* G` over `W` with a prescribed generic germ at `b`, `G` lisse on `U ⊆ Spec A`. -/
theorem exists_push_sec_spec {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] [Nonempty U]
    (G : EtSh Λ U) (hG : IsLisse Λ G) (W : (Spec (CommRingCat.of A)).Etale)
    (b : (geomPtAt (GenBr.genPt A)).point.fiber.obj W) (m : stalk Λ ((push j Λ).obj G) (GenBr.genPt A))
    (hst : ∀ σ : Gal (GenBr.genPt A), (galAct (GenBr.genPt A) σ).app W b = b →
      galRep Λ ((push j Λ).obj G) (GenBr.genPt A) σ m = m) :
    ∃ y : ((push j Λ).obj G).obj.obj (op W),
      ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = m := by
  obtain ⟨u0, hu0, hgen⟩ := GenPt.exists_gen_open A j
  exact exists_push_sec' hgen hG.isLocConst (hChart_open A j u0 hu0 G hG) (GenBr.genPt A) hu0 (hone_spec A)
    W b m hst

end Spec

end RamanujanPetersson.EtCompact.RelFull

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

variable (B : Type) [CommRing B] [IsDomain B]

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

variable (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- The matching isomorphism of generic Galois groups. -/
def genGal [Nonempty U'] : Gal (GenBr.genPt A0) ≃* Gal (GenBr.genPt A) :=
  trGal A0 A j' i (genEta A0 A j' i) (genEta_fst A0 A j' i) (genEta_snd A0 A j' i)

/-- **Galois equivariance of `genIso`.** -/
theorem genIso_galRep [Nonempty U'] (σ : Gal (GenBr.genPt A0))
    (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0)) :
    (genIso A0 A j' i Λ G).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0) σ m) =
      galRep Λ G (GenBr.genPt A) (genGal A0 A j' i σ) ((genIso A0 A j' i Λ G).hom.hom m) :=
  trIso_galRep A0 A j' i Λ G _ _ _ σ m

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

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

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']

theorem algebraMap_A_A' (a : A) : algebraMap A A' a = toA' hli hsp hA hA' hc a :=
  hA' (by rw [algebraMap_toA', ← IsScalarTower.algebraMap_apply A A' F',
    IsScalarTower.algebraMap_apply A F F'])

/-- `A ⊗[Fq] L ≃ₐ[A] A'`. -/
noncomputable def eAB : A ⊗[Fq] L ≃ₐ[A] A' :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm Fq A L).toRingEquiv.trans
    (tensorEquiv hA hA' hli hsp hc).toRingEquiv) (fun a => by
      rw [algebraMap_A_A' hli hsp hA hA' hc]
      show tensorEquiv hA hA' hli hsp hc (Algebra.TensorProduct.comm Fq A L (a ⊗ₜ 1)) = _
      rw [Algebra.TensorProduct.comm_tmul]
      rfl)

end Pair

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4b =====
section

/-!
# S4-PicDescent, part D4b: contraction of places for a constant field extension

For `h : RR.IsConstExt Fq F L F' c`: the ring pairs `Rfin(F) → Rfin(F')`, `Rinf(F) → Rinf(F')` (`algFin`, `algInf`,
towers), `contract : Place L F' → Place Fq F`, `ord_contract` (orders agree), the finite fibres `fibre h P`
(`mem_fibre`), `sum_deg_fibre` (`Σ_{P' | P} deg_L P' = deg P`), `exists_contract_eq`,
the Galois action on places `plE h τ` with `contract_plE`, `ord_plE`, `exists_plE_of_contract_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places

section ConstPlaces

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
variable (h : RR.IsConstExt Fq F L F' c)

/-- `Rfin(F) → Rfin(F')`. -/
noncomputable def algFin : Algebra (Rfin Fq F) (Rfin L F') :=
  (toA' h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin).toAlgebra

/-- `Rinf(F) → Rinf(F')`. -/
noncomputable def algInf : Algebra (Rinf Fq F) (Rinf L F') :=
  (toA' h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf).toAlgebra

end ConstPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CP4a_Bres =====
section

/-!
# S4-CP4a, part e3a: the constant residue map of a boundary prime

* `exists_frob_pow_of_finite`: two embeddings of a finite field `k ⊇ k0` into a field that agree on `k0`
  differ by a power of the `#k0`-Frobenius.
* `bres Q hQ : R0 →+* K_U`: `r ↦` the constant congruent to `r` modulo the boundary prime `Q` (via `resEquiv`),
  with `bres_spec`, `bres_eq`, `bres_isConst`, `bres_ker`, `bres_const`.
* Transport: `bres_smul` (`bres (σ Q) = σ ∘ bres Q`), `bres_geo` (`π₁^geo` does not change it), `bres_frob_pow`
  (`bres (φ^j Q) = Frob_q^j ∘ bres Q` for a Frobenius lift `φ`).
* `bres_conj`: equal residue maps force `π₁^geo`-conjugate primes (`exists_pi1geo_smul`).
* `exists_bres_eq`: every `k0`-compatible `χ : R0 →+* K_U` with nonzero kernel is `bres Q` of a boundary prime
  (lying over, `exists_frob_pow_of_finite`, then `φ^j`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section FinFrob

end FinFrob

section Bres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [hp : Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)

theorem bres_congr {Q Q' : Ideal (proChart A K R0)} (hQQ : Q = Q') (hQ : IsBdryPrime A K R0 Q)
    (hQ' : IsBdryPrime A K R0 Q') : bres he hζ hgood Q hQ = bres he hζ hgood Q' hQ' := by
  subst hQQ
  rfl

theorem bres_const (Q : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q) {r : R0}
    (hr : IsConst (p ^ e) (algebraMap R0 (maxUnram A K) r)) :
    bres he hζ hgood Q hQ r = algebraMap R0 (maxUnram A K) r := by
  have h2 := bres_eq he hζ hgood Q hQ (c := algebraMap R0 (proChart A K R0) r) hr (by rw [sub_self]; exact zero_mem _)
  rw [h2]
  rfl

theorem bres_geo {g : Pi1 A K} (hg : g ∈ pi1geo A K (p ^ e)) (Q : Ideal (proChart A K R0))
    (hQ : IsBdryPrime A K R0 Q) :
    bres he hζ hgood (g • Q) (isBdryPrime_smul A K R0 g hQ) = bres he hζ hgood Q hQ :=
  RingHom.ext fun r => (bres_smul he hζ hgood g Q hQ r).trans
    ((mem_pi1geo A K _ g).1 hg _ (bres_isConst he hζ hgood Q hQ r))

theorem bres_frob {φ : Pi1 A K} (hφ : IsFrobLift A K (p ^ e) φ) (Q : Ideal (proChart A K R0))
    (hQ : IsBdryPrime A K R0 Q) (r : R0) :
    bres he hζ hgood (φ • Q) (isBdryPrime_smul A K R0 φ hQ) r = bres he hζ hgood Q hQ r ^ (p ^ e) :=
  (bres_smul he hζ hgood φ Q hQ r).trans (hφ _ (bres_isConst he hζ hgood Q hQ r))

end Bres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' coe_piInf X_ne_zero' span_piInf_isMaximal residue_bijective piInf_ne_zero)

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

variable {K S}

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]

theorem finrank_quot_span [FDQ K S] {a : S} (ha : a ≠ 0) :
    finrank K (S ⧸ Ideal.span {a}) = ∑ P ∈ (finite_cnt ha).toFinset, cnt P a * deg K P := by
  have h := dq_span_eq (K := K) ha
  rw [dq_eq_finrank (FDQ.finite a ha)] at h
  exact_mod_cast h

end Generic

section OinfDim

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

variable {K}

theorem finrank_quot_Oinf {y : Oinf K} (hy : y ≠ 0) :
    Module.Finite K (Oinf K ⧸ Ideal.span {y}) ∧
      finrank K (Oinf K ⧸ Ideal.span {y}) = (-(y : RatFunc K).intDegree).toNat :=
  finite_of_dq_eq (dq_span_Oinf hy)

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_B =====
section

/-!
# Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)

Port of the second half of `RR_B` (S3-RR) from a finite `Fq` to an arbitrary field `K`, using the
`ℕ∞`-valued codimension `cd` and `Data.AxiomsK` of part A.  The definitions (`gamma`, `iota`,
`genus`, `Omega`, `wsmul`, `IsCanonical`) and the `General` lemmas of `RR_B` are reused unchanged.
Main results: `cd_adelesK` (`dim A/(A(D)+F) = iota D`), `finrank_OmegaK`, `exists_eq_wsmulK`,
`exists_isCanonicalK`, `riemannRochK` (`ℓ D - ℓ (W - D) = deg D + ℓ 0 - g`), `degD_canonicalK`,
`ell_eq_of_large_degDK` (`ℓ D = deg D + ℓ 0 - g` once `deg D > 2g - 2ℓ 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] {d : Data K F ι}

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

/-- `ℓ W = g`. -/
theorem ell_canonicalK (hd : d.AxiomsK) {W : ι →₀ ℤ} (hW : d.IsCanonical W) : d.ell W = d.genus := by
  have := riemannRochK hd hW 0
  rw [sub_zero, degD_zero] at this
  omega

/-- `deg W = 2g - 2ℓ 0` (`= 2g - 2` for constant field `K`). -/
theorem degD_canonicalK (hd : d.AxiomsK) {W : ι →₀ ℤ} (hW : d.IsCanonical W) :
    d.degD W = 2 * d.genus - 2 * d.ell 0 := by
  have h1 := riemannRochK hd hW W
  have h2 := ell_canonicalK hd hW
  rw [sub_self] at h1
  rw [h2] at h1
  linarith

/-- `ℓ D = deg D + ℓ 0 - g` once `deg D > 2g - 2ℓ 0`. -/
theorem ell_eq_of_large_degDK (hd : d.AxiomsK) {D : ι →₀ ℤ}
    (hD : 2 * (d.genus : ℤ) - 2 * d.ell 0 < d.degD D) :
    (d.ell D : ℤ) = d.degD D + d.ell 0 - d.genus := by
  obtain ⟨W, hW⟩ := exists_isCanonicalK hd
  have h1 := riemannRochK hd hW D
  have h0 : d.ell (W - D) = 0 := by
    apply ell_eq_zero_of_degD_negK hd
    rw [degD_sub, degD_canonicalK hd hW]; linarith
  rw [h0, Nat.cast_zero, sub_zero] at h1
  exact h1

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_Exact =====
section

/-!
# S4-JacLaw, file O6a: exact poles from hyperplane conditions

* The places at infinity are finitely many (each contains `1/x`): `Finite` instance.
* `Linf_mono`.
* `exactPole_of_not_mem`: a nonzero `s ∈ L(N P∞) ∩ B` outside every hyperplane `L(N P∞ - P')`
  (`P'` at infinity) has an exact pole of order `N` at `P∞` and no other zero or pole at infinity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section Exact

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

instance finite_infPlaces : Finite (HeightOneSpectrum (Places.Rinf K F)) := by
  have hfin : {P : HeightOneSpectrum (Places.Rinf K F) | P.asIdeal ∣ Ideal.span {piR K F}}.Finite :=
    Ideal.finite_factors (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact piR_ne_zero)
  refine Set.finite_univ_iff.mp (hfin.subset fun P _ => ?_)
  exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (piR_mem P))

end Exact

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacSymB_Map =====
section

/-!
# S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants

`xMap f : X^g → Y^g` and `symMap f : Sym^g → Sym^g` for an algebra map `f : B → B'`. Over a field, a surjective `f` has a
linear section `s`, and `s^⊗g` is `S_g`-equivariant, so `symMap f` is surjective in every characteristic.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section Map

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

@[simp] theorem symMap_coe (f : B →ₐ[k] B') (x : SymRing k B g) : (symMap f x : XPow k B' g) = xMap f x := rfl

end Map

section Section

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Noeth =====
section

/-!
# S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`

`X^g` and `Sym^g X` are of finite type over `k` (Artin-Tate for the invariants), `X^g` is a finite `Sym^g X`-module,
`Sym^g X` is Noetherian, `symMap` is functorial, and the kernel of a `k`-point of a ring `≃ₐ` a polynomial ring in `g`
variables is generated by `g` elements.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Comp

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {B'' : Type*} [CommRing B''] [Algebra k B''] {g : ℕ}

theorem symMap_comp (f : B →ₐ[k] B') (f' : B' →ₐ[k] B'') :
    symMap (g := g) (f'.comp f) = (symMap f').comp (symMap f) := by
  ext x
  change xMap (f'.comp f) (x : XPow k B g) = xMap f' (xMap f x)
  rw [xMap_comp]
  rfl

end Comp

section Noeth

end Noeth

section Point

end Point

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_SymLoc =====
section

/-!
# S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)

If `B → B'` is injective and `B' = B[1/w]`, then `Sym^g B' = (Sym^g B)[1/N w]` with `N w = ∏_l w_l` (over a field `k`).
So the chart maps `Spec Sym^g B_A' → Spec Sym^g B_A` are open immersions.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section SymLoc

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

theorem symMap_id : symMap (g := g) (AlgHom.id k B) = AlgHom.id k (SymRing k B g) := by
  ext x
  change xMap (AlgHom.id k B) (x : XPow k B g) = x
  rw [xMap_id]
  rfl

theorem symMap_injective (f : B →ₐ[k] B') (hf : Function.Injective f) : Function.Injective (symMap (g := g) f) :=
  fun x y hxy => Subtype.ext (xMap_injective f hf (by
    have := congrArg (fun z : SymRing k B' g => (z : XPow k B' g)) hxy
    simpa only [symMap_coe] using this))

theorem symMap_normS (f : B →ₐ[k] B') (w : B) : symMap (g := g) f (normS k w) = normS k (f w) := by
  apply Subtype.ext
  rw [symMap_coe, normS_coe, normS_coe, xMap_prod_inc]

/-- `Sym^g B' = (Sym^g B)[1/N w]` when `B' = B[1/w]` (`B → B'` injective). -/
theorem isLocalization_symMap (f : B →ₐ[k] B') (hf : Function.Injective f) (w : B) (hu : IsUnit (f w))
    (hs : ∀ b' : B', ∃ (n : ℕ) (b : B), f b = f w ^ n * b') :
    letI := (symMap (g := g) f).toRingHom.toAlgebra
    IsLocalization.Away (normS k (g := g) w) (SymRing k B' g) := by
  letI := (symMap (g := g) f).toRingHom.toAlgebra
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · change IsUnit (symMap f (normS k w))
    rw [symMap_normS]
    obtain ⟨v, hv⟩ := hu
    refine ⟨⟨normS k (f w), normS k (↑v⁻¹ : B'), ?_, ?_⟩, rfl⟩
    · rw [← normS_mul, ← hv, Units.mul_inv, normS_one]
    · rw [← normS_mul, ← hv, Units.inv_mul, normS_one]
  · intro s
    obtain ⟨n, u, hu'⟩ := exists_xMap_eq f w hs (s : XPow k B' g)
    have h1 : (∏ l, inc l (f w)) ^ n * (s : XPow k B' g) =
        ((normS k (g := g) (f w) ^ n * s : SymRing k B' g) : XPow k B' g) := by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, normS_coe]
    have hinv : u ∈ SymRing k B g := by
      rw [mem_symRing]
      intro σ
      apply xMap_injective f hf
      rw [xMap_smul, hu', h1, smul_symRing]
    refine ⟨n, ⟨u, hinv⟩, ?_⟩
    change s * symMap f (normS k w) ^ n = symMap f ⟨u, hinv⟩
    apply Subtype.ext
    rw [symMap_normS, symMap_coe]
    change _ = xMap f u
    rw [hu', h1, mul_comm]
  · intro a b hab
    exact ⟨0, by rw [pow_zero, one_mul, one_mul]; exact symMap_injective f hf hab⟩

end SymLoc

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_GenPoly =====
section

/-!
# S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)

For `w ∈ B`, `E(w) = ∏_l (1 - inc_l(w) X) ∈ X^g(B)[X]` has symmetric coefficients, so it comes from
`genPoly w ∈ Sym^g(B)[X]`. Facts: naturality in `B`; `E(w)(t) = N(1 - t w)`; the Taylor identity
`N(1 - t a) · E(b) = E(a)(X + t)` when `(1 - t a) b = a`; and `reflect g E(w) = ∏_l (X - w_l)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section GenPoly

open Polynomial

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

theorem symMap_genPoly {B' : Type*} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') (w : B) :
    (genPoly (k := k) (g := g) w).map (symMap f).toRingHom = genPoly (f w) := by
  apply map_val_injective
  rw [Polynomial.map_map, map_genPoly]
  have e : (SymRing k B' g).val.toRingHom.comp (symMap (g := g) f).toRingHom =
      (xMap f).toRingHom.comp (SymRing k B g).val.toRingHom := RingHom.ext fun _ => rfl
  rw [e, ← Polynomial.map_map, map_genPoly]
  simp only [genE, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← AlgHom.comp_apply, xMap_inc, AlgHom.comp_apply]

end GenPoly

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacChunkA_Pt =====
section

/-!
# Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`

For a strict chunk `C` with `H := C.H` and `G := G C.H`:
* `ι_eq_iff_mul`: for closed `x y`, `ι σ x = ι τ y ↔ σ λ_x = τ λ_y`;
* `Pt C : {g : G // IsClosed {g}} → C.H`, `ι σ x ↦ σ λ_x` (`Pt_ι`), equivariant for the left action (`Pt_L`);
* `PtEquiv C : {g : G // IsClosed {g}} ≃ C.H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Charts

end Charts

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- Closed points of the glued scheme `G` are the elements of `H`. -/
noncomputable def PtEquiv : {g : G C.H // IsClosed {g}} ≃ C.H :=
  Equiv.ofBijective C.Pt ⟨C.Pt_injective, C.Pt_surjective⟩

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
/-- `Pt` as a total function into `Bir k X` (value `1` away from closed points). -/
noncomputable def PtT (g : G C.H) : Bir k X := if hg : IsClosed {g} then (C.Pt ⟨g, hg⟩ : Bir k X) else 1

lemma PtT_eq (g : G C.H) (hg : IsClosed {g}) : C.PtT g = (C.Pt ⟨g, hg⟩ : Bir k X) := by rw [PtT, dif_pos hg]

lemma PtT_mem (g : G C.H) : C.PtT g ∈ C.H := by
  by_cases hg : IsClosed {g}
  · rw [C.PtT_eq g hg]; exact (C.Pt ⟨g, hg⟩).2
  · rw [PtT, dif_neg hg]; exact one_mem _

lemma PtT_ι (σ : C.H) (x : X) (hx : IsClosed {x}) : C.PtT (ι C.H σ x) = (σ : Bir k X) * C.lamT x := by
  rw [C.PtT_eq _ (isClosed_ι C.H σ x hx), C.Pt_ι σ x hx, C.lamT_eq x hx]

lemma PtT_inj (g g' : G C.H) (hg : IsClosed {g}) (hg' : IsClosed {g'}) (h : C.PtT g = C.PtT g') : g = g' := by
  rw [C.PtT_eq g hg, C.PtT_eq g' hg'] at h
  exact congrArg Subtype.val (C.Pt_injective (Subtype.ext h))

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

lemma isClosed_Ωval (q : C.Ω) (hq : IsClosed ({q} : Set C.Ω.toScheme)) : IsClosed {q.1} :=
  isClosed_singleton_apply (C.Ω.ι ≫ pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫ X ↘ Spec (.of k))
    (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫ X ↘ Spec (.of k)) C.Ω.ι rfl q hq

end StrictChunk

lemma isClosed_of_inj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : A → B) (hf : Continuous f)
    (hi : Function.Injective f) (a : A) (h : IsClosed ({f a} : Set B)) : IsClosed ({a} : Set A) := by
  have e : f ⁻¹' {f a} = {a} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact hi.eq_iff
  rw [← e]; exact h.preimage hf

instance (H : Subgroup (Bir k X)) : IsLocallyNoetherian (G H) := LocallyOfFiniteType.isLocallyNoetherian (sG H)

variable [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- The structure map of `G ×_k X`. -/
noncomputable abbrev sGX : pullback (sG C.H) (X ↘ Spec (.of k)) ⟶ Spec (.of k) :=
  pullback.fst (sG C.H) (X ↘ Spec (.of k)) ≫ sG C.H

lemma act_over (σ : C.H) : (C.m ≫ ι C.H σ) ≫ sG C.H = (C.Ω.ι ≫ C.jA σ) ≫ C.sGX := by
  simp only [sGX, Category.assoc, ι_sG, C.jA_fst_assoc, C.m_over]

lemma act_cov (t : (pullback (sG C.H) (X ↘ Spec (.of k)) : Scheme.{u})) (ht : IsClosed {t}) :
    ∃ σ : C.H, ∃ p : C.Ω.toScheme, (C.Ω.ι ≫ C.jA σ) p = t := by
  have hg : IsClosed {pullback.fst (sG C.H) (X ↘ Spec (.of k)) t} :=
    isClosed_singleton_apply C.sGX (G C.H ↘ Spec (.of k)) _ rfl t ht
  have hy : IsClosed {pullback.snd (sG C.H) (X ↘ Spec (.of k)) t} :=
    isClosed_singleton_apply C.sGX (X ↘ Spec (.of k)) _ pullback.condition.symm t ht
  obtain ⟨σ, x, hx⟩ := exists_chart C.H (pullback.fst (sG C.H) (X ↘ Spec (.of k)) t)
  have hxc : IsClosed {x} := isClosed_of_ι C.H σ x (by rw [hx]; exact hg)
  obtain ⟨z, hzΩ, hz, hzy⟩ := C.fib_right _ hy
  have hu := isClosed_fst z hz
  let σ' : C.H := ⟨(σ : Bir k X) * C.lamB x hxc * (C.lamB _ hu)⁻¹,
    mul_mem (mul_mem σ.2 (C.lamB_mem_H x hxc)) (inv_mem (C.lamB_mem_H _ hu))⟩
  have e1 : ι C.H σ' (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) z) = ι C.H σ x :=
    (C.ι_eq_iff_mul σ' σ _ hu x hxc).2 (inv_mul_cancel_right _ _)
  refine ⟨σ', ⟨z, hzΩ⟩, ?_⟩
  have hc : IsClosed {C.jA σ' z} :=
    isClosed_singleton_apply (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫ X ↘ Spec (.of k)) C.sGX
      (C.jA σ') (by simp only [sGX, C.jA_fst_assoc, ι_sG]) z hz
  exact closedPoint_pullback_ext (sG C.H) (X ↘ Spec (.of k)) (C.jA σ' z) t hc ht
    ((C.jA_fst_apply σ' z).trans (e1.trans hx)) ((C.jA_snd_apply σ' z).trans hzy)

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_R =====
section

/-!
# Group chunk B2 (unit S4-JacChunkB): right translations of `G`

* `Rb b`: `g ↦ act (g, b)`, value `PtT g * λ_b`;
* `Rinv b`: glued from `ι σ ∘ ρ_b⁻¹` on the target of `ρ_b`, value `PtT g * λ_b⁻¹`;
* `exists_R`: for every `τ ∈ H` a `k`-endomorphism `R` of `G` with `PtT (R g) = PtT g * τ` at closed points.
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

section Rinv

variable (b : X) (hb : IsClosed {b})

lemma rinv_comp (σ τ : C.H) (p p' : (C.rho b hb).symm.toPartialMap.domain.toScheme)
    (hp : IsClosed {p}) (hp' : IsClosed {p'})
    (e : ((C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ) p =
      ((C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H τ) p') :
    ((C.rho b hb).symm.toPartialMap.hom ≫ ι C.H σ) p = ((C.rho b hb).symm.toPartialMap.hom ≫ ι C.H τ) p' := by
  have hq : IsClosed {p.1} := isClosed_val (k := k) _ p hp
  have hq' : IsClosed {p'.1} := isClosed_val (k := k) _ p' hp'
  obtain ⟨hw, hl⟩ := C.rhoInv_spec b hb p hq
  obtain ⟨hw', hl'⟩ := C.rhoInv_spec b hb p' hq'
  have h1 := (C.ι_eq_iff_mulT σ τ _ hq _ hq').1 e
  show ι C.H σ ((C.rho b hb).symm.toPartialMap.hom p) = ι C.H τ ((C.rho b hb).symm.toPartialMap.hom p')
  rw [C.ι_eq_iff_mulT σ τ _ hw _ hw', hl, hl', ← mul_assoc, ← mul_assoc, h1]

/-- Right translation by `λ_b⁻¹`. -/
noncomputable def Rinv : G C.H ⟶ G C.H :=
  glueG C.H (sG C.H) (fun _ : C.H => (C.rho b hb).symm.toPartialMap.domain.toScheme)
    (fun σ => (C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ)
    (fun σ => (C.rho b hb).symm.toPartialMap.hom ≫ ι C.H σ) (C.rinv_cov b hb) (C.rinv_over b hb) (C.rinv_comp b hb)

lemma Rinv_over : C.Rinv b hb ≫ sG C.H = sG C.H :=
  glueG_over C.H (sG C.H) (fun _ : C.H => (C.rho b hb).symm.toPartialMap.domain.toScheme)
    (fun σ => (C.rho b hb).symm.toPartialMap.domain.ι ≫ ι C.H σ)
    (fun σ => (C.rho b hb).symm.toPartialMap.hom ≫ ι C.H σ) (C.rinv_cov b hb) (C.rinv_over b hb) (C.rinv_comp b hb)

end Rinv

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

/-- The closed point of `G` named by `h ∈ H`. -/
noncomputable def ptH (h : C.H) : G C.H := (C.PtEquiv.symm h).1

lemma isClosed_ptH (h : C.H) : IsClosed {C.ptH h} := (C.PtEquiv.symm h).2

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Smooth =====
section

/-!
# Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`

* `smooth_sG`: `G` is smooth over `k` (Mathlib `smooth_of_grpObj`);
* `kptH h`: the `k`-point named by `h ∈ H`; `transitive`: right translations act transitively on `G(k)`;
* `denseRange_ι1`: the chart `ι 1 : X ⟶ G` is an open immersion with dense range;
* `mu_ι1`: on `Ω`, `μ ∘ (ι 1 × ι 1) = ι 1 ∘ m` (the group law extends the chunk law).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- The `k`-point of `G` named by `h ∈ H`. -/
noncomputable def kptH (h : C.H) : 𝟙_ (Over (Spec (.of k))) ⟶ C.GO :=
  Over.homMk (pointOfClosedPoint (sG C.H) (C.ptH h) (C.isClosed_ptH h)) (pointOfClosedPoint_comp _ _ _)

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

lemma PhiHom_apply (hψ : ChunkAdd C ψ) (hcomm : ∀ σ τ : C.H, σ * τ = τ * σ) (σ : C.H) :
    PhiHom hψ hcomm σ = Multiplicative.ofAdd (Phi ψ σ.1) := rfl

theorem PhiHom_injective (hψ : ChunkAdd C ψ) (hcomm : ∀ σ τ : C.H, σ * τ = τ * σ) (hrig : ChunkRigid C ψ) :
    Function.Injective (PhiHom hψ hcomm) := by
  refine (injective_iff_map_eq_one _).2 fun σ h => Subtype.ext (eq_one_of_Phi hψ hcomm hrig σ.1 σ.2 ?_)
  rw [PhiHom_apply] at h
  exact ofAdd_eq_one.1 h

end PicH

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Glue =====
section

/-!
# S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)

The charts `Spec Sym^g B_A` (`A` a nonempty finite subset of `k`) form a diagram of open immersions
(`Sym^g B_A' = (Sym^g B_A)[1/N w]`, file SymLoc), and the diagram is locally directed: a prime of `Sym^g B_K` that
avoids `N w_{K,I}` and `N w_{K,J}` avoids `N w_{K,I ∪ J}`, because `w_{K,I} w_{K,J} = w_{K,I ∪ J} w_{K,(I∖K) ∩ (J∖K)}`.
`Sym^g X` is the colimit (Mathlib's locally directed gluing).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace RamanujanPetersson.JacSym

section GlueAlg

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F} {g : ℕ}

variable (x g) in
/-- The restriction map `Sym^g B_A → Sym^g B_A'` for `A ⊆ A'`. -/
noncomputable def chartMap {A A' : Finset k} (h : A ⊆ A') :
    SymRing k (chartRing x A) g →ₐ[k] SymRing k (chartRing x A') g :=
  symMap (Subalgebra.inclusion (chartRing_mono x h))

end GlueAlg

section GlueScheme

universe u

end GlueScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacComplete_AJCo =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`

`X1 K F = SymX K x 1` (`x = algebraMap K[X] F X`): the charts `Spec Sym¹ B_A` glued (JacSymB).
* `diag1 : B →ₐ Sym¹ B` (the single tensor factor) and its naturality `symMap_diag1`;
* `isReduced_X1`; `plA A θ`, the center of a `K`-point `θ` of `B_A` (`isCenter_plA`, `plA_restrict`);
* `chartAJ P0 A : chart A ⟶ J` (`Rfin (SynF c) ≅ B_{c} ⊆ B_A → Sym¹ B_A`, then `ajChart P0 c`), value `chartAJ_kpt`;
* **`ajX1 P0 : X1 K F ⟶ J`** glued (`JacChunk.glueY`); `ajX1_over`, **`ajX1_apply`**: the value at the closed
  point `colimit.ι A (kpt ψ)` is `ajPt P0 (plA A (ψ.comp diag1))` (class `[Q] - [P0]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
-- the instance diamonds on the nested localizations need nested synthPending (diagnostics, session 20)
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Diag

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B]

theorem symMap_diag1 {B' : Type*} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') :
    (symMap (g := 1) f).comp diag1 = diag1.comp f :=
  AlgHom.ext fun b => Subtype.ext (by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, symMap_coe, diag1_coe, diag1_coe, ← AlgHom.comp_apply, xMap_inc,
      AlgHom.comp_apply])

end Diag

section AJ1

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite

end AJ1

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacDivisors_G =====
section

/-!
# S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
* `invertible_of_forall_isMaximal`: a nonzero ideal of a domain that is principal near every
  maximal ideal is an invertible module.
* `exists_dvd_of_ufd_localization`: a height-one prime `p` is principal near `Q` when `R_Q` is a UFD.
* `uniqueFactorizationMonoid_of_isRegularLocalRing` (O9).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal

universe u

variable {R : Type u} [CommRing R]

/-- O9 (Auslander-Buchsbaum): a regular local ring is a UFD. -/
theorem uniqueFactorizationMonoid_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R := by
  obtain ⟨k, hk⟩ := exists_nat_ringKrullDim_eq (R := R)
  exact uniqueFactorizationMonoid_aux k R hk

end RamanujanPetersson.JacDivisors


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

variable {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (π : X ⟶ S)
  (C : X.IdealSheafData) (O : X.Opens)

/-- The chart hypothesis `H` of `isPullback_fibre` for the pencil. -/
theorem pencil_H (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {f : X.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1) (hfin : (Function.support (div X f)).Finite)
    (g : Γ(X, O)) (hO : genericPoint X ∈ O)
    (hg : ∀ x (hx : x ∈ O),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ O x hx g) = f / (f - 1))
    (J : X.IdealSheafData) (n : ℤ)
    (hJ : J = effI (div X f) ⊔ C ∧ n = 0 ∨ J = effI (-div X f) ⊔ C ∧ n = 1)
    (l : Γ(S, ⊤)) (hl : l = n) (x : X) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ ∃ a h : Γ(X, W),
      J.ideal W ≤ Ideal.span {h} ⊔ C.ideal W ∧
      (ιCO C O).app W a * (COo C O).toScheme.presheaf.map (homOfLE le_top).op
        (gCO C O g - (ιCO C O ≫ π).appTop l) = (ιCO C O).app W h := by
  obtain ⟨W, hxW, u, v, h, hJW, hK, -⟩ := pencil_chart C hufd hf hf1 hfin J n hJ x
  refine ⟨W, hxW, u - v, h, hJW.le, hid_of_res π C O g l W _ _ ?_⟩
  have hηW : genericPoint X ∈ (W : X.Opens) :=
    ((genericPoint_spec X).mem_open_set_iff W.1.isOpen).mpr ⟨x, trivial, hxW⟩
  haveI : Nonempty (W : X.Opens) := ⟨⟨x, hxW⟩⟩
  haveI : Nonempty O := ⟨⟨_, hO⟩⟩
  have hg' := hg _ hO
  apply res_eq_of_germ (genericPoint X) (show genericPoint X ∈ O ⊓ (W : X.Opens) from ⟨hO, hηW⟩)
  simp only [map_sub, Scheme.algebraMap_germ_eq_germToFunctionField] at hK hg'
  simp only [hl, map_intCast, map_mul, map_sub, TopCat.Presheaf.germ_res_apply,
    Scheme.algebraMap_germ_eq_germToFunctionField]
  rw [hg']
  exact hK

variable {C O} in
/-- Points of the fibre lie in the regular locus of `f / (f - 1)`. -/
lemma pencil_supp_le (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {f : X.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1) (hfin : (Function.support (div X f)).Finite)
    (hreg : ∀ x : X, f / (f - 1) ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) →
      x ∈ O)
    (hCPN : ∀ y, y ∈ C.support → y ∈ (effI (div X f)).support → y ∉ (effI (-div X f)).support)
    (J : X.IdealSheafData) (n : ℤ)
    (hJ : J = effI (div X f) ⊔ C ∧ n = 0 ∨ J = effI (-div X f) ⊔ C ∧ n = 1) :
    (J.support : Set X) ⊆ O := by
  intro x hx
  obtain ⟨W, hxW, u, v, h, -, hK, hU⟩ := pencil_chart C hufd hf hf1 hfin J n hJ x
  have hu := hU hCPN hx
  apply hreg x
  refine ⟨n + X.presheaf.germ W x hxW h * ↑hu.unit⁻¹, ?_⟩
  have hne : algebraMap (X.presheaf.stalk x) X.functionField
      (X.presheaf.germ W x hxW (u - v)) ≠ 0 := (hu.map _).ne_zero
  rw [map_add, map_intCast, map_mul, map_units_inv, IsUnit.unit_spec, ← hK, mul_right_comm,
    mul_inv_cancel₀ hne, one_mul]
  ring

theorem pencil_hg (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {f : X.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1) (hfin : (Function.support (div X f)).Finite)
    (g : Γ(X, O))
    (hg : ∀ x (hx : x ∈ O),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ O x hx g) = f / (f - 1))
    (hCPN : ∀ y, y ∈ C.support → y ∈ (effI (div X f)).support → y ∉ (effI (-div X f)).support)
    (J : X.IdealSheafData) (n : ℤ)
    (hJ : J = effI (div X f) ⊔ C ∧ n = 0 ∨ J = effI (-div X f) ⊔ C ∧ n = 1)
    (hCJ : C ≤ J) (hJO : (J.support : Set X) ⊆ O) (l : Γ(S, ⊤)) (hl : l = n) :
    (mCO C O J hCJ hJO).appTop (gCO C O g) = (J.subschemeι ≫ π).appTop l := by
  have e1 : (mCO C O J hCJ hJO).appTop (gCO C O g) =
      J.subschemeι.appLE O ⊤ (top_le_preimage J hJO) g := by
    show (mCO C O J hCJ hJO).app ⊤ (gCO C O g) = _
    rw [← Scheme.Hom.appLE_eq_app, gCO, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      appLE_congr_hom (mCO_ιCO C O J hCJ hJO)]
    rfl
  rw [e1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  refine appLE_eq_of_local _ O _ g _ fun y => ?_
  have hxJ : J.subschemeι y ∈ (J.support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩
  obtain ⟨W, hxW, u, v, h, hJW, hK, hU⟩ :=
    pencil_chart C hufd hf hf1 hfin J n hJ (J.subschemeι y)
  refine ⟨W, hxW, u - v, h, hU hCPN hxJ, ?_, ?_⟩
  · have hh : h ∈ J.ideal W := hJW ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self h)
    rw [← Scheme.IdealSheafData.ker_subschemeι_app] at hh
    exact hh
  · apply IsFractionRing.injective (X.presheaf.stalk (J.subschemeι y)) X.functionField
    simp only [hl, map_intCast, map_mul, map_sub, hg _ (hJO hxJ)] at hK ⊢
    exact hK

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

end NZD

section Chart

variable {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (π : X ⟶ S)
  (C : X.IdealSheafData) (O : X.Opens)

/-- `flat_famL`'s non-zero-divisor hypothesis at a point of the fibre. -/
theorem hy_pencil (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {f : X.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1) (hfin : (Function.support (div X f)).Finite)
    (g : Γ(X, O)) (hO : genericPoint X ∈ O)
    (hg : ∀ x (hx : x ∈ O),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ O x hx g) = f / (f - 1))
    (hCPN : ∀ y, y ∈ C.support → y ∈ (effI (div X f)).support → y ∉ (effI (-div X f)).support)
    (hAss : ∀ ξ ∈ assSet C, ξ ∉ (effI (div X f)).support ∧ ξ ∉ (effI (-div X f)).support)
    (J : X.IdealSheafData) (n : ℤ)
    (hJ : J = effI (div X f) ⊔ C ∧ n = 0 ∨ J = effI (-div X f) ⊔ C ∧ n = 1)
    (l : Γ(S, ⊤)) (hl : l = n) (x : (COo C O).toScheme) (hxJ : ιCO C O x ∈ J.support) :
    ∀ b : (COo C O).toScheme.presheaf.stalk x,
      (COo C O).toScheme.presheaf.germ ⊤ x trivial
        (gCO C O g - (ιCO C O ≫ π).appTop l) * b = 0 → b = 0 := by
  obtain ⟨W, hxW, a, h, hu, hh, hid⟩ :=
    pencil_chart2 π C O hufd hf hf1 hfin g hO hg hCPN hAss J n hJ l hl _ hxJ
  intro b hb
  have hx : x ∈ ιCO C O ⁻¹ᵁ (W : X.Opens) := hxW
  have e := congrArg ((COo C O).toScheme.presheaf.germ _ x hx) hid
  rw [map_mul, TopCat.Presheaf.germ_res_apply] at e
  have hua : IsUnit ((COo C O).toScheme.presheaf.germ _ x hx ((ιCO C O).app W a)) := by
    have e2 := Scheme.Hom.germ_stalkMap_apply (ιCO C O) (W : X.Opens) x hx a
    have h3 := hu.map ((ιCO C O).stalkMap x).hom
    rw [e2] at h3
    exact h3
  apply nzd_germ_CO C O W hh x hx b
  rw [← e, mul_assoc, hb, mul_zero]

end Chart

section Len

end Len

end RamanujanPetersson.IntersectB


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

section Abstract

end Abstract

section Variety

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- An injective differential gives `deg φ = #Ker φ(k)`. -/
theorem degree_eq_card_of_injective (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    [IsIntegral A.left] [IsDominant φ.left] (hinj : Function.Injective (dφ φ)) :
    degree φ.left = Nat.card (kerPts A φ) := by
  have hsep := isSeparable_of_injective φ hinj
  letI := ffAlgebra φ.left
  rw [(isogDeg_L24 A φ).1, (card_kerPts A φ).2.1]
  exact (Field.finSepDegree_eq_finrank_of_isSeparable (F := A.left.functionField)
    (E := A.left.functionField)).symm

end Variety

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

/-- **L27 (separability criterion).** An injective differential makes `φ` a dominant isogeny
with `K(A) / φ^* K(A)` separable and `deg φ = #Ker φ(k)`. -/
theorem separable_of_injective (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    [IsIntegral A.left] (hinj : Function.Injective (dφ φ)) :
    ∃ _ : IsDominant φ.left,
      @Algebra.IsSeparable A.left.functionField A.left.functionField _ _ (ffAlgebra φ.left) ∧
      degree φ.left = Nat.card (kerPts A φ) := by
  have := isDominant_of_quasiFiniteAt φ (pt A 1) (quasiFiniteAt_of_injective φ hinj)
  exact ⟨this, isSeparable_of_injective φ hinj, degree_eq_card_of_injective φ hinj⟩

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

/-- One more translate still meets the intersection (induction step of L36). -/
theorem step (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x)) {g : ℕ}
    (hg : ∃ x : A.left, (g : ℕ∞) ≤ Order.height x) {D : AlgebraicCycle A.left ℤ}
    (hW : D ∈ weilDivisors A.left)
    (hsep : ∀ b b' : 𝟙_ (Over (Spec (.of k))) ⟶ A, b ≠ b' → ∃ a,
      pt A (b * a) ∈ ((effI D).support : Set A.left) ∧
        pt A (b' * a) ∉ ((effI D).support : Set A.left))
    {i : ℕ} (hi : i < g) (a' : Fin i → (𝟙_ (Over (Spec (.of k))) ⟶ A))
    (hne : ((Zid A (fun _ => effI D) a').support : Set A.left).Nonempty)
    (b : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    ((Zid A (fun _ => effI D) (Fin.snoc a' b)).support : Set A.left).Nonempty := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have hfin : (Function.support D).Finite := support_finite_of_compact D
  have hSc := (Zid A (fun _ => effI D) a').support.isClosed
  obtain ⟨w0, hw0⟩ := exists_pt_mem A _ hSc.isLocallyClosed hne
  obtain ⟨z, hzS, hz0, hzy⟩ := pit_transl A hufd hW hfin a' hw0
    (lt_of_lt_of_le (by exact_mod_cast hi) (le_coheight_closed A hg _ (isClosed_pt A w0)))
  have hZ := infinite_pts A _ hSc hzS hzy hz0
  have := isProper_famP A (fun _ : Fin (i + 1) => effI D)
  have hT : IsClosed ((slice A a').left ⁻¹' Set.range (famP A (fun _ : Fin (i + 1) => effI D))) :=
    (famP A _).isClosedMap.isClosed_range.preimage (slice A a').left.continuous
  have hmemT : ∀ b', pt A b' ∈ (slice A a').left ⁻¹' Set.range (famP A (fun _ : Fin (i + 1) => effI D))
      ↔ ((Zid A (fun _ => effI D) (Fin.snoc a' b')).support : Set A.left).Nonempty := fun b' => by
    show (slice A a').left (pt A b') ∈ Set.range (famP A (fun _ : Fin (i + 1) => effI D)) ↔ _
    rw [← pt_comp, comp_slice, mem_range_famP_iff]
    simp only [ptOf_proj]
  have hsub : (⋃ w ∈ {w | pt A w ∈ ((Zid A (fun _ => effI D) a').support : Set A.left)},
      (ltransl A w).left ⁻¹' ((effI D).support : Set A.left)) ⊆
        (slice A a').left ⁻¹' Set.range (famP A (fun _ : Fin (i + 1) => effI D)) := by
    refine Set.iUnion₂_subset fun w hw => ?_
    have hc : IsClosed ((ltransl A w).left ⁻¹' ((effI D).support : Set A.left)) :=
      (effI D).support.isClosed.preimage (ltransl A w).left.continuous
    rw [← closure_inter_closedPoints hc]
    refine closure_minimal ?_ hT
    rintro x ⟨hx, hxc⟩
    obtain ⟨b', rfl⟩ := exists_pt_eq A x hxc
    refine (hmemT b').2 ⟨pt A w, (mem_supp_snoc A _ a' b' _).2 ⟨hw, ?_⟩⟩
    rw [transl_pt, ← ltransl_pt]
    exact hx
  have hTu := closure_minimal hsub hT
  rw [transl_dense A hW hsep _ hZ] at hTu
  exact (hmemT b).1 (hTu (Set.mem_univ _))

end RamanujanPetersson.IntersectC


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

/-- Translation invariance of `(D^g)` under the Cartier pull-back. -/
theorem iform_cpull_transl (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (b : 𝟙_ (Over (Spec (.of k))) ⟶ A) {D : AlgebraicCycle A.left ℤ} (hD : D ∈ weilDivisors A.left)
    (hD0 : ∀ z, 0 ≤ D z) (hA : Avoid (transl A b).left D) :
    iform A g hdim (fun _ => cpull (transl A b).left D) = iform A g hdim (fun _ => D) := by
  have h := iform_cpull_comp A g hdim (𝟙 A) b hD hD0 (by rwa [Category.id_comp])
  rwa [Category.id_comp, Over.id_left, degree_id, Nat.cast_one, _root_.one_mul] at h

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

theorem dφ_polyEnd_injective (π : A ⟶ A) [IsMonHom π] (hπ : dφ π = 1) (p : ℕ) [CharP k p]
    (F : ℤ[X]) (hp : ¬ (p : ℤ) ∣ F.coeff 0) : Function.Injective (dφ (polyEnd π F)) := by
  rw [injective_iff_map_eq_one]
  intro t ht
  rw [tan_eq_one_iff] at ht ⊢
  intro r
  have h := ht r
  rw [coeff_dφ_polyEnd π hπ] at h
  have hc : (F.coeff 0 : k) ≠ 0 := fun h0 ↦ hp ((CharP.intCast_eq_zero_iff k p _).1 h0)
  exact (mul_eq_zero.1 h).resolve_left hc

end Poly

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_JacFrob_TanP =====
section

/-!
# S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)

`k` algebraically closed of characteristic `p`, `q = p^n`.
* `xMap_pow_root`: if every `f b` is a `q`-th power, so is every `xMap f x` (`k` perfect, Frobenius additive);
* `symMap_pow_root`: if moreover `X'^g` is a domain, every `symMap f x` is the `q`-th power of an invariant
  (`(σ • u)^q = u^q` forces `σ • u = u`);
* `snd_pow_char`: in `K[ε]`, `(x^q).snd = 0`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacFrob

open RamanujanPetersson.JacSym

section PowRoot

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B]
  {B' : Type*} [CommRing B'] [Algebra k B'] {g : ℕ}
variable (p n : ℕ) [Fact p.Prime] [CharP k p]

theorem symMap_pow_root [IsDomain (XPow k B' g)] (f : B →ₐ[k] B') (hf : ∀ b, ∃ c, f b = c ^ p ^ n)
    (x : SymRing k B g) : ∃ y : SymRing k B' g, symMap f x = y ^ p ^ n := by
  have : CharP (XPow k B' g) p := charP_of_injective_algebraMap (algebraMap k (XPow k B' g)).injective p
  obtain ⟨u, hu⟩ := xMap_pow_root p n f hf (x : XPow k B g)
  have hinj : ∀ v w : XPow k B' g, v ^ p ^ n = w ^ p ^ n → v = w := fun v w h => by
    have h0 : (v - w) ^ p ^ n = 0 := by rw [sub_pow_char_pow, h, sub_self]
    exact sub_eq_zero.1 (IsNilpotent.eq_zero ⟨_, h0⟩)
  refine ⟨⟨u, (mem_symRing u).2 fun σ => hinj _ _ ?_⟩, Subtype.ext ?_⟩
  · rw [perm_smul_def, ← map_pow, ← hu, ← perm_smul_def, ← xMap_smul, smul_symRing]
  · rw [symMap_coe, SubmonoidClass.coe_pow]
    exact hu

end PowRoot

end RamanujanPetersson.JacFrob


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

/-- A6 applied: if `deg(1 - π^m) = ∏_i (1 - ω_i^m)` for all `m ≥ 1`, `|ω_i| = √q` with `q > 1` (RH) and
`π` is injective, then the complex roots of `P_π` are exactly the `ω_i`. -/
theorem roots_charPoly_eq (hπ : Function.Injective π) {q : ℝ} (hq : 1 < q) (ω : Multiset ℂ)
    (hω : ∀ w ∈ ω, ‖w‖ = Real.sqrt q)
    (h : ∀ m : ℕ, 1 ≤ m → (D.deg (1 - X ^ m) : ℂ) = (ω.map fun w => 1 - w ^ m).prod) :
    (D.charPoly.map (algebraMap ℚ ℂ)).roots = ω :=
  multiset_eq_of_prod_one_sub_pow_sqrt _ ω hq (D.zero_not_mem_roots hπ) hω
    (fun m hm => by rw [← D.deg_one_sub_X_pow, h m hm])

end DegreeData

end RamanujanPetersson.JacAlg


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

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] {e : ℕ} (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
  [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [Algebra.IsAlgebraic (RatFunc Fq) K]

include he hq in
/-- **`H²(Δ, M) = 0`** for a closed subgroup `Δ ≤ π₁^geo` and a finite `lⁿ`-torsion `π₁(U)`-module `M` with open
kernel (locally constant cochains on `Δ`), given `Pic(V̄)/l = 0`. -/
theorem h2_closed_eq_zero (hperf : ∀ (P : Ideal A) [P.IsMaximal], PerfectField P.ResidueField)
    (l : ℕ) [Fact l.Prime] (hN : IsUnit (l : A)) (hPic : PicDivU A K p l)
    (Δ : Subgroup (Pi1 A K)) (hΔ : IsClosed (Δ : Set (Pi1 A K))) (hΔg : Δ ≤ pi1geo A K (p ^ e))
    {k : Type*} [CommRing k] {M : Type u} [AddCommGroup M] [Module k M] (ρ : Representation k (Pi1 A K) M)
    (n : ℕ) [Finite M] (hM : ∀ m : M, (l ^ n) • m = 0) (hρ : IsOpen (ρ.ker : Set (Pi1 A K)))
    {f : Δ × Δ → M} (hf : IsLocallyConstant f)
    (hc : ∀ g h j : Δ, f (g * h, j) + f (g, h) = ρ g (f (h, j)) + f (g, h * j)) :
    ∃ b : Δ → M, IsLocallyConstant b ∧ ∀ g h : Δ, f (g, h) = ρ g (b h) - b (g * h) + b g := by
  haveI : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔ.isCompact
  exact h2_eq_zero ρ Δ l (hypL_of_closed A Fq he hq hperf l hN hPic Δ hΔ hΔg) n hM hρ hf hc

end Closed

section Inertia

end Inertia

end RamanujanPetersson.CdOne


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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G))

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

/-- `Ψ : A_Γ → C`. -/
def Psi : AΓ (Λ := Λ) π Γ →ₗ[Λ]
    (((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) ⧸ LinearMap.range (d1I Λ π Γ I hπ).toLinearMap) :=
  Coinvariants.lift _ (H.psiL hπ) fun γ => LinearMap.ext fun w => H.psiL_regRep hπ γ w

end ResHyp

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

end Gen

section CosA

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]
  {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (Γ : Subgroup (Pi1 A K)) {S : Type} (I : S → Subgroup (Pi1 A K))
  (P : S → Ideal (proChart A K R0))

variable (τ : ∀ t : CosT π Γ I, Jt π (cosQA π Γ I P t))

theorem yconj_mem (hI : ∀ s, I s = Inert (P s)) (hIΓ : ∀ s, I s ≤ Γ) (t : CosT π Γ I) :
    cosX π Γ I t * (τ (cosB π Γ I t.1) : Pi1 A K) * (cosX π Γ I t)⁻¹ ∈ Γ ⊓ π.ker :=
  Subgroup.mem_inf.2 ⟨Γ.mul_mem (Γ.mul_mem (cosX_mem t) (hIΓ t.1 (tau_base_I π Γ I P τ hI t.1)))
    (Γ.inv_mem (cosX_mem t)), MonoidHom.mem_ker.2 (yconj_ker π Γ I P τ t)⟩

theorem yconj_memJ (hI : ∀ s, I s = Inert (P s)) (t : CosT π Γ I) :
    cosX π Γ I t * (τ (cosB π Γ I t.1) : Pi1 A K) * (cosX π Γ I t)⁻¹ ∈ Jt π (cosQA π Γ I P t) :=
  Subgroup.mem_inf.2 ⟨Residue.conj_mem_inertia_smul (cosX π Γ I t) ((hI t.1).le (tau_base_I π Γ I P τ hI t.1)),
    MonoidHom.mem_ker.2 (yconj_ker π Γ I P τ t)⟩

end CosA

section S3

end S3

end

end Residue
end RamanujanPetersson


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

end Alg

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Local twist for `N`-torsion coefficients**: every locally constant homomorphism `χ : J → M` (`N M = 0`)
satisfies `χ (φ σ φ⁻¹) = q • χ σ` when `φ` stabilises `Q` and `φ ζ = ζ ^ q`. -/
theorem twist_hom {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N d : ℕ} [NeZero N] [NeZero d]
    (hNA : IsUnit ((N * d : ℕ) : A)) (hNR : IsUnit ((N * d : ℕ) : R0)) {ζ : maxUnram A K}
    (hζ : IsPrimitiveRoot ζ (N * d)) (hζI : ∀ σ ∈ Q.inertia (Pi1 A K), σ ζ = ζ)
    (x : HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    {a : A} (ha : 1 < x.valuation K (algebraMap A K a))
    {J : Subgroup (Pi1 A K)} (hJ : J ≤ Q.inertia (Pi1 A K)) (k : ℕ)
    (hd : ∀ σ ∈ Q.inertia (Pi1 A K), σ ^ (p ^ k * d) ∈ J)
    (φ : Pi1 A K) (hφ : ∀ b : proChart A K R0, φ • b ∈ Q ↔ b ∈ Q) (q : ℕ) (hφζ : φ ζ = ζ ^ q)
    {M : Type*} [AddCommGroup M] (hM : ∀ m : M, N • m = 0) (χ : J → M) (hχc : IsLocallyConstant χ)
    (hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ) (σ : Pi1 A K) (hσ : σ ∈ J) (hσ' : φ * σ * φ⁻¹ ∈ J) :
    χ ⟨φ * σ * φ⁻¹, hσ'⟩ = q • χ ⟨σ, hσ⟩ := by
  obtain ⟨θ, τ₀, -, -, hθ1, hgen, htw⟩ :=
    exists_twist_char (p := p) hQ hNA hNR hζ hζI x hx ha hJ k hd φ hφ q hφζ
  rw [eq_val_nsmul_of_gen hM hθ1 hgen χ hχc hχ, eq_val_nsmul_of_gen hM hθ1 hgen χ hχc hχ ⟨σ, hσ⟩,
    htw σ hσ hσ', val_nsmul_nsmul hM]

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelSq3 =====
section

/-!
# S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`

For `s : Λ_{P¹} ⟶ I/X₁`: `h1cToH1 (Φ₀ s) = h1ParEquiv (cmp [pbSES s])`, where `cmp = Hmap (bdSC j G).f` is
`H¹(P¹, j_! j^* j_* G) → H¹(P¹, j_* G)`.

* `resPush_cmp_cls`: `resPush (cmp [pbSES s]) = [SU s]` (`mapExactFunctor_comp/_mk₀/_extClass`, `extClass_endMod`);
* `h1Equiv_SU`: `h1Equiv [SU s] = H¹.mk (extCocycle (lift s))` (`kappa_eq`);
* **`h1cToH1_relD`**.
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
  (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (hG : IsLisse Λ G)

/-- The `π₁`-cocycle of the lift `w = lift s`, as an element of `Z¹(π₁, G_η̄)`. -/
def zS : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤ :=
  ⟨fun g => extCocycle (hR j s K hG) (lift j s) g.1, (CurveCoh.mem_Z1 _ _ _).2
    ⟨(hcl j s K hG (lift j s)).comp_continuous continuous_subtype_val,
      fun g h => isCocycle_extCocycle (hR j s K hG) (lift j s) g.1 h.1⟩⟩

/-- **`h1Equiv [SU s] = H¹.mk z_s`.** -/
theorem h1Equiv_SU :
    h1Equiv A K hG (hSU j s).extClass = CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ (zS j s K hG) := by
  have hk : ((hSU j s).extClass : H Λ G 1) = kappa A K hG (extCocycle (hR j s K hG) (lift j s))
      (isCocycle_extCocycle (hR j s K hG) (lift j s)) (hcl j s K hG (lift j s)) :=
    kappa_eq A K hG (isCocycle_extCocycle (hR j s K hG) (lift j s)) (hcl j s K hG (lift j s)) (hSU j s)
      (w := lift j s) ⟨lift_spec j s, fun σ =>
        (congrArg (· - lift j s) (LinearMap.congr_fun (EssSurj.fibRep_genToPi1 A K _ (hP j s hG) σ)
          (lift j s))).symm.trans (i_extCocycle (hR j s K hG) (lift j s) _).symm⟩
  have h2 : (h1Equiv A K hG).symm (CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ (zS j s K hG)) =
      (hSU j s).extClass := by
    rw [h1Equiv_symm_mk, kappaZ_apply, hk]
    exact kappa_congr A K hG _ _ _ _ (funext fun _ => rfl)
  rw [← h2, AddEquiv.apply_symm_apply]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_GOS_B_FF =====
section

/-!
# S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`

For function fields `K → L` over `Fq` (both with the `Fq[X] ⊆ RatFunc Fq` package, compatible towers):
the chart instances (`Rfin`, `Rinf`), the cotrace `ffCotrace`, the different divisor `diffDiv` and
**`riemannHurwitz`**: `2 g_L - 2 ℓ_L(0) = [L:K] (2 g_K - 2 ℓ_K(0)) + deg Diff(L/K)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Rfin Rinf Oinf)
open RamanujanPetersson.RR
open RamanujanPetersson.CupDuality

section FF

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]

instance isScalarTower_poly_rfin_ff : IsScalarTower Fq[X] (Rfin Fq K) L :=
  IsScalarTower.of_algebraMap_eq fun p => IsScalarTower.algebraMap_apply Fq[X] K L p

instance isScalarTower_oinf_rinf_ff : IsScalarTower (Oinf Fq) (Rinf Fq K) L :=
  IsScalarTower.of_algebraMap_eq fun p => IsScalarTower.algebraMap_apply (Oinf Fq) K L p

instance isIntegralClosure_rfin_ff : IsIntegralClosure (Rfin Fq L) (Rfin Fq K) L :=
  IsIntegralClosure.tower_top (R := Fq[X])

instance isIntegralClosure_rinf_ff : IsIntegralClosure (Rinf Fq L) (Rinf Fq K) L :=
  IsIntegralClosure.tower_top (R := Oinf Fq)

instance isScalarTower_Fq_rfin_ff : IsScalarTower Fq (Rfin Fq K) (Rfin Fq L) :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (IsScalarTower.algebraMap_apply Fq K L c)

instance isScalarTower_Fq_rinf_ff : IsScalarTower Fq (Rinf Fq K) (Rinf Fq L) :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (IsScalarTower.algebraMap_apply Fq K L c)

end FF

end RamanujanPetersson.GOS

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

/-- L4c+d: for `E ⊆ K_U` finite over `K` and any `ι : Ē ≃ₐ[E] K̄`, `y ∈ maxUnram A E ↔ ι y ∈ maxUnram A K`. -/
theorem mem_maxUnram_iff_of_sub (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (hE : E ≤ maxUnram A K) (ι : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K) (y : AlgebraicClosure E) :
    y ∈ maxUnram A E ↔ ι y ∈ maxUnram A K := by
  rw [mem_maxUnram_iff_of_equiv A E ι y]
  constructor
  · rintro ⟨L, hL, hy⟩
    exact le_maxUnram_of_unrIn A K E hE L hL _ hy
  · intro h
    exact exists_unrIn_of_mem A K E hE _ h

end Max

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

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) (H : ResHyp Λ π Γ I)

theorem h2PB_Psi (ω : Blk (Γ.map π)) (x : AΓ (Λ := Λ) π Γ) :
    h2PB Λ π Γ I hπ ω (H.Psi hπ x) = H.Psi hπ (eBΓ Λ π Γ ω x) := by
  induction x using Coinvariants.induction_on with
  | h w =>
    apply H.resQ_injective hπ
    have e1 : H.resQ hπ (h2PB Λ π Γ I hπ ω (H.Psi hπ (Coinvariants.mk _ w))) =
        ∑ s, H.Ns s * eB (Γ.map π) ω (((Pi.single (M := fun s => Z1 (regRep Λ π) (Γ ⊓ I s)) H.s0 (H.epsL w) s :
          Z1 (regRep Λ π) (Γ ⊓ I s)) : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s)) := rfl
    have e2 : H.resQ hπ (H.Psi hπ (eBΓ Λ π Γ ω (Coinvariants.mk _ w))) =
        ∑ s, H.Ns s * (((Pi.single (M := fun s => Z1 (regRep Λ π) (Γ ⊓ I s)) H.s0
          (H.epsL (eB (Γ.map π) ω w)) s : Z1 (regRep Λ π) (Γ ⊓ I s)) : ↥(Γ ⊓ I s) → MonoidAlgebra Λ Gf) (H.sg s)) :=
      rfl
    rw [e1, e2, Finset.sum_eq_single H.s0, Finset.sum_eq_single H.s0]
    · rw [Pi.single_eq_same, Pi.single_eq_same, ResHyp.epsL_apply, ResHyp.epsL_apply, (H.Lex' H.s0).choose_spec,
        eB_nrmS _ (Subgroup.map_mono inf_le_left)]
    all_goals first
      | (intro s _ hs; rw [Pi.single_eq_of_ne hs]; simp)
      | (intro hs; exact absurd (Finset.mem_univ _) hs)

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

end Blocks

section Trace

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] [Fintype (Γ.map π)]

theorem lftΓ_one : lftΓ π Γ (1 : G) = (1 : Module.End Λ (AΓ (Λ := Λ) π Γ)) :=
  Coinvariants.hom_ext (LinearMap.ext fun F => by
    show Coinvariants.mk _ (single (π 1) (1 : Λ) * F) = Coinvariants.mk _ F
    rw [π.map_one, ← one_def, one_mul])

theorem lftΓ_mul (x y : G) :
    lftΓ π Γ (x * y) = (lftΓ π Γ x * lftΓ π Γ y : Module.End Λ (AΓ (Λ := Λ) π Γ)) :=
  Coinvariants.hom_ext (LinearMap.ext fun F => by
    show Coinvariants.mk _ (single (π (x * y)) (1 : Λ) * F) =
      Coinvariants.mk _ (single (π x) (1 : Λ) * (single (π y) 1 * F))
    rw [π.map_mul, ← mul_assoc, single_mul_single, one_mul])

/-- On a block fixed by `[x] ↦ [π(ψ) x γ]`, the block sum intertwines `rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)` with `c`. -/
theorem qΓ_op (ψ : G) (γ a : Gf) (hfix : π ψ * a * γ * a⁻¹ ∈ Γ.map π) (c : Λ) :
    qΓ Λ π Γ (blk (Γ.map π) a) ∘ₗ (rRepΓ π Γ γ⁻¹ * (c • lftΓ π Γ ψ)) =
      (c • LinearMap.id) ∘ₗ qΓ Λ π Γ (blk (Γ.map π) a) := by
  have hu : π ψ ∈ Subgroup.normalizer ((Γ.map π : Subgroup Gf) : Set Gf) := map_mem_normalizer (Γ := Γ) π ψ
  have hω : blkShift (Γ.map π) (π ψ) γ hu (blk (Γ.map π) a) = blk (Γ.map π) a :=
    (blkShift_fixed_iff _ _ _ hu a).2 hfix
  refine Coinvariants.hom_ext (LinearMap.ext fun F => ?_)
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearMap.smul_apply, lftΓ_mk, LinearMap.id_apply]
  rw [map_smul, map_smul, rRepΓ_mk, qΓ_mk, qΓ_mk, inv_inv]
  have key := eB_shift (Γ.map π) (π ψ) γ hu (blk (Γ.map π) a) F
  rw [hω] at key
  rw [key, totC_mul_single, totC_single_mul]

theorem trace_blk_op (ψ : G) (γ a : Gf) (hfix : π ψ * a * γ * a⁻¹ ∈ Γ.map π) (c : Λ) :
    LinearMap.trace Λ (AΓ (Λ := Λ) π Γ)
      (eBΓ Λ π Γ (blk (Γ.map π) a) * (rRepΓ π Γ γ⁻¹ * (c • lftΓ π Γ ψ))) = c := by
  rw [trace_block_transfer _ (qΓ Λ π Γ (blk _ a)) (jΓ Λ π Γ a) (eBΓ_eq_jΓ_qΓ π Γ rfl) (qΓ_jΓ π Γ rfl) _
    (c • LinearMap.id) (qΓ_op π Γ ψ γ a hfix c)]
  rcases subsingleton_or_nontrivial Λ with hΛ | hΛ
  · exact Subsingleton.elim _ _
  · rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

end Trace

section TotH2

end TotH2

section KN

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) {H G' : Subgroup G}
  (σH : Representation Λ (H.subgroupOf G') Λ) (hπ : IsOpen (π.ker : Set G))
  (hσB : IsOpen ((σB σH).ker : Set G'))
  (hΓ : Γ ≤ G') (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
  (hσ : ∀ h, σH h = 1) (a : Gf)

include hΓ hHΓ hcov hσ a in
theorem h2KN_projective [Module.Free Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ))] :
    Module.Projective Λ (H2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') hσB) :=
  Module.Projective.of_split (h2J π Γ I σH hπ hσB hΓ hHΓ hσ a) (h2Q π Γ I σH hπ hσB hHΓ hcov hσ a)
    (h2Q_h2J π Γ I σH hπ hσB hΓ hHΓ hcov hσ a)

include hΓ hHΓ hcov hσ a in
theorem h2KN_finite [Module.Finite Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ))] :
    Module.Finite Λ (H2K (σB σH) (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') hσB) :=
  Module.Finite.of_surjective (h2Q π Γ I σH hπ hσB hHΓ hcov hσ a) fun w =>
    ⟨h2J π Γ I σH hπ hσB hΓ hHΓ hσ a w, LinearMap.congr_fun (h2Q_h2J π Γ I σH hπ hσB hΓ hHΓ hcov hσ a) w⟩

end KN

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

variable [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ)

/-- **Euler characteristic of the cone Frobenius.** -/
theorem cone_euler [IsLocalRing k] [Nonempty S] [Module.Free k M] [Module.Finite k M]
    [Module.Free k (Z1 ρ Γ × (S → M))] [Module.Finite k (Z1 ρ Γ × (S → M))]
    [Module.Free k ((s : S) → Z1 ρ (Γ ⊓ I s))] [Module.Finite k ((s : S) → Z1 ρ (Γ ⊓ I s))]
    [Module.Free k (H1c ρ Γ I)] [Module.Finite k (H1c ρ Γ I)]
    [Module.Free k (H2K ρ Γ I hρ)] [Module.Finite k (H2K ρ Γ I hρ)] (hI : BdryCompat Γ I ψ t h) :
    LinearMap.trace k M (ρ ψ) - LinearMap.trace k _ (frob1 ρ Γ ψ t h) +
        LinearMap.trace k _ (frob2 ρ Γ I ψ t h hI) =
      LinearMap.trace k _ (frobH2K ρ Γ I ψ t h hρ hI) - LinearMap.trace k _ (frobH1c ρ Γ I ψ t h hI) := by
  have h0 : ∀ x, frob1 ρ Γ ψ t h (cx0 ρ Γ S hρ x) = cx0 ρ Γ S hρ (ρ ψ x) := fun x =>
    (LinearMap.congr_fun (cx0_frob ρ Γ ψ t h hρ) x).symm
  have h1 : ∀ x, frob2 ρ Γ I ψ t h hI (cx1 ρ Γ I hρ x) = cx1 ρ Γ I hρ (frob1 ρ Γ ψ t h x) := fun x =>
    (LinearMap.congr_fun (cx1_frob ρ Γ I ψ t h hρ hI) x).symm
  have : Module.Free k (Hc1 (cx0 ρ Γ S hρ) (cx1 ρ Γ I hρ) (cx1_cx0 ρ Γ I hρ)) :=
    Module.Free.of_equiv (hc1Equiv ρ Γ I hρ).symm
  have : Module.Finite k (Hc1 (cx0 ρ Γ S hρ) (cx1 ρ Γ I hρ) (cx1_cx0 ρ Γ I hρ)) :=
    Module.Finite.equiv (hc1Equiv ρ Γ I hρ).symm
  rw [euler3 (cx1_cx0 ρ Γ I hρ) (cx0_injective ρ Γ S hρ) h0 h1]
  exact congrArg₂ (· - ·) rfl
    (trace_intw (hc1Equiv ρ Γ I hρ) fun v => Submodule.Quotient.induction_on _ v fun _ => rfl)

/-- `cone_euler` as an alternating sum over the `Tri` family. -/
theorem cone_euler_tri [IsLocalRing k] [Nonempty S] [Module.Free k M] [Module.Finite k M]
    [Module.Free k (Z1 ρ Γ × (S → M))] [Module.Finite k (Z1 ρ Γ × (S → M))]
    [Module.Free k ((s : S) → Z1 ρ (Γ ⊓ I s))] [Module.Finite k ((s : S) → Z1 ρ (Γ ⊓ I s))]
    [Module.Free k (H1c ρ Γ I)] [Module.Finite k (H1c ρ Γ I)]
    [Module.Free k (H2K ρ Γ I hρ)] [Module.Finite k (H2K ρ Γ I hρ)] (hI : BdryCompat Γ I ψ t h) :
    ∑ i ∈ Finset.range (2 + 1), (-1 : k) ^ i *
        LinearMap.trace k _ (triMap (ρ ψ) (frob1 ρ Γ ψ t h) (frob2 ρ Γ I ψ t h hI) i) =
      LinearMap.trace k _ (frobH2K ρ Γ I ψ t h hρ hI) - LinearMap.trace k _ (frobH1c ρ Γ I ψ t h hI) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, one_mul,
    neg_one_mul, neg_one_sq, one_mul, ← sub_eq_add_neg]
  exact cone_euler ρ Γ I hρ ψ t h hI

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_SubFrob =====
section

/-!
# S4-Lefschetz, L3e2b: the block Frobenius on `H¹_c` of an open subgroup is the canonical one

On the cone of an open subgroup `G' ⊇ π₁^geo` (geometric part `geoU`, inertia `I s ∩ G'`), the Frobenius of a
Frobenius datum `(ψ', τ, h)` of `ψ' = c0 g'` (`c0` geometric) equals the Frobenius of `g'` with its canonical datum
`(trueTau g', trueH g')` (`frobH1c_sub_true`): `frobSpec_mul_geo` + `frobSpec_unique` at the level of `π₁`, then
`frobH1c_mul_geo` + `frobH1c_congr_h` on `G'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx
open scoped Pointwise

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  {q : ℕ} {S : Type} (D : BdryData A K q R0 S)
  {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] {G' : Subgroup (Pi1 A K)}
  (ρ' : Representation k G' M) (hΓ : pi1geo A K q ≤ G')

/-- **The block Frobenius on `H¹_c` of `G'` is the canonical Frobenius of `g'`.** -/
theorem frobH1c_sub_true (hstabD : ∀ s, ∀ σ ∈ pi1geo A K q, σ • D.P s = D.P s → σ ∈ D.inertia s)
    {ψ' g' : G'} (c0 : pi1geo A K q) (hψ : (ψ' : Pi1 A K) = c0 * g') {τ : S → S} {h : S → pi1geo A K q}
    (hS : FrobSpec D ψ' τ h)
    (hI1 : BdryCompat (geoU (pi1geo A K q) G') (fun s => (D.inertia s).subgroupOf G') ψ' τ
      (fun s => liftΓh hΓ (h s)))
    (hI2 : BdryCompat (geoU (pi1geo A K q) G') (fun s => (D.inertia s).subgroupOf G') g' (trueTau D g')
      (fun s => liftΓ hΓ (trueH D g' s))) :
    frobH1c ρ' (geoU (pi1geo A K q) G') (fun s => (D.inertia s).subgroupOf G') ψ' τ
        (fun s => liftΓh hΓ (h s)) hI1 =
      frobH1c ρ' (geoU (pi1geo A K q) G') (fun s => (D.inertia s).subgroupOf G') g' (trueTau D g')
        (fun s => liftΓ hΓ (trueH D g' s)) hI2 := by
  set γ0 : pi1geo A K q := ⟨(g' : Pi1 A K)⁻¹ * c0 * g', conj_mem_normal (pi1geo A K q) (g' : Pi1 A K) c0 c0.2⟩
    with hγ0
  have hg : (ψ' : Pi1 A K) * ((γ0⁻¹ : pi1geo A K q) : Pi1 A K) = g' := by
    rw [hψ, Subgroup.coe_inv, hγ0]
    group
  have hS' : FrobSpec D g' τ (fun s => γ0 * h s) := by
    have := frobSpec_mul_geo D hS γ0⁻¹
    rw [hg] at this
    simpa only [inv_inv] using this
  obtain ⟨hτ, hh⟩ := frobSpec_unique D hstabD (frobSpec_true D g') hS'
  subst hτ
  have hI3 := bdryCompat_sub hΓ g' (trueTau D g') (fun s => γ0 * h s) (frobSpec_compat D hS')
  have hI4 := bdryCompat_mul_geo (Γ := geoU (pi1geo A K q) G') (I := fun s => (D.inertia s).subgroupOf G') hI3
    (liftΓ hΓ γ0)
  have e1 : ψ' = g' * (liftΓ hΓ γ0 : G') := Subtype.ext (by
    rw [hψ]
    show (c0 : Pi1 A K) * g' = (g' : Pi1 A K) * ((g' : Pi1 A K)⁻¹ * c0 * g')
    group)
  have e2 : (fun s => liftΓh hΓ (h s)) = (fun s => (liftΓ hΓ γ0)⁻¹ * liftΓ hΓ (γ0 * h s)) :=
    funext fun s => Subtype.ext (Subtype.ext (by
      show ((h s : pi1geo A K q) : Pi1 A K) = ((γ0 : Pi1 A K))⁻¹ * ((γ0 : Pi1 A K) * h s)
      group))
  calc frobH1c ρ' (geoU (pi1geo A K q) G') (fun s => (D.inertia s).subgroupOf G') ψ' (trueTau D g')
        (fun s => liftΓh hΓ (h s)) hI1
      = frobH1c ρ' (geoU (pi1geo A K q) G') (fun s => (D.inertia s).subgroupOf G') (g' * (liftΓ hΓ γ0 : G'))
          (trueTau D g') (fun s => (liftΓ hΓ γ0)⁻¹ * liftΓ hΓ (γ0 * h s)) hI4 :=
        frobH1c_congr ρ' _ _ e1 rfl e2 hI1 hI4
    _ = frobH1c ρ' (geoU (pi1geo A K q) G') (fun s => (D.inertia s).subgroupOf G') g' (trueTau D g')
          (fun s => liftΓ hΓ (γ0 * h s)) hI3 :=
        frobH1c_mul_geo ρ' _ _ hI3 (liftΓ hΓ γ0) hI4
    _ = _ := frobH1c_congr_h ρ' _ _ (g' : G') (trueTau D g') _ _
        (fun s => Subgroup.mem_subgroupOf.2 (hh s)) hI2 hI3

end

end Lefschetz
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

section Red

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {Gf : Type} [Group Gf] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  [Finite Λ] [Fintype Gf] {ϖ : Λ} (hsurj : Function.Surjective (algebraMap Λ Λ'))
  (ht : algebraMap Λ Λ' ϖ = 0) (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = ϖ * s) {l N : ℕ}
  (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)
  (hπ : IsOpen (π.ker : Set G)) [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) (m : ℕ)

include hsurj ht hk hΛ hall hallI hπ in
/-- **Mod `ϖ` compatibility of the Lefschetz numbers of the powers of the Frobenius.** -/
theorem lefschetz_frob_pow_red [hF : ∀ i, Module.Free Λ (PC Λ π Γ I i)] [hT : ∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    [hF' : ∀ i, Module.Free Λ' (PC Λ' π Γ I i)] [hT' : ∀ i, Module.Finite Λ' (PC Λ' π Γ I i)]
    (hρ : ∀ i, IsProj (ρPC Λ π Γ I i)) (c : ConjClasses Gf) :
    lefschetz (ρPC Λ' π Γ I) 2 (fun i => frobPC Λ' π Γ I ψ t h hI i ^ m) c =
      algebraMap Λ Λ' (lefschetz (ρPC Λ π Γ I) 2 (fun i => frobPC Λ π Γ I ψ t h hI i ^ m) c) := by
  have key : ∀ i ∈ Finset.range (2 + 1), hs (ρPC Λ' π Γ I i) (frobPC Λ' π Γ I ψ t h hI i ^ m) c =
      algebraMap Λ Λ' (hs (ρPC Λ π Γ I i) (frobPC Λ π Γ I ψ t h hI i ^ m) c) := by
    intro i hi
    match i, hi with
    | 0, _ =>
      have : Module.Free Λ (MonoidAlgebra Λ Gf) := hF 0
      have : Module.Finite Λ (MonoidAlgebra Λ Gf) := hT 0
      have : Module.Free Λ' (MonoidAlgebra Λ' Gf) := hF' 0
      have : Module.Finite Λ' (MonoidAlgebra Λ' Gf) := hT' 0
      exact hs_red0p π hsurj ht hk ψ m (hρ 0) c
    | 1, _ =>
      have : Module.Free Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) := hF 1
      have : Module.Finite Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) := hT 1
      have : Module.Free Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf)) := hF' 1
      have : Module.Finite Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf)) := hT' 1
      exact hs_red1p π Γ hsurj ht hk hΛ hall hπ ψ t h m (hρ 1) c
    | 2, _ =>
      have : Module.Free Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) := hF 2
      have : Module.Finite Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) := hT 2
      have : Module.Free Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) := hF' 2
      have : Module.Finite Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) := hT' 2
      exact hs_red2p π Γ I hsurj ht hk hΛ hallI hπ ψ t h hI m (hρ 2) c
    | k + 3, hk3 => exact absurd (Finset.mem_range.1 hk3) (by omega)
  simp only [lefschetz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, map_neg,
    map_one]
  exact Finset.sum_congr rfl fun i hi => by rw [key i hi]

end Red

section Count

end Count

end

end Lefschetz
end RamanujanPetersson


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

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Sub

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

/-- **Subgroup sums of the counts**: `Σ_{h ∈ H'} ptSeq h m = Σ_u #{b | b⁻¹ π(F_u) b ∈ H'}`. -/
theorem sum_ptSeq_subgroup {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf) {m : ℕ} (hm : 0 < m)
    (H' : Subgroup Gf) [Fintype H'] :
    ∑ h : H', ptSeq Fq K hq he hφ π (h : Gf) m = ((∑ u ∈ ptSet Fq K hq he hφ Gf hm,
      Nat.card {b : Gf // b⁻¹ * π (ptFu Fq K hq he hφ Gf hm u) * b ∈ H'} : ℕ) : ℤ) := by
  simp only [ptSeq_eq_sum Fq K hq he hφ π hm]
  rw [← Nat.cast_sum, Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun u _ => card_mem_eq_sum H' _)

end Sub

end

end RamanujanPetersson.GOS


end


