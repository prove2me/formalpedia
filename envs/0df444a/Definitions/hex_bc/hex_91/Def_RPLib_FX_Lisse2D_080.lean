-- Prove2me | Definitions.hex_bc.hex_91.Def_RPLib_FX_Lisse2D_080
-- name    : RPLib_FX_Lisse2D_080
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:52:18.090578+00:00
-- url     : https://prove2.me/theorems/bc919d02-0d2a-5f8a-9818-e0146869d0cc
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 080
-- statement:
--   File 080 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
--   * `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
--   * `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
--   * `S4.Def_RP_JacSymB_Exist`: S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)
--   * `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
--   * `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
--   * `S4.Def_RP_JacSymB`: S4-JacSymB umbrella: `Sym^g A^1 = A^g`, regularity of `Sym^g` of a smooth curve, `Sym^g X` glued and proper
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_RinfKc`: S4-Lefschetz L4b part 2: the rings `R_fin`, `R_∞` do not see the constant field
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Lefschetz_PDiv5`: S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels
--   * `S4.Def_RP_Lefschetz_PDiv6`: S4-Lefschetz, L6e (6): the divisibility hypothesis `PicDivX` holds
--   * `S4.Def_RP_GOS_B_Inv`: S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order
--   * `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fc.hex_9b.Def_RPLib_FX_Lisse2D_077
import Definitions.hex_9a.hex_76.Def_RPLib_FX_Lisse2D_078
import Definitions.hex_6d.hex_b4.Def_RPLib_FX_Lisse2D_079

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 080

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
* `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
* `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
* `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
* `S4.Def_RP_JacSymB_Exist`: S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)
* `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
* `S4.Def_RP_JacFrob_FF`: S4-JacFrob, part FF: `F-bar = F · k-bar` is a separable function field over `k-bar`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrR`: S4-JacFrob, part BrR (bridge 1): the rings of the levels `F_N` inside those of `F-bar`
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
* `S4.Def_RP_JacSymB`: S4-JacSymB umbrella: `Sym^g A^1 = A^g`, regularity of `Sym^g` of a smooth curve, `Sym^g X` glued and proper
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_RinfKc`: S4-Lefschetz L4b part 2: the rings `R_fin`, `R_∞` do not see the constant field
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Lefschetz_PDiv5`: S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels
* `S4.Def_RP_Lefschetz_PDiv6`: S4-Lefschetz, L6e (6): the divisibility hypothesis `PicDivX` holds
* `S4.Def_RP_GOS_B_Inv`: S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order
* `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
-/

set_option autoImplicit false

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

/-! ### Definitions -/

/-! ### Weil differentials -/

end General

/-! ### Results under the axioms -/

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] [Fintype Fq] {d : Data Fq F ι}

theorem AD_le_AD_sup_Fs (hd : d.Axioms) {D0 D D' : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (h : D0 ≤ D) (h' : D ≤ D') : d.AD D' ≤ d.AD D ⊔ d.Fs := by
  have e1 := defect_eq_gamma hd h0 h
  have e2 := defect_eq_gamma hd h0 (h.trans h')
  have hle := (ell_le_of_le hd.1 h').1
  have hr := (ell_sub_le hd.1 h').2
  have hexp : (d.degD D' - d.degD D).toNat - (d.ell D' - d.ell D) = 0 := by omega
  rw [hexp, pow_zero, rI_eq_one_iff] at hr
  exact le_sup_left.trans hr

theorem genus_eq (hd : d.Axioms) : (d.genus : ℤ) = d.ell 0 + d.gamma := by
  rw [genus, iota_eq hd, degD_zero, sub_zero]

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem finite_place_deg_dvd {m : ℕ} (hm : m ≠ 0) : {P : Place Fq F | P.deg ∣ m}.Finite :=
  (m.divisors.finite_toSet.biUnion fun d _ => finite_place_deg_eq Fq F d).subset fun P hP =>
    Set.mem_biUnion (Nat.mem_divisors.mpr ⟨hP, hm⟩) rfl

end FunctionFieldCount

end RamanujanPetersson.Places

end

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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

variable (Fq F)

variable {Fq F}

/-- The local axioms hold for function fields. -/
theorem ffData_axioms0 : (ffData Fq F).Axioms0 where
  nonempty := ⟨Sum.inr (Places.nonempty_infPlace Fq F).some⟩
  deg_pos := Places.Place.deg_pos
  localIndex := ffData_localIndex
  deg_div f hf := by rw [ffData_div, ffData_degD]; exact Places.deg_div hf
  finite_L0 := ffData_finite_L0

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem degD_poleB :
    (ffData Fq F).degD (poleB Fq F) =
      Fintype.card (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) := by
  rw [ffData_degD, poleB_eq, Places.Divisor.deg_sumElim, degS_zero', zero_add, ← zero_sub,
    Places.degS_sub, degS_zero', zero_sub]
  have hsum := Places.degS_fin_add_degS_inf Fq F (xF_ne_zero (Fq := Fq) (F := F))
  have hxR : algebraMap Fq[X] (Places.Rfin Fq F) X ≠ 0 := fun h => xF_ne_zero (Fq := Fq) (F := F) (by
    rw [xF, IsScalarTower.algebraMap_apply Fq[X] (Places.Rfin Fq F) F, h, map_zero])
  have e : xF Fq F = algebraMap (Places.Rfin Fq F) F (algebraMap Fq[X] (Places.Rfin Fq F) X) :=
    IsScalarTower.algebraMap_apply _ _ _ _
  have hfin : Places.degS Fq (Places.divS (Places.Rfin Fq F) (xF Fq F)) =
      Fintype.card (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) := by
    rw [e, Places.degS_fin Fq F hxR, ← Places.norm_bridge_fin Fq F,
      Algebra.norm_algebraMap_of_basis (bas Fq F), RatFunc.intDegree_polynomial, natDegree_X_pow]
  omega

theorem Phi_mem (m : ℕ) (p) :
    Phi Fq F m p ∈ (ffData Fq F).LD (m • poleB Fq F + poleC Fq F) := by
  rw [Data.mem_LD]
  intro P
  rw [Finsupp.add_apply, Finsupp.smul_apply, exp_add, exp_nsmul, Phi_apply]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  have hB : 0 ≤ poleB Fq F P := poleB_nonneg (Fq := Fq) (F := F) P
  have he : 1 ≤ exp (poleB Fq F P) := by
    rw [show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp]; exact hB
  have hx : (ffData Fq F).v P (xF Fq F) ≤ exp (poleB Fq F P) := by
    rw [(ffData Fq F).v_eq_exp xF_ne_zero P, exp_le_exp, poleB, Finsupp.sup_apply,
      Finsupp.neg_apply]
    exact le_sup_left
  exact mul_le_mul' ((ffData Fq F).v_aeval_le P he hx (p k).2) (ffv_bas_le k P)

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

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `L(n B) = Rfin ∩ x ^ n Rinf` for the pole divisor `B` of `x`. -/
theorem mem_LF_poleB (n : ℕ) (f : F) :
    f ∈ LF Fq F (n • poleB Fq F) ↔ f ∈ (algebraMap (Places.Rfin Fq F) F).range ∧
      f * (xF Fq F)⁻¹ ^ n ∈ (algebraMap (Places.Rinf Fq F) F).range := by
  rw [mem_range_iff_valuation_le_one, mem_range_iff_valuation_le_one, Data.mem_LD, Sum.forall]
  refine and_congr (forall_congr' fun P => ?_) (forall_congr' fun P => ?_)
  · rw [Finsupp.smul_apply, poleB_inl, smul_zero, exp_zero]; rfl
  · have hv : P.valuation F (xF Fq F) ≠ 0 := (Valuation.ne_zero_iff _).2 xF_ne_zero
    obtain ⟨k, hk⟩ : ∃ k : ℤ, P.valuation F (xF Fq F) = exp k := ⟨_, (exp_log hv).symm⟩
    show P.valuation F f ≤ _ ↔ _
    rw [Finsupp.smul_apply, poleB_inr, hk, log_exp, map_mul, map_pow, map_inv₀, hk, ← exp_neg,
      ← exp_nsmul, mul_comm, show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_mul_le_exp_iff, smul_neg,
      sub_neg_eq_add, zero_add]

end PoleFamily

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.RR


end

-- ===== S3.Zeta_A =====
section

/-!
# S3-ZetaSB, O5 part A: effective divisors and the Newton identity

`A_n` = number of effective divisors of degree `n` (finite: they are supported on the places of degree `≤ n`).
Newton identity (the coefficientwise form of `t Z'(t) = Z(t) · Σ_m N_m t^m`):
`n A_n = Σ_{m=1}^n N_m A_{n-m}`, proved by the bijection `D ↦ D - k P` (no infinite products).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.ZetaSB

open Places

section Eff

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem finite_place_deg_le (n : ℕ) : {P : Place Fq F | P.deg ≤ n}.Finite :=
  ((Finset.range (n + 1)).finite_toSet.biUnion fun d _ => finite_place_deg_eq Fq F d).subset fun _ hP =>
    Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hP))) rfl

end Eff

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Zeta_B =====
section

/-!
# S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`

* `delta Fq F`: the least positive degree of a divisor; every divisor degree is a multiple of it, so
  `A_n = 0` unless `δ ∣ n` (`numEff_eq_zero_of_not_dvd`).
* `newton_delta`: the Newton identity compressed to multiples of `δ`.
* Divisor classes `Divisor ⧸ princ`. With full constant field (`constField Fq F = ⊥`), every class of degree
  `n ≥ 2g - 1` has `(q ^ (n + 1 - g) - 1) / (q - 1)` effective members and the number of such classes does not
  depend on `n ∈ δℕ`, whence `numEff_formula` : `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)` and the linear recurrence
  `numEff_rec` : `A_{n+2δ} + q^δ A_n = (1 + q^δ) A_{n+δ}` for `δ ∣ n`, `n ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.ZetaSB

open Places RR

section Delta

end Delta

section Classes

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {F} in
theorem div_inv' {f : F} (hf : f ≠ 0) : (Places.div f⁻¹ : Divisor Fq F) = -Places.div f := by
  rw [← one_div, Places.div_div one_ne_zero hf, div_one', zero_sub]

/-- The principal divisors. -/
noncomputable def princ : AddSubgroup (Divisor Fq F) where
  carrier := {D | ∃ f : F, f ≠ 0 ∧ (Places.div f : Divisor Fq F) = D}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_ne_zero hf hg, Places.div_mul hf hg⟩
  zero_mem' := ⟨1, one_ne_zero, div_one' Fq F⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f⁻¹, inv_ne_zero hf, div_inv' Fq hf⟩

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_EtCompact_PushBC =====
section

/-!
# S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart

For an etale `c : V ⟶ X` and any `j : U ⟶ X`, put `U' = V ×_X U` with `j' = fst : U' ⟶ V`, `i = snd : U' ⟶ U`.
* `etBC`: `etComp c ⋙ etPull j ≅ etPull j' ⋙ etComp i` (`(W → V → X) ×_X U ≅ W ×_V U'` over `U`);
* **`pushResBC`**: `j_* ⋙ c^* ≅ i^* ⋙ j'_*` on etale sheaves (base change for an etale map);
* `stkBC` (`c` an open immersion): `(j_* G)_(c t) ≅ (j'_* (i^* G))_t`;
* **`stalkEquivBC`** (b2 on a chart): for `c : Spec A ⟶ X`, `j` open, `G` lisse, `t` closed,
  `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}`;
* on `P¹`: `p1Chart k s` (`chartA1` or `chartA1'`) and `p1Pt k s` with `p1Chart k s (p1Pt k s) = s` (closed if `s` is),
  `nonempty_pb` (`U ×_{P¹} A¹ ≠ ∅` for `U` nonempty), **`stalkEquivP1`**: `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PushBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Gen

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k]

variable {k} [IsAlgClosed k] {Λ : Type} [CommRing Λ] {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] [Nonempty U]

/-- **(b2') on `P¹`**: for `s` closed, `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}` on the chart `p1Chart k s`. -/
def stalkEquivP1 (G : EtSh Λ U) (hG : IsLisse Λ G) (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invII (Polynomial k) (p1Pt k s)
      ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) :=
  (eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))).symm.toLinearEquiv.trans
    (stalkEquivBC k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) (p1Chart k s) j G hG)

end P1

end RamanujanPetersson.EtCompact.PushBC

end

end

-- ===== S4.Def_RP_PicDescent_D4a =====
section

/-!
# S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic

Setting of D3 (Dedekind `A`, `A'`, finite `L`).
* `cont w = w ∩ A` (contraction); `ord_cont`: `ord_{cont w} f = ord_w f'`; fibres finite (`finite_cont`)
  and nonempty (`exists_cont_eq`); `deg_cont_mul`: `deg (cont w) · f(w) = [L : Fq] · deg_L w`;
  `sum_deg_cont`: `Σ_{cont w = v} deg_L w = deg v`.
* Galois: `cont_pullH`, `ord_pullH` (`ord_{τ⁻¹ w} f = ord_w (gal τ f)`), `pullH_pullH`, `pullH_one`,
  `plEquiv`, `exists_pullH_of_cont_eq` (transitivity on fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section PairPlaces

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
  [IsDedekindDomain A] [IsDedekindDomain A'] [Finite L]

theorem plEquiv_apply (τ : L ≃ₐ[Fq] L) (w : HeightOneSpectrum A') :
    plEquiv hli hsp hA hA' hc τ w = pullH (galA' hli hsp hA hA' hc τ) w := rfl

end PairPlaces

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

/-- **Contraction** `P' ↦ P' ∩ F`. -/
noncomputable def contract : Place L F' → Place Fq F := Sum.map (contFin h) (contInf h)

/-- The places of `F'` over `P`. -/
noncomputable def fibre : Place Fq F → Finset (Place L F') :=
  Sum.elim (fun v => (finite_contFin h v).toFinset.map Function.Embedding.inl)
    (fun v => (finite_contInf h v).toFinset.map Function.Embedding.inr)

theorem exists_contract_eq (P : Place Fq F) : ∃ P' : Place L F', contract h P' = P := by
  rcases P with v | v
  · letI := algFin h; haveI := towerFin h
    obtain ⟨w, hw⟩ := exists_cont_eq h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin v
    exact ⟨Sum.inl w, congrArg Sum.inl hw⟩
  · letI := algInf h; haveI := towerInf h
    obtain ⟨w, hw⟩ := exists_cont_eq h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf v
    exact ⟨Sum.inr w, congrArg Sum.inr hw⟩

/-- **`Σ_{P' | P} deg_L P' = deg P`**. -/
theorem sum_deg_fibre (P : Place Fq F) : ∑ P' ∈ fibre h P, P'.deg = P.deg := by
  rcases P with v | v
  · letI := algFin h; haveI := towerFin h
    simp only [fibre, Sum.elim_inl, Finset.sum_map, Function.Embedding.inl_apply, Place.deg_inl]
    exact sum_deg_cont h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin v
  · letI := algInf h; haveI := towerInf h
    simp only [fibre, Sum.elim_inr, Finset.sum_map, Function.Embedding.inr_apply, Place.deg_inr]
    exact sum_deg_cont h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf v

/-- `Gal(L/Fq)` acting on the places of `F'`: `P' ↦ τ⁻¹ P'`. -/
noncomputable def plE (τ : L ≃ₐ[Fq] L) : Place L F' ≃ Place L F' :=
  letI := algFin h; haveI := towerFin h; letI := algInf h; haveI := towerInf h
  Equiv.sumCongr (plEquiv h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin τ)
    (plEquiv h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf τ)

end ConstPlaces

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

end Toolkit

section Frob

end Frob

section Descent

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

/-! ### Places and divisors -/

theorem plE_plE (τ1 τ2 : L ≃ₐ[Fq] L) (P' : Place L F') : plE h τ1 (plE h τ2 P') = plE h (τ2 * τ1) P' := by
  rcases P' with w | w
  · letI := algFin h; haveI := towerFin h
    exact congrArg Sum.inl (pullH_pullH h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin τ1 τ2 w)
  · letI := algInf h; haveI := towerInf h
    exact congrArg Sum.inr (pullH_pullH h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf τ1 τ2 w)

theorem plE_one (P' : Place L F') : plE h 1 P' = P' := by
  rcases P' with w | w
  · letI := algFin h; haveI := towerFin h
    exact congrArg Sum.inl (pullH_one h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin w)
  · letI := algInf h; haveI := towerInf h
    exact congrArg Sum.inr (pullH_one h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf w)

/-! ### The Frobenius on `F'` -/

theorem div_algebraMap_L {l : L} (hl : l ≠ 0) : (div (algebraMap L F' l) : Divisor L F') = 0 :=
  ZetaSB.div_algebraMap L hl

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacRRFam_F =====
section

/-!
# Places over an arbitrary field, part F: divisors, the product formula, the constant field

Fintype-free copies of S3-Places for a function field `F / K(x)` over an arbitrary field `K`
(reusing the S3 definitions `Place`, `Divisor`, `Place.deg`, `Place.ord`, `Divisor.deg`, `constField`):
`div`, `deg_div` (product formula), `finrank_constField_dvd`, `finiteDimensional_constField`,
`mem_constField_of_ord_nonneg` (no poles ⇒ constant), `ord_eq_zero_of_mem_constField`, `div_eq_zero_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf Place Divisor constField valuation_le_one_of_neg_log_nonneg neg_log_nonneg_of_valuation_le_one neg_log_nonneg_algebraMap min_neg_log_le_neg_log_add)

section Divisors

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {K F}

/-- **Product formula**: a nonzero function has as many zeros as poles, counted with degrees. -/
theorem deg_div {f : F} (hf : f ≠ 0) : Places.Divisor.deg (div f : Divisor K F) = 0 := by
  rw [div, Divisor.deg_sumElim]
  exact degS_fin_add_degS_inf hf

end Divisors

section ConstantField

end ConstantField

section NoPoles

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- **A function without poles is a constant** (Riemann-Roch's `L(0) = k`). -/
theorem mem_constField_of_ord_nonneg {f : F} (h : ∀ P : Place K F, 0 ≤ P.ord f) :
    f ∈ constField K F :=
  mem_algebraicClosure_iff.mpr (isIntegral_of_isIntegral_poly_Oinf K F
    (isIntegral_poly_of_ord_nonneg K F fun P => h (Sum.inl P))
    (isIntegral_Oinf_of_ord_nonneg K F fun P => h (Sum.inr P))).isAlgebraic

/-- Multiplying by a nonzero constant does not change orders. -/
theorem ord_const_mul {c f : F} (hc : c ∈ constField K F) (hc0 : c ≠ 0) (hf : f ≠ 0) (P : Place K F) :
    P.ord (c * f) = P.ord f := by
  rw [Place.ord_mul P hc0 hf, ord_eq_zero_of_mem_constField K F hc hc0, zero_add]

/-- `div f = 0` exactly for the nonzero constants. -/
theorem div_eq_zero_iff {f : F} (hf : f ≠ 0) :
    (div f : Divisor K F) = 0 ↔ f ∈ constField K F := by
  constructor
  · intro h
    apply mem_constField_of_ord_nonneg
    intro P
    have h' := congrArg (fun D : Divisor K F => D P) h
    simp only [div_apply, Finsupp.coe_zero, Pi.zero_apply] at h'
    omega
  · intro h
    ext P
    rw [div_apply, Finsupp.coe_zero, Pi.zero_apply, ord_eq_zero_of_mem_constField K F h hf P]

end NoPoles

end RamanujanPetersson.PlacesK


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

open RamanujanPetersson.Places (Oinf piInf Rfin Rinf Place span_piInf_isMaximal mem_Oinf_iff')

section PlaceF

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

section Range

end Range

section Equiv

variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra K[X] F'] [Algebra (RatFunc K) F']
  [IsScalarTower K[X] (RatFunc K) F'] [IsScalarTower K K[X] F'] [FunctionField K F']
  [Algebra.IsSeparable (RatFunc K) F']

theorem exists_placeVal_comap (σ : F ≃ₐ[K] F') (P : Place K F) :
    ∃ P' : Place K F', placeVal P' = (placeVal P).comap (σ.symm : F' →+* F) := by
  obtain ⟨ϖ, hϖ⟩ := exists_placeVal_unif P
  refine exists_placeVal_eq _ (fun c hc => ?_) (ϖ := σ ϖ) ?_
  · rw [Valuation.comap_apply]
    have e : (σ.symm : F' →+* F) (algebraMap K F' c) = algebraMap K F c := σ.symm.commutes c
    rw [e]; exact placeVal_algebraMap P hc
  · rw [Valuation.comap_apply]
    have e : (σ.symm : F' →+* F) (σ ϖ) = ϖ := σ.symm_apply_apply ϖ
    rw [e, hϖ]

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

open RamanujanPetersson.Places (Place)

section RatHom

end RatHom

section Bridge

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- The package coordinate: `F` is finite over `K⟮x⟯`. -/
instance finiteDimensional_adjoin_xF : FiniteDimensional K⟮algebraMap K[X] F X⟯ F := by
  have h1 : (algebraMap (RatFunc K) F).Finite := RingHom.finite_algebraMap.2 inferInstance
  have h2 : ((ratEquiv K (transcendental_xF K F)).symm.toRingHom).Finite :=
    RingHom.Finite.of_surjective _ (ratEquiv K (transcendental_xF K F)).symm.surjective
  have e : algebraMap K⟮algebraMap K[X] F X⟯ F =
      (algebraMap (RatFunc K) F).comp (ratEquiv K (transcendental_xF K F)).symm.toRingHom := by
    rw [← ratHom_xF]
    exact RingHom.ext fun z => (ratHom_ratEquiv_symm K (transcendental_xF K F) z).symm
  refine RingHom.finite_algebraMap.1 ?_
  rw [e]
  exact h1.comp h2

/-- The package coordinate: `F` is separable over `K⟮x⟯`. -/
instance isSeparable_adjoin_xF : Algebra.IsSeparable K⟮algebraMap K[X] F X⟯ F :=
  Algebra.IsSeparable.of_equiv_equiv (ratEquiv K (transcendental_xF K F)) (RingEquiv.refl F)
    (RingHom.ext fun r => by
      show ratHom K (transcendental_xF K F) r = algebraMap (RatFunc K) F r
      rw [← ratHom_xF]
      rfl)

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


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

end LocalIndexK

/-! ### The data of a function field over an arbitrary field -/

section FunctionFieldK

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {K F}

variable (K F)

/-- The abstract Riemann-Roch data of a function field over an arbitrary field `K`. -/
noncomputable def ffDataK : Data K F (Places.Place K F) where
  v := ffv K F
  deg := Places.Place.deg
  v_algebraMap P c hc := by
    have h0 : algebraMap K F c ≠ 0 := (_root_.map_ne_zero _).2 hc
    exact ffv_eq_oneK h0 (PlacesK.ord_eq_zero_of_mem_constField K F
      (IntermediateField.algebraMap_mem _ c) h0 P)
  finite_ne_one f hf := by
    refine (PlacesK.div f : Places.Divisor K F).support.finite_toSet.subset fun P hP => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, PlacesK.div_apply]
    exact fun h => hP (ffv_eq_oneK hf h)

end FunctionFieldK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacChunkB_Mul =====
section

/-!
# Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`

* `G` is geometrically reduced over `k` (its charts are copies of `X`);
* `Rt τ`: a chosen right translation by `τ ∈ H`;
* `mu`: glued over the charts `G ×_k X ⟶ G ×_k G`, `(g, x) ↦ (g, ι τ x)`, from `(g, x) ↦ act (R_τ g, x)`;
  `PtT (mu t) = PtT (pr₁ t) * PtT (pr₂ t)` at closed points.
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

lemma mapR_act_over (τ : C.H) : (C.mapR τ ≫ C.act) ≫ sG C.H = C.sGX := by
  rw [Category.assoc, C.act_over', C.mapR_sGX]

/-- The chart `(g, x) ↦ (g, ι τ x)` of `G ×_k G`. -/
noncomputable def jB (τ : C.H) : pullback (sG C.H) (X ↘ Spec (.of k)) ⟶ pullback (sG C.H) (sG C.H) :=
  pullback.map _ _ _ _ (𝟙 _) (ι C.H τ) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, ι_sG])

instance (τ : C.H) : IsOpenImmersion (C.jB τ) := by unfold jB; infer_instance

@[reassoc]
lemma jB_fst (τ : C.H) : C.jB τ ≫ pullback.fst (sG C.H) (sG C.H) = pullback.fst (sG C.H) (X ↘ Spec (.of k)) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc]
lemma jB_snd (τ : C.H) : C.jB τ ≫ pullback.snd (sG C.H) (sG C.H) =
    pullback.snd (sG C.H) (X ↘ Spec (.of k)) ≫ ι C.H τ := pullback.lift_snd _ _ _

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

lemma ginv_comp (i i' : C.H × {v : X // IsClosed ({v} : Set X)}) (p : C.invP i) (p' : C.invP i')
    (hp : IsClosed {p}) (hp' : IsClosed {p'}) (e : C.invj i p = C.invj i' p') : C.invφ i p = C.invφ i' p' := by
  obtain ⟨c, v⟩ := C.ginv_val i p hp
  obtain ⟨c', v'⟩ := C.ginv_val i' p' hp'
  exact C.PtT_inj _ _ c c' (by rw [v, v', e])

/-- The inverse `G ⟶ G`. -/
noncomputable def ginv : G C.H ⟶ G C.H :=
  glueG C.H (sG C.H) C.invP C.invj C.invφ C.ginv_cov C.ginv_over C.ginv_comp

lemma ginv_over' : C.ginv ≫ sG C.H = sG C.H :=
  glueG_over C.H (sG C.H) C.invP C.invj C.invφ C.ginv_cov C.ginv_over C.ginv_comp

/-- The value of the inverse at a closed point: `PtT (ginv g) = (PtT g)⁻¹`. -/
theorem PtT_ginv (g : G C.H) (hg : IsClosed {g}) : C.PtT (C.ginv g) = (C.PtT g)⁻¹ := by
  obtain ⟨i, p, rfl⟩ := C.ginv_cov g hg
  have hp : IsClosed {p} := isClosed_of_inj _ (C.invj i).continuous (C.invj i).isOpenEmbedding.injective p hg
  have e : C.ginv (C.invj i p) = C.invφ i p :=
    glueG_apply C.H (sG C.H) C.invP C.invj C.invφ C.ginv_cov C.ginv_over C.ginv_comp i p
  rw [e]
  exact (C.ginv_val i p hp).2

end StrictChunk

end RamanujanPetersson.JacChunk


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

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section AJConv

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem algebraMap_polyX_comp :
    (algebraMap (polyX K F) F).comp (xPoly (K := K) (F := F)).toRingHom = algebraMap K[X] F :=
  RingHom.ext fun p => xPoly_coe p

theorem isIntegral_polyX_iff (y : F) : IsIntegral K[X] y ↔ IsIntegral (polyX K F) y := by
  constructor
  · intro h
    exact h.map_of_comp_eq (xPoly (K := K) (F := F)).toRingHom (RingHom.id F)
      (by rw [algebraMap_polyX_comp]; rfl)
  · rintro ⟨p, hp, hpy⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.mem_lifts_of_surjective (f := (xPoly (K := K) (F := F)).toRingHom) xPoly_surjective p) hp
    refine ⟨q, hqm, ?_⟩
    rw [← algebraMap_polyX_comp, ← eval₂_map, hq, hpy]

section ConvSym

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Cover =====
section

/-!
# S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)

`toSpecK` is induced by the `k`-algebra structures of the charts. It is locally of finite type (the chart rings are
finitely generated). `Sym^g X` is quasi-compact: for any `g + 1` distinct `c_j ∈ k` the singleton charts `{c_j}` cover
it. Algebraic core: for a prime `p` of `Sym^g B_A` some `N w_{c_j} ∉ p`, because a prime of `B_A` contains at most one of
the elements `w_c = (x - c)/(x - c0) = 1 + (c0 - c)/(x - c0)` (lying over + pigeonhole on the `g` factors).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace RamanujanPetersson.JacSym

section CoverAlg

end CoverAlg

section CoverScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

set_option backward.isDefEq.respectTransparency.types false in
instance quasiCompact_toSpecK [Infinite k] : QuasiCompact (toSpecK k x g) :=
  HasAffineProperty.iff_of_isAffine.mpr (compactSpace_symX k x g)

end CoverScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Exist =====
section

/-!
# S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)

Valuative existence: a `K`-point of `Sym^g X` lies in a singleton chart `{c}` (`exists_mem_range_ι_single`); the
ring-level lemma `exists_valuative_lift` moves it to the chart `{d}` where the `O`-point exists. With quasi-compactness
(Cover), separatedness (Sep) and local finite type (Cover) this gives `IsProper (toSpecK k x g)`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace RamanujanPetersson.JacSym

section ExistScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

include hx

set_option backward.isDefEq.respectTransparency.types false in
instance universallyClosed_toSpecK [Infinite k] : UniversallyClosed (toSpecK k x g) :=
  UniversallyClosed.of_valuativeCriterion _ (valuativeCriterion_existence_toSpecK k x g)

end ExistScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacComplete_Proper =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**

Route AJ (NOTES, session 6 decision): the Abel-Jacobi map `ajX1 P0 : X1 = Sym¹ X ⟶ J` (AJCo) gives
`Φ_n : X1^n ⟶ J`, `(Q_1, …, Q_n) ↦ Σ ([Q_i] - [P0])` (products in `Over (Spec K)`, hom-group law of `J`).
* `exists_inl`, `exists_plc`, `exists_chartPt`: every place of `F` is the center of a `K`-point of a chart of `X1`;
* `X1O`, `ιO`, `ajO P0 : X1O ⟶ J`, `exists_kX1`: every `ajK P0 Q` is the image of a `K`-point of `X1`;
* `PP n = X1^n` (`isProper_PP`), `PhiN P0 n : PP n ⟶ J`, `exists_pt`: the value `Σ ajCls P0 (t i)` is attained;
* `surjective_PhiN`: `Φ_g` is surjective (closed image, contains every closed point by `exists_eff_rep`, `J` Jacobson);
* **`isProper_Jac : IsProper (Jac K F).hom`** (`UniversallyClosed.of_comp_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Proper

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- `X1` as an object over `Spec K`. -/
noncomputable abbrev X1O : Over (Spec (.of K)) := Over.mk (toSpecK K (algebraMap K[X] F X) 1)

variable (K F) in
/-- The chart `A` of `X1` as a map over `Spec K`. -/
noncomputable def ιO (A : (ChartIdx K)ᵒᵖ) :
    specO K (SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1) ⟶ X1O K F :=
  Over.homMk (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A) (ι_toSpecK K _ 1 A)

end Proper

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

theorem compatK (g : RatFunc Fq) :
    algebraMap (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω) (ratK Fq Ω g) =
      algebraMap F (Fbar Fq F Ω) (algebraMap (RatFunc Fq) F g) :=
  RingHom.congr_fun (compatK_hom Fq F Ω) g

theorem aeval_map_ratK (p : (RatFunc Fq)[X]) (f : F) :
    aeval (algebraMap F (Fbar Fq F Ω) f) (p.map (ratK Fq Ω)) =
      algebraMap F (Fbar Fq F Ω) (aeval f p) := by
  rw [aeval_def, eval₂_map, compatK_hom, aeval_def, hom_eval₂]

theorem isIntegral_img (f : F) :
    IsIntegral (RatFunc (kbar Fq Ω)) (algebraMap F (Fbar Fq F Ω) f) := by
  have hf : IsIntegral (RatFunc Fq) f := Algebra.IsIntegral.isIntegral f
  refine ⟨(minpoly (RatFunc Fq) f).map (ratK Fq Ω), (minpoly.monic hf).map _, ?_⟩
  rw [← aeval_def, aeval_map_ratK, minpoly.aeval, map_zero]

theorem isSeparable_img (f : F) :
    IsSeparable (RatFunc (kbar Fq Ω)) (algebraMap F (Fbar Fq F Ω) f) := by
  have hs : (minpoly (RatFunc Fq) f).Separable := Algebra.IsSeparable.isSeparable (RatFunc Fq) f
  refine (hs.map (f := ratK Fq Ω)).of_dvd (minpoly.dvd _ _ ?_)
  rw [aeval_map_ratK, minpoly.aeval, map_zero]

theorem img_mem_adjoin (f : F) :
    algebraMap F (Fbar Fq F Ω) f ∈ Algebra.adjoin (RatFunc (kbar Fq Ω)) (bimg Fq F Ω) := by
  rw [← (Module.finBasis (RatFunc Fq) F).sum_repr f, map_sum]
  refine Subalgebra.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← compatK Fq F Ω]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self j))

theorem adjoin_bimg_eq_top : Algebra.adjoin (RatFunc (kbar Fq Ω)) (bimg Fq F Ω) = ⊤ := by
  have hsub : ∀ y, y ∈ Algebra.adjoin F (kbar Fq Ω : Set Ω) → y ∈ Fbar Fq F Ω :=
    fun y hy => IntermediateField.algebra_adjoin_le_adjoin (F := F) (S := (kbar Fq Ω : Set Ω)) hy
  have hall : ∀ y (hy : y ∈ Algebra.adjoin F (kbar Fq Ω : Set Ω)),
      (⟨y, hsub y hy⟩ : Fbar Fq F Ω) ∈ Algebra.adjoin (RatFunc (kbar Fq Ω)) (bimg Fq F Ω) := by
    intro y hy
    refine Algebra.adjoin_induction (p := fun y hy => (⟨y, hsub y hy⟩ : Fbar Fq F Ω) ∈
      Algebra.adjoin (RatFunc (kbar Fq Ω)) (bimg Fq F Ω)) (fun x hx => ?_) (fun f => ?_)
      (fun x y _ _ hx hy => Subalgebra.add_mem _ hx hy)
      (fun x y _ _ hx hy => Subalgebra.mul_mem _ hx hy) hy
    · have e : (⟨x, hsub x (Algebra.subset_adjoin hx)⟩ : Fbar Fq F Ω) =
          algebraMap (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω)
            (algebraMap (kbar Fq Ω)[X] (RatFunc (kbar Fq Ω)) (C ⟨x, hx⟩)) := by
        rw [← IsScalarTower.algebraMap_apply, algebraMap_polyK, aeval_C]
        rfl
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact img_mem_adjoin Fq F Ω f
  refine Algebra.eq_top_iff.2 fun z => ?_
  have hz : (z : Ω) ∈ Algebra.adjoin F (kbar Fq Ω : Set Ω) := by
    have h := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (F := F)
      (S := (kbar Fq Ω : Set Ω))
      (fun x hx => ((mem_algebraicClosure_iff'.1 hx).tower_top (A := F)).isAlgebraic)
    rw [← h]
    exact z.2
  exact hall z hz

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

end Generic

section Frob

end Frob

section Transport

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F Ω}

theorem comp_oinf_of (τ : Fbar Fq F Ω →+* Fbar Fq F Ω) (ρ : kbar Fq Ω →+* kbar Fq Ω)
    (hc : ∀ c, τ (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c) = algebraMap (kbar Fq Ω) (Fbar Fq F Ω) (ρ c))
    (hx : τ (xbar Fq F Ω) = xbar Fq F Ω) :
    (algebraMap (Oinf (kbar Fq Ω)) (Fbar Fq F Ω)).comp (oinfMap ρ) =
      τ.comp (algebraMap (Oinf (kbar Fq Ω)) (Fbar Fq F Ω)) := by
  refine RingHom.ext fun z => ?_
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply (Oinf (kbar Fq Ω)) (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω),
    IsScalarTower.algebraMap_apply (Oinf (kbar Fq Ω)) (RatFunc (kbar Fq Ω)) (Fbar Fq F Ω) z]
  exact RingHom.congr_fun (comp_rat_of τ ρ hc hx) (z : RatFunc (kbar Fq Ω))

theorem mem_Rinf_of (τ : Fbar Fq F Ω →+* Fbar Fq F Ω) (ρ : kbar Fq Ω →+* kbar Fq Ω)
    (hc : ∀ c, τ (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c) = algebraMap (kbar Fq Ω) (Fbar Fq F Ω) (ρ c))
    (hx : τ (xbar Fq F Ω) = xbar Fq F Ω) {z : Fbar Fq F Ω}
    (hz : z ∈ integralClosure (Oinf (kbar Fq Ω)) (Fbar Fq F Ω)) :
    τ z ∈ integralClosure (Oinf (kbar Fq Ω)) (Fbar Fq F Ω) :=
  IsIntegral.map_of_comp_eq (oinfMap ρ) τ (comp_oinf_of τ ρ hc hx) hz

end Transport

section SigPl

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : constField Fq F = ⊥)

/-- `σ` on the ring `Rinf` of the places over `x = ∞`. -/
noncomputable def sigRinf : Rinf (kbar Fq Ω) (Fbar Fq F Ω) ≃+* Rinf (kbar Fq Ω) (Fbar Fq F Ω) :=
  restrEquiv (integralClosure (Oinf (kbar Fq Ω)) (Fbar Fq F Ω)) (sig Fq F Ω hk).toRingEquiv
    (fun _ hz => mem_Rinf_of (sig Fq F Ω hk : Fbar Fq F Ω →+* Fbar Fq F Ω) (frK Fq Ω : kbar Fq Ω →+* kbar Fq Ω)
      (sig_kbar Fq F Ω hk) (sig_xbar Fq F Ω hk) hz)
    (fun _ hz => mem_Rinf_of ((sig Fq F Ω hk).symm : Fbar Fq F Ω →+* Fbar Fq F Ω)
      ((frK Fq Ω).symm : kbar Fq Ω →+* kbar Fq Ω) (sigsymm_kbar Fq F Ω hk) (sigsymm_xbar Fq F Ω hk) hz)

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

end Gen

section Lev

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem coe_infR (j : ℕ) (y : Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    (infR Fq F Ω j y : Fbar Fq F Ω) = incF Fq F Ω j y := RingHom.coe_restrict_apply _ _ _ _ _

theorem infR_injective (j : ℕ) : Function.Injective (infR Fq F Ω j) := fun a b h =>
  Subtype.ext ((incF Fq F Ω j).injective (by rw [← coe_infR, ← coe_infR, h]))

theorem exists_oinfHom (a : Oinf (kbar Fq Ω)) (j : ℕ) (h1 : (a : RatFunc (kbar Fq Ω)).num ∈ lifts (incL Fq Ω j))
    (h2 : (a : RatFunc (kbar Fq Ω)).denom ∈ lifts (incL Fq Ω j)) :
    a ∈ Set.range (oinfHom (incL Fq Ω j)) := by
  by_cases ha : (a : RatFunc (kbar Fq Ω)) = 0
  · exact ⟨0, Subtype.ext (by rw [map_zero, ha]; rfl)⟩
  obtain ⟨r1, hr1⟩ := (lifts_iff_set_range _).mp h1
  obtain ⟨r2, hr2⟩ := (lifts_iff_set_range _).mp h2
  have hr20 : r2 ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hr2
    exact RatFunc.denom_ne_zero _ hr2.symm
  have hdeg : (a : RatFunc (kbar Fq Ω)).intDegree ≤ 0 := (mem_Oinf_iff' _ ha).mp a.2
  have hle : r1.natDegree ≤ r2.natDegree := by
    unfold RatFunc.intDegree at hdeg
    rw [← natDegree_map (p := r1) (incL Fq Ω j), ← natDegree_map (p := r2) (incL Fq Ω j), hr1, hr2]
    omega
  refine ⟨⟨_, mem_Oinf_div hr20 hle⟩, Subtype.ext ?_⟩
  rw [coe_oinfHom]
  show ratHom (incL Fq Ω j) (algebraMap _ (RatFunc (Lc Fq Ω (lev j))) r1 /
    algebraMap _ (RatFunc (Lc Fq Ω (lev j))) r2) = (a : RatFunc (kbar Fq Ω))
  rw [ratHom_div, hr1, hr2, RatFunc.num_div_denom]

end Lev

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrC =====
section

/-!
# S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`

* generic (a constant field extension `h`): `isIntegral_algFin/Inf h` (the ring pairs are integral),
  `coe_algFin/Inf h` (the pair maps are the field inclusion);
* `coe_incF`; `finR_pair`, `infR_pair` (`finR m ∘ (pair map) = finR i` for `lev i ∣ lev m`);
* **`isIntegral_finR j`, `isIntegral_infR j`**: `Rfin(F-bar)` (`Rinf(F-bar)`) is integral over the level ring;
* generic `asIdeal_contFin/Inf h` (the level contraction is `comap` of the pair map);
* `contFinB j`, `contInfB j` (`w ↦ w ∩ Rfin_j` via `HeightOneSpectrum.under`), `asIdeal_contFinB/InfB` (`= comap (finR j)`),
  `mem_contFinB`, `mem_contInfB`; `contB_inl/inr`, `contractNN_inl/inr`;
* **`contB j : Place (F-bar) → Place (F_{lev j})`**; `isLeft_contB`; **`contractNN_contB`** (compatible with the
  contractions between levels); **`exists_contB_eq`** (lying over); **`finite_contB`** (finite fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section PairInt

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

theorem asIdeal_contFin (v : HeightOneSpectrum (Rfin L F')) :
    letI := algFin h
    (contFin h v).asIdeal = v.asIdeal.comap (algebraMap (Rfin Fq F) (Rfin L F')) := rfl

theorem asIdeal_contInf (v : HeightOneSpectrum (Rinf L F')) :
    letI := algInf h
    (contInf h v).asIdeal = v.asIdeal.comap (algebraMap (Rinf Fq F) (Rinf L F')) := rfl

end PairInt

section Cont

end Cont

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrD =====
section

/-!
# S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count

* generic: `deg_eq_one_of_const` (a place all of whose residues are constants has degree `1`),
  `exists_const_of_isAlgClosed` (over an algebraically closed field every residue is a constant);
* generic (constant field extensions): `exists_sum_fin/inf` (`A' = Σ L · A`), `const_of_base_fin/inf`;
* `degOne`: every place of `F-bar` contracts to a degree-1 place at all large levels;
* `sepB`, `contB_ne_mono`: places of `F-bar` are separated by their contractions;
* `uniqB`, `fibreB`, `exists_fibreB_singleton`: over a degree-1 level place there is exactly one place of `F-bar`;
* **`card_fibreB`**: `#{P | contB j P = Q} = deg Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenDeg

end GenDeg

section Gen

end Gen

section DegOne

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]

theorem infR_algebraMap_L (j : ℕ) (l : Lc Fq Ω (lev j)) (c : kbar Fq Ω) (hlc : (l : Ω) = (c : Ω)) :
    infR Fq F Ω j (algebraMap (Lc Fq Ω (lev j)) (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) l) =
      algebraMap (kbar Fq Ω) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) c := by
  apply Subtype.ext
  rw [coe_infR]
  apply Subtype.ext
  rw [coe_incF]
  exact hlc

end DegOne

end RamanujanPetersson.JacFrob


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

end Top

section Iform

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left] [IsLocallyNoetherian A.left]

/-- `iform` vanishes when slot `0` is a principal divisor. -/
theorem iform_cons_div (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ)) {f : A.left.functionField}
    (hf : f ≠ 0) (E : Fin n → AlgebraicCycle A.left ℤ) :
    iform A (n + 1) hdim (Fin.cons (div A.left f) E) = 0 := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have hW := div_mem_weilDivisors f
  have hfin := support_finite_of_compact (div A.left f)
  have key : ∀ E' : Fin n → A.left.IdealSheafData, ∑ᶠ a, div A.left f a *
      inumZ A (n + 1) hdim (Fin.cons (primeI a) E' : Fin (n + 1) → A.left.IdealSheafData) = 0 := by
    intro E'
    have hP := inumZ_cons_effI' A hufd n hdim _ hW E'
    have hN := inumZ_cons_effI' A hufd n hdim _ (neg_mem hW) E'
    have hsub : ∀ D : AlgebraicCycle A.left ℤ, (Function.support D).Finite →
        (Function.support fun a => ((D a).toNat : ℤ) *
          inumZ A (n + 1) hdim (Fin.cons (primeI a) E' : Fin (n + 1) → A.left.IdealSheafData)).Finite :=
      fun D hD => hD.subset fun a ha =>
        Function.mem_support.mpr fun h => left_ne_zero_of_mul ha (by simp [h])
    have e1 : ∀ a, div A.left f a *
        inumZ A (n + 1) hdim (Fin.cons (primeI a) E' : Fin (n + 1) → A.left.IdealSheafData) =
        ((div A.left f a).toNat : ℤ) *
          inumZ A (n + 1) hdim (Fin.cons (primeI a) E' : Fin (n + 1) → A.left.IdealSheafData) -
        (((-div A.left f) a).toNat : ℤ) *
          inumZ A (n + 1) hdim (Fin.cons (primeI a) E' : Fin (n + 1) → A.left.IdealSheafData) :=
      fun a => by
        rw [← sub_mul, Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply,
          Int.toNat_sub_toNat_neg]
    rw [finsum_congr e1, finsum_sub_distrib (hsub _ hfin) (hsub _ (support_finite_of_compact _)),
      ← hP, ← hN, inumZ_pencil A hufd n hdim hf E', sub_self]
  rw [iform_cons]
  exact finsum_eq_zero_of_forall_eq_zero fun z' => by rw [key, mul_zero]

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_JacSymB =====
section

/-!
# S4-JacSymB umbrella: `Sym^g A^1 = A^g`, regularity of `Sym^g` of a smooth curve, `Sym^g X` glued and proper

* **L10** `symPolyEquiv k g : SymRing k k[X] g ≃ₐ[k] MvPolynomial (Fin g) k` (`Def_RP_JacSymB_Poly`).
* **L11** `isRegularLocalRing_symRing`: for a Dedekind `k`-algebra `B` of finite type (`k` algebraically closed, `B` not a
  field) every local ring of `Sym^g B` at a maximal ideal is regular of dimension `g` (`Def_RP_JacSymB_Reg`).
* **L12** `SymX k x g := colimit (symDiagram k x g)` glued from the charts `Spec Sym^g B_A`
  (`Def_RP_JacSymB_Glue`), with `toSpecK k x g : SymX k x g ⟶ Spec k` locally of finite type and quasi-compact
  (`_Cover`), separated (`_Sep`), universally closed and proper (`_Exist`); the singleton charts cover `SymX`
  (`exists_mem_range_ι_single`) and their local rings at closed points are regular of dimension `g`
  (`isRegularLocalRing_chart` below).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Umbrella

variable {k : Type*} [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F] {x : F} {g : ℕ}
  [FiniteDimensional (IntermediateField.adjoin k {x}) F] [Algebra.IsSeparable (IntermediateField.adjoin k {x}) F]

/-- **L11 on the charts of `Sym^g X`**: the local ring of `Sym^g B_{c}` at a maximal ideal is regular of dimension `g`. -/
theorem isRegularLocalRing_chart (hx : Transcendental k x) (c : k) (M : Ideal (SymRing k (chartRing x {c}) g))
    [M.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime M) ∧ ringKrullDim (Localization.AtPrime M) = g := by
  have := isDedekindDomain_chartRing_single hx c
  have := finiteType_chartRing hx (Finset.singleton_nonempty c)
  exact isRegularLocalRing_symRing (not_isField_chartRing_single hx c) M

end Umbrella

end RamanujanPetersson.JacSym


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

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

variable (Fq : Type) [Field Fq] [Fintype Fq]

variable [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- `𝔽_q[X] → k'[X]` (coefficientwise), as an algebra (local use only). -/
abbrev algPolyPoly : Algebra Fq[X] (Kc Fq E)[X] := (mapPoly Fq E).toAlgebra

end Apps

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

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

theorem pi1CongrEquiv_continuous (h : maxUnram A K = maxUnram B K) : Continuous (pi1CongrEquiv h) :=
  autCongr_equivOfEq_continuous h

/-- `π₁(A) ≃ₜ* π₁(B)` when `K_U(A) = K_U(B)`. -/
def pi1Congr (h : maxUnram A K = maxUnram B K) : Pi1 A K ≃ₜ* Pi1 B K :=
  have hc : Continuous (pi1CongrEquiv h) := pi1CongrEquiv_continuous h
  have : T2Space (Pi1 B K) := krullTopology_t2
  { pi1CongrEquiv h with
    continuous_toFun := hc
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := (pi1CongrEquiv h).toEquiv) hc).symm.continuous }

theorem pi1Congr_apply (h : maxUnram A K = maxUnram B K) (σ : Pi1 A K) :
    pi1Congr h σ = pi1CongrEquiv h σ := rfl

theorem pi1Congr_mem_pi1geo_iff (h : maxUnram A K = maxUnram B K) (q : ℕ) (σ : Pi1 A K) :
    pi1Congr h σ ∈ pi1geo B K q ↔ σ ∈ pi1geo A K q :=
  (fixConst_iff_of_conj (IntermediateField.equivOfEq h).toRingEquiv q (fun x => σ x)
    (fun y => pi1CongrEquiv h σ y) (fun x => pi1CongrEquiv_conj h σ x)).symm

theorem pi1Congr_isFrobLift_iff (h : maxUnram A K = maxUnram B K) (q : ℕ) (σ : Pi1 A K) :
    IsFrobLift B K q (pi1Congr h σ) ↔ IsFrobLift A K q σ :=
  (frobConst_iff_of_conj (IntermediateField.equivOfEq h).toRingEquiv q (fun x => σ x)
    (fun y => pi1CongrEquiv h σ y) (fun x => pi1CongrEquiv_conj h σ x)).symm

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_RinfKc =====
section

/-!
# S4-Lefschetz L4b part 2: the rings `R_fin`, `R_∞` do not see the constant field

For a function field `E` over `𝔽_q` (S3-Places coordinates) with full constant field `k' = Kc 𝔽_q E`:
* `O_∞(𝔽_q) → O_∞(k')` is an integral ring extension (`algOinfOinf`, `isIntegral_Oinf_Oinf`), compatible with every
  `𝔽_q(X) → k'(X) → L` tower;
* hence `IsIntegral O_∞(k') x ↔ IsIntegral O_∞(𝔽_q) x` and `R_∞(k', E) = R_∞(𝔽_q, E)` as subrings of `E`
  (`rinfKcEquiv`, values `rfl`);
* likewise `IsIntegral k'[X] x ↔ IsIntegral 𝔽_q[X] x` and `R_fin(k', E) = R_fin(𝔽_q, E)` (`rfinKcEquiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped nonZeroDivisors

namespace RamanujanPetersson
namespace Lefschetz

open Places CurveCoh GalCover CP4a

noncomputable section

section RinfKc

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

theorem algebraMap_ratRat_poly' (p : Fq[X]) :
    algebraMap (RatFunc Fq) (RatFunc (Kc Fq E)) (algebraMap Fq[X] (RatFunc Fq) p) =
      algebraMap (Kc Fq E)[X] (RatFunc (Kc Fq E)) (p.map (algebraMap Fq (Kc Fq E))) := by
  rw [algebraMap_ratRat_poly, mapPoly, Polynomial.coe_mapRingHom]

theorem ratRat_num_denom (g : RatFunc Fq) :
    algebraMap (RatFunc Fq) (RatFunc (Kc Fq E)) g =
      algebraMap (Kc Fq E)[X] (RatFunc (Kc Fq E)) (g.num.map (algebraMap Fq (Kc Fq E))) /
        algebraMap (Kc Fq E)[X] (RatFunc (Kc Fq E)) (g.denom.map (algebraMap Fq (Kc Fq E))) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, algebraMap_ratRat_poly', algebraMap_ratRat_poly']

/-- `𝔽_q(X) → k'(X)` maps `O_∞(𝔽_q)` into `O_∞(k')` (degrees are preserved). -/
theorem map_mem_Oinf (g : RatFunc Fq) (hg : g ∈ Oinf Fq) :
    algebraMap (RatFunc Fq) (RatFunc (Kc Fq E)) g ∈ Oinf (Kc Fq E) := by
  by_cases h0 : g = 0
  · rw [h0, map_zero]
    exact zero_mem _
  have hn : g.num ≠ 0 := RatFunc.num_ne_zero h0
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hinj : Function.Injective (algebraMap Fq (Kc Fq E)) := (algebraMap Fq (Kc Fq E)).injective
  have hn' : g.num.map (algebraMap Fq (Kc Fq E)) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hn
  have hd' : g.denom.map (algebraMap Fq (Kc Fq E)) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hd
  have hne : algebraMap (RatFunc Fq) (RatFunc (Kc Fq E)) g ≠ 0 := (_root_.map_ne_zero _).2 h0
  rw [mem_Oinf_iff' _ hne, ratRat_num_denom, intDegree_div_polys _ hn' hd',
    Polynomial.natDegree_map, Polynomial.natDegree_map]
  have h := (mem_Oinf_iff' Fq h0).1 hg
  rw [RatFunc.intDegree] at h
  exact h

/-- `O_∞(𝔽_q) → O_∞(k')`. -/
instance algOinfOinf : Algebra (Oinf Fq) (Oinf (Kc Fq E)) :=
  RingHom.toAlgebra (((algebraMap (RatFunc Fq) (RatFunc (Kc Fq E))).comp (Oinf Fq).subtype).codRestrict
    (Oinf (Kc Fq E)) (fun g => map_mem_Oinf Fq E g g.2))

theorem coe_algebraMap_OinfOinf (g : Oinf Fq) :
    ((algebraMap (Oinf Fq) (Oinf (Kc Fq E)) g : Oinf (Kc Fq E)) : RatFunc (Kc Fq E)) =
      algebraMap (RatFunc Fq) (RatFunc (Kc Fq E)) (g : RatFunc Fq) := rfl

/-- Every `𝔽_q(X) → k'(X) → L` tower restricts to `O_∞(𝔽_q) → O_∞(k') → L`. -/
theorem isScalarTower_Oinf_of (L : Type) [CommRing L] [Algebra (RatFunc Fq) L]
    [Algebra (RatFunc (Kc Fq E)) L] [IsScalarTower (RatFunc Fq) (RatFunc (Kc Fq E)) L] :
    IsScalarTower (Oinf Fq) (Oinf (Kc Fq E)) L :=
  IsScalarTower.of_algebraMap_eq fun g => by
    show algebraMap (RatFunc Fq) L (g : RatFunc Fq) =
      algebraMap (RatFunc (Kc Fq E)) L (algebraMap (RatFunc Fq) (RatFunc (Kc Fq E)) (g : RatFunc Fq))
    exact IsScalarTower.algebraMap_apply (RatFunc Fq) (RatFunc (Kc Fq E)) L _

instance isScalarTower_OinfOinf_E : IsScalarTower (Oinf Fq) (Oinf (Kc Fq E)) E :=
  isScalarTower_Oinf_of Fq E E

/-- The inclusion `O_∞(k') → k'(X)` as an `O_∞(𝔽_q)`-algebra map (stated by hand: synthesizing
`SMul O_∞(k') k'(X)` times out). -/
def oinfVal : Oinf (Kc Fq E) →ₐ[Oinf Fq] RatFunc (Kc Fq E) :=
  { (Oinf (Kc Fq E)).subtype with commutes' := fun _ => rfl }

theorem oinfVal_apply (y : Oinf (Kc Fq E)) : oinfVal Fq E y = (y : RatFunc (Kc Fq E)) := rfl

/-- **`O_∞(k')` is integral over `O_∞(𝔽_q)`.** -/
instance isIntegral_Oinf_Oinf : Algebra.IsIntegral (Oinf Fq) (Oinf (Kc Fq E)) := by
  constructor
  intro y
  have h : IsIntegral (Oinf Fq) (oinfVal Fq E y) :=
    isIntegral_of_mem_Oinf Fq (Kc Fq E) (algebraMap_ratRat_poly' Fq E) y y.2
  have hinj : Function.Injective (oinfVal Fq E) := Subtype.val_injective
  exact (isIntegral_algHom_iff _ hinj).1 h

/-- Integrality over `O_∞` does not see the constant field (any `𝔽_q(X) → k'(X) → L` tower). -/
theorem isIntegral_Oinf_iff_of (L : Type) [CommRing L] [Algebra (RatFunc Fq) L]
    [Algebra (RatFunc (Kc Fq E)) L] [IsScalarTower (RatFunc Fq) (RatFunc (Kc Fq E)) L] (x : L) :
    IsIntegral (Oinf (Kc Fq E)) x ↔ IsIntegral (Oinf Fq) x := by
  have := isScalarTower_Oinf_of Fq E L
  exact ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩

theorem isIntegral_Oinf_iff (x : E) : IsIntegral (Oinf (Kc Fq E)) x ↔ IsIntegral (Oinf Fq) x :=
  isIntegral_Oinf_iff_of Fq E E x

/-- **`R_∞(k', E) = R_∞(𝔽_q, E)`** (same subring of `E`). -/
def rinfKcEquiv : Rinf (Kc Fq E) E ≃+* Rinf Fq E where
  toFun x := ⟨x.1, (isIntegral_Oinf_iff Fq E x.1).1 x.2⟩
  invFun x := ⟨x.1, (isIntegral_Oinf_iff Fq E x.1).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem rinfKcEquiv_val (x : Rinf (Kc Fq E) E) : ((rinfKcEquiv Fq E x : Rinf Fq E) : E) = (x : E) := rfl

theorem rinfKcEquiv_symm_val (x : Rinf Fq E) :
    (((rinfKcEquiv Fq E).symm x : Rinf (Kc Fq E) E) : E) = (x : E) := rfl

end RinfKc

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

end EqVal

section CongrVal

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

theorem pi1CongrEquiv_val (h : maxUnram A K = maxUnram B K) (τ : Pi1 A K) (x : maxUnram B K) :
    ((pi1CongrEquiv h τ x : maxUnram B K) : AlgebraicClosure K) =
      ((τ ((IntermediateField.equivOfEq h).symm x) : maxUnram A K) : AlgebraicClosure K) :=
  autCongr_equivOfEq_coe h τ x

end CongrVal

section ChartGen

end ChartGen

section ChartE2

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv5 =====
section

/-!
# S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels

The `Rinf` side of `PDiv4` (generic-instance `IC`): `eBaseInfG : IC (Rinf Fq K) M ≃+* Rinf k' M`,
`eLevInfG : Rinf (L_n) (F_n(M)) ≃+* IC (Rinf Fq K) (M ⊔ constLevel)`, `underI_eq_contInf`; and the two transport
steps of `picDivX`: `dvd_fin_of` (finite places) and `dvd_inf_of` (places over `∞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section PicX

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

/-- `x ∈ K̄`: integral over `Rinf(k', M)` iff integral over `O_∞`. -/
theorem isIntegral_rinfKc_Ω_iff (ω : AlgebraicClosure K) :
    IsIntegral (Rinf (Kc Fq M) M) ω ↔ IsIntegral (Oinf Fq) ω := by
  rw [isIntegral_iff_of_equiv (rinfKcEquiv Fq M) (fun r => rfl)]
  haveI : IsScalarTower (Oinf Fq) (Rinf Fq M) (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun r =>
    IsScalarTower.algebraMap_apply (Oinf Fq) M (AlgebraicClosure K) r
  exact ⟨fun h => isIntegral_trans _ h, fun h => h.tower_top⟩

theorem mem_baseInf_Ω (x : M) :
    x ∈ integralClosure (Oinf (Kc Fq M)) M ↔ IsIntegral (Rinf Fq K) ((RingEquiv.refl M x : M) : AlgebraicClosure K) := by
  show IsIntegral (Oinf (Kc Fq M)) x ↔ _
  refine (isIntegral_Oinf_iff Fq M x).trans (Iff.trans ?_ (isIntegral_tower_Ω (Rinf Fq K) (Oinf Fq) _).symm)
  haveI : IsScalarTower (Oinf Fq) M (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (isIntegral_algebraMap_iff (R := Oinf Fq) (B := AlgebraicClosure K) Subtype.val_injective).symm

/-- `B∞_M ≃ Rinf(k', M)` with the generic instance on `B∞_M`. -/
def eBaseInfG : IC (Rinf Fq K) M ≃+* Rinf (Kc Fq M) M :=
  (eIC (Rinf Fq K) M (integralClosure (Oinf (Kc Fq M)) M) (RingEquiv.refl M) (mem_baseInf_Ω Fq K M)).symm

theorem coe_eBaseInfG (x : IC (Rinf Fq K) M) : ((eBaseInfG Fq K M x : Rinf (Kc Fq M) M) : M) = (x : M) :=
  coe_eIC_symm (Rinf Fq K) M _ (RingEquiv.refl M) (mem_baseInf_Ω Fq K M) x

end PicX

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv6 =====
section

/-!
# S4-Lefschetz, L6e (6): the divisibility hypothesis `PicDivX` holds

`picDivX`: for `K` a function field over `𝔽_q` with full constant field and `l ∤ q`,
`Residue.PicDivX (Rfin Fq K) K (Rinf Fq K) p (l ^ m)` for every `m`: a degree-`0` divisor `D` on the places over `∞`
of a finite `M ⊆ K_U` (all of one residue size) becomes `l^m`-divisible up to `div a` at some constant level, with
`l^m ∣ v(a)` at every finite place. Proof (`exists_D0`): the places over `∞` of `M` all have the same degree `d`, so
`D` extended by `0` is a degree-`0` divisor on `M / k'`; apply `exists_base_div0` (`Pic⁰(X̄_M)` is `l^m`-divisible)
and transport with `dvd_fin_of`, `dvd_inf_of` (PDiv5).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section PicX1

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Places over `∞` of `M`** of one residue size: a degree-`0` divisor on them, pulled back along `eBaseInfG` and
extended by `0` at the finite places, is a degree-`0` divisor of `M / k'`. -/
theorem exists_D0 [IsDedekindDomain (IC (Rinf Fq K) M)] {r : ℕ}
    (hr : ∀ w : HeightOneSpectrum (IC (Rinf Fq K) M), Nat.card (IC (Rinf Fq K) M ⧸ w.asIdeal) = r)
    (D : HeightOneSpectrum (IC (Rinf Fq K) M) → ℤ) (hD : (Function.support D).Finite) (hD0 : ∑ᶠ w, D w = 0) :
    ∃ D0 : HeightOneSpectrum (Rinf (Kc Fq M) M) →₀ ℤ, (∀ u, D0 u = D (HeightOneSpectrum.comap
      (eBaseInfG Fq K M : IC (Rinf Fq K) M →+* Rinf (Kc Fq M) M) (eBaseInfG Fq K M).surjective u)) ∧
      Divisor.deg (Finsupp.sumElim 0 D0 : Divisor (Kc Fq M) M) = 0 := by
  letI iA : Algebra (Kc Fq M) (Rinf (Kc Fq M) M) := inferInstance
  have hτ : Function.Injective (fun u : HeightOneSpectrum (Rinf (Kc Fq M) M) =>
      HeightOneSpectrum.comap (eBaseInfG Fq K M : IC (Rinf Fq K) M →+* Rinf (Kc Fq M) M)
        (eBaseInfG Fq K M).surjective u) := by
    intro u1 u2 h12
    apply HeightOneSpectrum.ext
    exact Ideal.comap_injective_of_surjective _ (eBaseInfG Fq K M).surjective (congrArg HeightOneSpectrum.asIdeal h12)
  have hτs : Function.Surjective (fun u : HeightOneSpectrum (Rinf (Kc Fq M) M) =>
      HeightOneSpectrum.comap (eBaseInfG Fq K M : IC (Rinf Fq K) M →+* Rinf (Kc Fq M) M)
        (eBaseInfG Fq K M).surjective u) := by
    intro w
    refine ⟨HeightOneSpectrum.comap ((eBaseInfG Fq K M).symm : Rinf (Kc Fq M) M →+* IC (Rinf Fq K) M)
      (eBaseInfG Fq K M).symm.surjective w, ?_⟩
    apply HeightOneSpectrum.ext
    ext x
    show (eBaseInfG Fq K M).symm (eBaseInfG Fq K M x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
    rw [RingEquiv.symm_apply_apply]
  let D0 : HeightOneSpectrum (Rinf (Kc Fq M) M) →₀ ℤ := Finsupp.ofSupportFinite
    (fun u => D (HeightOneSpectrum.comap (eBaseInfG Fq K M : IC (Rinf Fq K) M →+* Rinf (Kc Fq M) M)
      (eBaseInfG Fq K M).surjective u)) (hD.preimage hτ.injOn)
  have hsum : ∑ᶠ u, D0 u = 0 := (finsum_comp_equiv (Equiv.ofBijective _ ⟨hτ, hτs⟩) (f := D)).trans hD0
  have hcard : ∀ u : HeightOneSpectrum (Rinf (Kc Fq M) M),
      Fintype.card (Kc Fq M) ^ Places.deg (Kc Fq M) u = r := by
    intro u
    rw [← Places.card_residue_eq (Kc Fq M) u, ← hr (HeightOneSpectrum.comap (eBaseInfG Fq K M :
      IC (Rinf Fq K) M →+* Rinf (Kc Fq M) M) (eBaseInfG Fq K M).surjective u)]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ (eBaseInfG Fq K M)
      (Ideal.map_comap_of_surjective _ (eBaseInfG Fq K M).surjective _).symm).toEquiv.symm
  have hq2 : 1 < Fintype.card (Kc Fq M) := Fintype.one_lt_card
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ u : HeightOneSpectrum (Rinf (Kc Fq M) M), Places.deg (Kc Fq M) u = d := by
    by_cases hne : Nonempty (HeightOneSpectrum (Rinf (Kc Fq M) M))
    · obtain ⟨u0⟩ := hne
      exact ⟨_, fun u => Nat.pow_right_injective hq2 ((hcard u).trans (hcard u0).symm)⟩
    · exact ⟨0, fun u => (hne ⟨u⟩).elim⟩
  have h1 : degS (Kc Fq M) D0 = (∑ᶠ u, D0 u) * d := by
    unfold degS Finsupp.sum
    rw [finsum_eq_sum_of_support_subset (s := D0.support) _ (by rw [Finsupp.fun_support_eq]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by simp only [hd u]
  refine ⟨D0, fun u => rfl, ?_⟩
  rw [Divisor.deg_sumElim, h1, hsum, zero_mul, add_zero]
  exact Finsupp.sum_zero_index

end PicX1

section PicX2

end PicX2

end

end Lefschetz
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

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
open RamanujanPetersson.RR

section RamPow

end RamPow

section IQ

end IQ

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

/-- **`Φ(τ ^ c) = Φ(τ)`** for `c` prime to the order of `τ`. -/
theorem Phi_pow_of_coprime (τ : G) {c : ℕ} (hc : Nat.Coprime c (orderOf τ)) :
    Phi Fq K L G (τ ^ c) = Phi Fq K L G τ := by
  letI := actRinf Fq K L G
  haveI := isGaloisGroup_rinf Fq K L G
  by_cases h1 : τ = 1
  · rw [h1, one_pow]
  have h2 : τ ^ c ≠ 1 := fun h => h1 ((pow_eq_one_iff_of_coprime τ hc).1 h)
  rw [Phi_of_ne_one Fq K L G h1, Phi_of_ne_one Fq K L G h2]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hQ : τ ∈ Q.asIdeal.inertia G
  · rw [if_pos ((pow_mem_iff_of_coprime _ τ hc).2 hQ), if_pos hQ,
      iQ_pow_of_coprime L (S := Rinf Fq L) (R := Rinf Fq K) (fun _ _ => rfl) Q hQ hc]
  · rw [if_neg (fun h => hQ ((pow_mem_iff_of_coprime _ τ hc).1 h)), if_neg hQ]

end Tow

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

variable (n : ℕ) (hdeg : ∀ i, d1.deg (e i) = n * d2.deg i)

include hv hdeg in
/-- **Genus over a larger constant field**: `g₁ = [k : Fq] g₂`. -/
theorem genus_scl (hd1 : d1.Axioms) (hd2 : d2.Axioms) (hn : Module.finrank Fq k = n) :
    d1.genus = n * d2.genus := by
  have h1 := Data.genus_eq hd1
  have h2 := Data.genus_eq hd2
  have h0 := ell_scl d1 d2 e hv 0
  rw [Finsupp.equivMapDomain_zero, hn] at h0
  have hg := gamma_scl d1 d2 e hv n hdeg hd1 hd2 hn
  have : (d1.genus : ℤ) = n * d2.genus := by
    rw [h1, h2, h0, hg]
    push_cast
    ring
  exact_mod_cast this

end Scl

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_C_RAT =====
section

/-!
# S4-GOS-C, part RAT: the projective line `𝔽_q(x)`

For `F = 𝔽_q(x)`: `Σ_{P | ∞} ord_P(1/x) deg P = 1` (`degS_rat`), so there is exactly one place over `∞`
(`Subsingleton`), of degree one (`deg_PinfR`); `ℓ(0) = 1` (`ellF_zero_rat`); polynomials of degree `≤ k` lie in
`L(k P_∞)` (`le_ellF_DkR`), so Riemann-Roch gives **`genus_rat : g = 0`** and **`chiC_rat : χ_c(𝔸¹) = 1`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places ZetaSB RR CP4a.Hyp2

section RAT

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

theorem ellF_zero_rat : ellF Fq (RatFunc Fq) 0 = 1 :=
  ellF_zero_of_deg_one (Fq := Fq) (F := RatFunc Fq) (P := Sum.inr (PinfR Fq))
    (by rw [Place.deg_inr]; exact deg_PinfR Fq)

theorem poly_mem_LF (k : ℕ) {a : Fq[X]} (hk : a.natDegree ≤ k) :
    algebraMap Fq[X] (RatFunc Fq) a ∈ LF Fq (RatFunc Fq) (DkR Fq k) := by
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_mem _
  have hinj := IsFractionRing.injective Fq[X] (RatFunc Fq)
  rw [mem_LF ((map_ne_zero_iff _ hinj).mpr ha), Finsupp.le_def]
  rintro (Q | Q)
  · simpa [DkR] using ord_fin_poly_nonneg Fq Q a
  · rw [Subsingleton.elim Q (PinfR Fq)]
    have := ord_inf_poly_ge Fq (PinfR Fq) k ha hk
    simp [DkR]
    omega

end RAT

end

end RamanujanPetersson.GOS


end


