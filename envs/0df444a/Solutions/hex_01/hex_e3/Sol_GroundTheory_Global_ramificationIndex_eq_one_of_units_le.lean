-- Prove2me | solution 1 for GroundTheory.Global.ramificationIndex_eq_one_of_units_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:30.90428+00:00
-- url     : https://prove2.me/submissions/3e842dbd-f0d3-4634-a6de-76c46db86fdc

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Theorems.hex_bd.hex_46.Thm_GroundTheory_Global_exists_ord_eq_one_units
import Theorems.hex_ca.hex_c1.Thm_GroundTheory_Global_ord_zpow_units
import Theorems.hex_9a.hex_69.Thm_GroundTheory_Global_natCard_quotient_range_normUnits
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_e8.hex_b4.Thm_GroundTheory_LocalField_ord_eq_zero_iff_mem
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul
import Theorems.hex_d5.hex_b2.Thm_GroundTheory_LocalField_ord_norm
import Theorems.hex_d1.hex_a9.Thm_GroundTheory_LocalField_ramificationIndex_mul_residueDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra k M] [ValuativeExtension k M] [FiniteDimensional k M]
  [IsGalois k M] [IsMulCommutative (M ≃ₐ[k] M)]
namespace GroundTheory.Global
theorem _root_.solution
    (h : unitFiltrationUnits k 0 ≤ (normUnits k M).range) : ramificationIndex k M = 1 := by
  set N := (normUnits k M).range
  set f := residueDegree k M
  obtain ⟨π, hπ⟩ := exists_ord_eq_one_units k
  obtain ⟨ϖ, hϖ⟩ := exists_ord_eq_one_units M

  have hπf : π ^ (f : ℤ) ∈ N := by
    have hu : (π ^ (f : ℤ))⁻¹ * normUnits k M ϖ ∈ unitFiltrationUnits k 0 := by
      rw [← ord_eq_zero_iff_mem, Units.val_mul, ord_mul (Units.ne_zero _) (Units.ne_zero _),
        coe_normUnits, ord_norm, hϖ, ← zpow_neg, ord_zpow_units hπ]
      ring
    have h2 := N.mul_mem (h hu) (N.inv_mem (⟨ϖ, rfl⟩ : normUnits k M ϖ ∈ N))
    rwa [mul_inv_cancel_right, inv_mem_iff] at h2

  have htop : Subgroup.zpowers (π : kˣ ⧸ N) = ⊤ := by
    refine eq_top_iff.2 fun c _ ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨ord (x : k), ?_⟩
    change ((π : kˣ ⧸ N)) ^ ord (x : k) = (x : kˣ ⧸ N)
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq]
    apply h
    rw [← ord_eq_zero_iff_mem, Units.val_mul, ord_mul (Units.ne_zero _) (Units.ne_zero _),
      ← zpow_neg, ord_zpow_units hπ]
    ring
  have hf0 : 0 < f := by
    have h1 := ramificationIndex_mul_residueDegree k M
    have h2 : 0 < Module.finrank k M := Module.finrank_pos
    rw [← h1] at h2
    exact Nat.pos_of_mul_pos_left h2
  have hle : Module.finrank k M ≤ f := by
    rw [← natCard_quotient_range_normUnits, ← Subgroup.card_top (G := kˣ ⧸ N), ← htop,
      Nat.card_zpowers]
    refine orderOf_le_of_pow_eq_one hf0 ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact_mod_cast hπf
  have h1 : ramificationIndex k M * f = Module.finrank k M := ramificationIndex_mul_residueDegree k M
  have he : ramificationIndex k M ≤ 1 := by
    by_contra hc
    push Not at hc
    have : 2 * f ≤ ramificationIndex k M * f := Nat.mul_le_mul_right f hc
    omega
  have he0 : ramificationIndex k M ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact (Module.finrank_pos (R := k) (M := M)).ne' h1.symm
  omega
end GroundTheory.Global
