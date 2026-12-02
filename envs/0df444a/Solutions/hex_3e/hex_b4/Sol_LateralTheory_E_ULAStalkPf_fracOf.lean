-- Prove2me | solution 1 for LateralTheory.E.ULAStalkPf.fracOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:42:43.412817+00:00
-- url     : https://prove2.me/submissions/0fa6eb06-5367-441d-bf64-c299870602e5

import Definitions.hex_b6.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks
import Definitions.hex_24.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks_FracOf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.ULAStalkPf
namespace LateralTheory.E.ULAStalkPf
theorem _root_.solution : FracOf := by
  intro B C _ _ _ j hj hfr
  let _ := ((algebraMap C (FractionRing C)).comp j).toAlgebra
  have hf : ∀ x : B, algebraMap B (FractionRing C) x = algebraMap C (FractionRing C) (j x) := fun _ => rfl
  have hne : ∀ s : B, s ≠ 0 → j s ≠ 0 := fun s hs h0 => hs (hj (by rw [h0, map_zero]))
  have hB : IsDomain B := Function.Injective.isDomain j hj
  refine ⟨fun s => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
  · rw [hf]
    refine IsUnit.mk0 _ ?_
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (hne _ (nonZeroDivisors.ne_zero s.2)))
  · obtain ⟨⟨a, t⟩, ha⟩ := IsLocalization.surj (nonZeroDivisors C) z
    obtain ⟨s1, y1, hs1, e1⟩ := hfr a
    obtain ⟨s2, y2, hs2, e2⟩ := hfr t
    have ht : (t : C) ≠ 0 := nonZeroDivisors.ne_zero t.2
    have hy2 : y2 ≠ 0 := by
      rintro rfl
      rw [map_zero] at e2
      exact mul_ne_zero (hne _ hs2) ht e2
    refine ⟨⟨y1 * s2, ⟨s1 * y2, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hs1 hy2)⟩⟩, ?_⟩
    simp only [hf, map_mul] at ha ⊢
    have e1' := congrArg (algebraMap C (FractionRing C)) e1
    have e2' := congrArg (algebraMap C (FractionRing C)) e2
    simp only [map_mul] at e1' e2'
    linear_combination (-(z * algebraMap C (FractionRing C) (j s1))) * e2' +
      (algebraMap C (FractionRing C) (j s1) * algebraMap C (FractionRing C) (j s2)) * ha +
      algebraMap C (FractionRing C) (j s2) * e1'
  · refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact hj (IsFractionRing.injective C (FractionRing C) hxy)
end LateralTheory.E.ULAStalkPf
