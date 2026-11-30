-- Prove2me | solution 1 for PI.LocHerm.OProj.isField_of_nonsq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:03.598131+00:00
-- url     : https://prove2.me/submissions/3d852099-2022-470a-8afd-8b7dc5cbd032

import Mathlib
import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_44.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_IsFieldOfNonsq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fd.hex_7c.Thm_PI_LocHerm_SlopeTestRemainingChoices_decomp
import Theorems.hex_68.hex_1b.Thm_PI_LocHerm_SlopeTestRemainingChoices_nm_ex
import Theorems.hex_d0.hex_fb.Thm_PI_LocHerm_SlopeTestRemainingChoices_nontrivial_E
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.LocHerm.OProj
theorem _root_.solution [CharZero F] (L : LocE F E) (θ : E) (hc : L.cj θ = -θ) (D : F)
    (hD0 : D ≠ 0) (hD : θ * θ = algebraMap F E D) (hns : ¬ ∃ s : F, s * s = D) : IsField E := by
  have := SlopeTestRemainingChoices.nontrivial_E L
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have h2D : (2 * D : F) ≠ 0 := mul_ne_zero two_ne_zero hD0
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
  obtain ⟨n, hn⟩ := SlopeTestRemainingChoices.nm_ex L x
  by_cases hn0 : n = 0
  · exfalso
    obtain ⟨t, c, -, -, hdec⟩ := SlopeTestRemainingChoices.decomp L θ hc D hD x
    have hcjx : algebraMap F E (2 * D) * L.cj x = algebraMap F E (D * t) - algebraMap F E c * θ := by
      have h := congrArg L.cj hdec
      simp only [map_add, map_mul, AlgEquiv.commutes, hc] at h
      simp only [map_mul]
      linear_combination h
    have hprod : (algebraMap F E (D * t)) ^ 2 - (algebraMap F E c) ^ 2 * algebraMap F E D = 0 := by
      have h0 : (algebraMap F E (2 * D) * x) * (algebraMap F E (2 * D) * L.cj x) = 0 := by
        rw [mul_mul_mul_comm, ← hn, hn0, map_zero, mul_zero]
      rw [hdec, hcjx] at h0
      linear_combination h0 + (algebraMap F E c) ^ 2 * hD
    have hF : (D * t) ^ 2 - c ^ 2 * D = 0 := by
      apply hinj
      rw [map_zero, ← hprod]
      simp only [map_sub, map_pow, map_mul]
    by_cases hc0 : c = 0
    · rw [hc0] at hF hdec
      have hsq : (D * t) ^ 2 = 0 := by linear_combination hF
      have hDt : D * t = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
      rw [hDt, map_zero, zero_mul, add_zero] at hdec
      have hu : IsUnit (algebraMap F E (2 * D)) := (IsUnit.mk0 _ h2D).map _
      exact hx (hu.mul_right_eq_zero.mp hdec)
    · apply hns
      refine ⟨D * t / c, ?_⟩
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hc0 hc0)]
      linear_combination hF
  · refine ⟨L.cj x * algebraMap F E n⁻¹, ?_⟩
    rw [← mul_assoc, ← hn, ← map_mul, mul_inv_cancel₀ hn0, map_one]
end PI.LocHerm.OProj
