-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.eq_zero_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:59.720177+00:00
-- url     : https://prove2.me/submissions/27270849-7801-48fb-8508-bb93bcd90994

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Theorems.hex_28.hex_85.Thm_PI_IwaMeasEx_AfT_norm_le_one_of_mem_int
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (F : Type) [Field F] [NumberField F]
namespace PI.IwaMeasEx.AfT
theorem _root_.solution (x : Af F)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ z ∈ Formalism.UG.intAd F, x = (N : Af F) * z) : x = 0 := by
  ext v
  suffices key : x v = 0 by rw [key]; rfl
  set p : ℕ := Ideal.absNorm v.asIdeal
  have hp1 : 1 ≤ p := (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have hp : ‖(p : v.adicCompletion F)‖ < 1 := norm_natCast_lt_one F v p dvd_rfl
  have hle : ∀ k : ℕ, ‖x v‖ ≤ ‖(p : v.adicCompletion F)‖ ^ k := by
    intro k
    obtain ⟨z, hz, hxz⟩ := h (p ^ k) (Nat.one_le_pow _ _ hp1)
    have e : x v = ((p ^ k : ℕ) : v.adicCompletion F) * z v := by
      rw [hxz, natCast_mul_apply]
    rw [e, norm_mul, Nat.cast_pow, norm_pow]
    calc ‖(p : v.adicCompletion F)‖ ^ k * ‖z v‖ ≤ ‖(p : v.adicCompletion F)‖ ^ k * 1 :=
          mul_le_mul_of_nonneg_left (norm_le_one_of_mem_int F v _ (hz v)) (pow_nonneg (norm_nonneg _) _)
      _ = _ := mul_one _
  have h0 : ‖x v‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp) hle
  exact norm_le_zero_iff.1 h0
end PI.IwaMeasEx.AfT
