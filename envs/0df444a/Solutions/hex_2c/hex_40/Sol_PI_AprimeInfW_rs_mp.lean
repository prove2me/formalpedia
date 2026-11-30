-- Prove2me | solution 1 for PI.AprimeInfW.rs_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:02.26872+00:00
-- url     : https://prove2.me/submissions/cc6dd13d-3e9d-4ce2-a897-c7eb0d4fef4d

import Mathlib
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq
import Definitions.hex_7f.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjRows
import Theorems.hex_c7.hex_ff.Thm_PI_AprimeInfW_rowsM_S
import Theorems.hex_f2.hex_2d.Thm_PI_AprimeInfW_rowsM_U
import Theorems.hex_ea.hex_a4.Thm_PI_AprimeInfW_rows_ext
import Theorems.hex_06.hex_4d.Thm_PI_AprimeInfW_of_cpx_reim
import Theorems.hex_fc.hex_c3.Thm_PI_AprimeInfW_rsL_apply
import Theorems.hex_20.hex_01.Thm_PI_AprimeInfW_mp_of_isom_prod
import Theorems.hex_07.hex_7f.Thm_PI_AprimeInfW_norm_cpx_sq
import Theorems.hex_05.hex_d4.Thm_PI_AprimeInfW_norm_reim_sq
import Theorems.hex_f5.hex_d0.Thm_PI_AprimeInfW_reim_surj
import Theorems.hex_d5.hex_93.Thm_PI_AprimeInfW_sum_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
variable {n k m : ℕ} (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S}) (eU : Fin m ≃ {i // i ∉ S})
namespace PI.AprimeInfW
theorem _root_.solution : MeasurePreserving (rsL S eS eU) volume volume := by
  apply mp_of_isom_prod
  · intro a b
    rw [rsL_apply, norm_reim_sq, sum_split S eS eU, norm_cpx_sq a, norm_cpx_sq b]
    simp [rowsM_S, rowsM_U]
  · intro y
    obtain ⟨Y, rfl⟩ := reim_surj y
    refine ⟨(reim (Matrix.of fun a j => Y (eS a) j), reim (Matrix.of fun a j => Y (eU a) j)), ?_⟩
    rw [rsL_apply, of_cpx_reim, of_cpx_reim]
    congr 1
    apply rows_ext S eS eU
    · intro a j
      rw [rowsM_S]
      rfl
    · intro a j
      rw [rowsM_U]
      rfl
end PI.AprimeInfW
