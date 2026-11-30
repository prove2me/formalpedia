-- Prove2me | solution 1 for CompanionTheory.D.Upq.QuotSetU.stabilizer_closed_matrix_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:49:38.88631+00:00
-- url     : https://prove2.me/submissions/0fc4dad3-c8f6-41ad-b622-0158828337e1

import Mathlib
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_76.hex_29.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_SGroup
import Theorems.hex_52.hex_59.Thm_CompanionTheory_D_Upq_QuotSetU_isClosed_Sset
import Theorems.hex_4d.hex_bb.Thm_CompanionTheory_D_Upq_QuotSetU_one_mem_Sset
import Theorems.hex_c2.hex_b8.Thm_CompanionTheory_D_Upq_QuotSetU_mul_mem_Sset
import Theorems.hex_95.hex_8c.Thm_CompanionTheory_D_Upq_QuotSetU_inv_mem_Sset
import Theorems.hex_64.hex_70.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_mul_inv_UH
import Theorems.hex_a3.hex_79.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_mul_mem_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.QuotSetU
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ}
local notation "𝕄" => Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
variable {z : Fin (2 * r + k + 1) → ℂ}
namespace CompanionTheory.D.Upq.QuotSetU
theorem _root_.solution : SsetGroup := by
  intro k r z hz hT
  refine ⟨isClosed_Sset hz hT, one_mem_Sset, fun a ha b hb => mul_mem_Sset ha hb,
    fun a ha => ⟨inv_mem_Sset ha, ?_⟩⟩
  obtain ⟨h, hh, m, hm, rfl⟩ := ha
  exact mul_inv_UH (mul_mem_UH hh.1 hm.1)
end CompanionTheory.D.Upq.QuotSetU
