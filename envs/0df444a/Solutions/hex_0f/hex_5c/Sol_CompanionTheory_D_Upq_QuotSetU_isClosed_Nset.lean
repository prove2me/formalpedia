-- Prove2me | solution 1 for CompanionTheory.D.Upq.QuotSetU.isClosed_Nset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:31:15.280346+00:00
-- url     : https://prove2.me/submissions/67b6486c-78e1-435d-8082-71b329829010

import Mathlib
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_76.hex_29.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_SGroup
import Theorems.hex_63.hex_46.Thm_CompanionTheory_D_Upq_QuotSetU_isClosed_NC
import Theorems.hex_4d.hex_09.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_mem_Nset_iff
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group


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
namespace CompanionTheory.D.Upq.QuotSetU
theorem _root_.solution : IsClosed (Nset k r) := by
  have e : Nset k r = UH (Hpk k r) ∩ {g : 𝕄 | NC k r g} := by
    ext g; rw [mem_Nset_iff]; rfl
  rw [e]
  exact (unitary_hermitian_group k r).1.inter isClosed_NC
end CompanionTheory.D.Upq.QuotSetU
