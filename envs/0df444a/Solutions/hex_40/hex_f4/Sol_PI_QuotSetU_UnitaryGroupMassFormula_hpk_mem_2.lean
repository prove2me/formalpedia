-- Prove2me | solution 2 for PI.QuotSetU.UnitaryGroupMassFormula.hpk_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:37:27.903532+00:00
-- url     : https://prove2.me/submissions/2bedeeb1-4c60-4ddb-b127-8725a84d30e6

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Theorems.hex_77.hex_41.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_mul_self
import Theorems.hex_67.hex_e7.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_conjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU
namespace PI.QuotSetU.UnitaryGroupMassFormula
theorem _root_.solution (k r : ℕ) : Hpk k r ∈ UH (Hpk k r) := by
  show (Hpk k r)ᴴ * Hpk k r * Hpk k r = Hpk k r
  rw [hpk_conjTranspose, hpk_mul_self, Matrix.one_mul]
end PI.QuotSetU.UnitaryGroupMassFormula
