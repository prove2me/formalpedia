-- Prove2me | solution 1 for PI.QuotSetU.UnitaryGroupMassFormula.uh_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:43:50.61835+00:00
-- url     : https://prove2.me/submissions/ce1ed25c-46d6-46bc-a031-9df9ffe8864f

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Theorems.hex_77.hex_41.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_mul_self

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
theorem _root_.solution {k r : ℕ} {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ UH (Hpk k r)) : IsUnit a.det := by
  have ha' : aᴴ * Hpk k r * a = Hpk k r := ha
  refine Matrix.isUnit_det_of_left_inverse (B := Hpk k r * aᴴ * Hpk k r) ?_
  calc Hpk k r * aᴴ * Hpk k r * a = Hpk k r * (aᴴ * Hpk k r * a) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [ha', hpk_mul_self]
end PI.QuotSetU.UnitaryGroupMassFormula
