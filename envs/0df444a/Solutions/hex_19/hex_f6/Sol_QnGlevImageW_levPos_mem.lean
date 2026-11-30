-- Prove2me | solution 1 for QnGlevImageW.levPos_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:49.516987+00:00
-- url     : https://prove2.me/submissions/c5bfaf58-b0d1-45ad-9e6c-edb692c953f2

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open QnGlevImageW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
namespace QnGlevImageW
theorem _root_.solution (k i r' : ℕ) (x : Fin (2 * r' + k + 1)) :
    i ≤ (levPos k i r' x).val ∧ (levPos k i r' x).val < 2 * r' + k + 1 + i := by
  have := x.isLt
  simp only [levPos]
  exact ⟨by omega, by omega⟩
end QnGlevImageW
