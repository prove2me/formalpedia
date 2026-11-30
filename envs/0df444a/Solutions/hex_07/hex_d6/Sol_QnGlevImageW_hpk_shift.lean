-- Prove2me | solution 1 for QnGlevImageW.hpk_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:59.727834+00:00
-- url     : https://prove2.me/submissions/f79d5446-0c5a-41be-a9f0-b6d94e9d300a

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
theorem _root_.solution (k i r' : ℕ) (s t : Fin (2 * r' + k + 1)) :
    Hpk k (i + r') (levPos k i r' s) (levPos k i r' t) = Hpk k r' s t := by
  have := s.isLt
  have := t.isLt
  show Hpk k (i + r') ⟨s.val + i, by omega⟩ ⟨t.val + i, by omega⟩ = _
  simp only [Hpk, Fin.ext_iff]
  ((split_ifs <;> first | rfl | (exfalso; omega)))
end QnGlevImageW
