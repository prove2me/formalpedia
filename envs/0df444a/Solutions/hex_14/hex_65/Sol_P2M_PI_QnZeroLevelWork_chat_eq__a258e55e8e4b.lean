-- Prove2me | solution 1 for P2M_PI_QnZeroLevelWork_chat_eq__a258e55e8e4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:46.288327+00:00
-- url     : https://prove2.me/submissions/42a9223c-18e4-43f6-8f8f-cec837c4e0a9

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_c8.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroLevelIndex_SecondMinorZeroLevelFormula
import Theorems.hex_d0.hex_3e.Thm_PI_QnZeroLevelWork_qm_congr
import Theorems.hex_d9.hex_86.Thm_PI_QnZeroLevelWork_comp1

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
open PI PI.QnZeroLevelWork
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ}
namespace PI.QnZeroLevelWork
theorem _root_.solution (u : ℂ) (a β : Mx (k + 1) r → Fin (2 * r + k + 2) → ℂ) (f : Mx (k + 1) r → E) :
    chatL (EH (k + 1) r) (posL (k + 1) r 0) u a β f =
      chatOp (m := 2 * r + k + 1) (EabH (Hpk (k + 1) r)) u a β f := by
  funext g
  calc chatL (EH (k + 1) r) (posL (k + 1) r 0) u a β f g
      = ∑ i : Fin (2 * r + k + 2), ∑ j : Fin (2 * r + k + 2), T1 u a β f g i j := rfl
    _ = chatOp (m := 2 * r + k + 1) (EabH (Hpk (k + 1) r)) u a β f g := by
      unfold chatOp minorOp
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      exact congrArg (((-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) * β g i * a g j) • ·)
        (congrFun (qm_congr (EH (k + 1) r) _ _ _ _ (comp1 i) (comp1 j) u f) g)
end PI.QnZeroLevelWork
