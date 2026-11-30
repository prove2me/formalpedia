-- Prove2me | solution 1 for Formalism.REAL.casKHW_two_rhoC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T11:34:07.573428+00:00
-- url     : https://prove2.me/submissions/5169644a-7bd6-442a-9c3a-95f1f56275f7

import Definitions.hex_ab.hex_6e.Def_Formalism_RealPlaceAnalysis_StatementA
import Definitions.hex_91.hex_e7.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CasKHW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.REAL
namespace Formalism.REAL
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (a : Fin n) :
    2 * rhoC ε a = ∑ b, ((if a < b ∧ ε b = ε a then (1:ℝ) else 0) -
      (if b < a ∧ ε b = ε a then (1:ℝ) else 0)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  unfold rhoC; ring
end Formalism.REAL
