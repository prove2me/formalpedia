-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_hess.J.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:18:29.055775+00:00
-- url     : https://prove2.me/submissions/bcadb726-31a6-4fa1-8dd0-726b0c908dcf

import Mathlib
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
import Theorems.hex_ed.hex_54.Thm_PositivityTheory_Xgp_fib_hess_J_congr
import Theorems.hex_b7.hex_35.Thm_PositivityTheory_Xgp_fib_hess_J_mul
import Theorems.hex_2a.hex_09.Thm_PositivityTheory_Xgp_fib_hess_J_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace PositivityTheory.Xgp.fib_hess
namespace J
theorem _root_.solution {f : E → ℝ} {z : E} {v : ℝ} {L : E → ℝ} {B : E → E → ℝ}
    (hf : J f z v L B) : J (fun y => -f y) z (-v) (fun u => -L u) (fun u w => -B u w) := by
  have := (J.const (-1 : ℝ) z).mul hf
  simp only [neg_mul, one_mul] at this
  exact this.congr rfl (fun u => by ring) (fun u w => by ring)
end J
end PositivityTheory.Xgp.fib_hess
