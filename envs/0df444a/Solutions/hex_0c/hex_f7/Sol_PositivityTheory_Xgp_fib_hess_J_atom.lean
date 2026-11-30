-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_hess.J.atom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:00:38.362006+00:00
-- url     : https://prove2.me/submissions/0c1b9c0b-4de6-4063-bc02-5da884504c73

import Mathlib
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
import Theorems.hex_b1.hex_5c.Thm_PositivityTheory_Xgp_fib_hess_J_comp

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
theorem _root_.solution {g : E → ℂ} {z : E} (hg : ContDiffAt ℝ 2 g z) (h0 : fderiv ℝ g z = 0)
    (l : ℂ →L[ℝ] ℝ) :
    J (fun y => l (g y)) z (l (g z)) (fun _ => 0)
      (fun u w => fderiv ℝ (fderiv ℝ (fun y => l (g y))) z u w) := by
  refine ⟨l.contDiff.contDiffAt.comp z hg, rfl, fun u => ?_, fun u w => rfl⟩
  have : HasFDerivAt (fun y => l (g y)) _ z :=
    l.hasFDerivAt.comp z (hg.differentiableAt (by norm_num)).hasFDerivAt
  rw [this.fderiv, h0]; simp
end J
end PositivityTheory.Xgp.fib_hess
