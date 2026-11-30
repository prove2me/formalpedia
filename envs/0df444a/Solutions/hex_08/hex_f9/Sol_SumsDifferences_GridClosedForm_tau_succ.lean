-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.tau_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:35:48.307125+00:00
-- url     : https://prove2.me/submissions/9fb9b0a0-7458-4f13-8e94-e9e68b39d3da

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (f : ℕ → ℝ) (m : ℕ) :
    tau f (m + 1) = tau f m + ((f 1 - f 0) - (f (m + 1) - f m)) := by
  unfold tau; push_cast; ring
end SumsDifferences.GridClosedForm
