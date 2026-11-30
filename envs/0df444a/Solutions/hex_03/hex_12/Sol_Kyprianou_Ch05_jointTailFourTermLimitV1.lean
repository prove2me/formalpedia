-- Prove2me | solution 1 for Kyprianou.Ch05.jointTailFourTermLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:44:29.933793+00:00
-- url     : https://prove2.me/submissions/9bb8b9e1-f546-4b90-9164-a115d270821c

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
/-- Joint tail inclusion-exclusion convergence. -/
theorem solution
    {I : Type} (l : Filter I) (p q r s : I → Real) (P Q R S : Real)
    (hp : Tendsto p l (nhds P)) (hq : Tendsto q l (nhds Q))
    (hr : Tendsto r l (nhds R)) (hs : Tendsto s l (nhds S)) :
    Tendsto (fun i => p i-q i-r i+s i) l (nhds (P-Q-R+S)) := by
  exact ((hp.sub hq).sub hr).add hs
