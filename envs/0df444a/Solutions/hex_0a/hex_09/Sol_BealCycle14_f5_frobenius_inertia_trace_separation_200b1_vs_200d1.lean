-- Prove2me | solution 1 for BealCycle14.f5_frobenius_inertia_trace_separation_200b1_vs_200d1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:47:15.136127+00:00
-- url     : https://prove2.me/submissions/e99457da-f5de-4746-b7aa-02a90df25623

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution :
    -- Certify t^4 + 4*t^2 + t + 2 is primitive over F_5 (order 624 => genuine field F_{625}!)
    f625Pow ⟨0, 1, 0, 0⟩ 624 = ⟨1, 0, 0, 0⟩ ∧
    f625Pow ⟨0, 1, 0, 0⟩ 312 ≠ ⟨1, 0, 0, 0⟩ ∧
    f625Pow ⟨0, 1, 0, 0⟩ 208 ≠ ⟨1, 0, 0, 0⟩ ∧
    f625Pow ⟨0, 1, 0, 0⟩ 48 ≠ ⟨1, 0, 0, 0⟩ ∧
    -- Exactly 5 roots of X^5 + X = 0 in F_{625};
    -- #Fix([-i]*Frob_5) = 2  => Tr([-i]*Frob_5) = 5 + 1 - 2  = +4  (W_{a,b} & 200b1)
    -- #Fix([+i]*Frob_5) = 10 => Tr([+i]*Frob_5) = 5 + 1 - 10 = -4  (200d1 = 200b1^{(+5)})
    -- Difference = 4 - (-4) = 8 = 2^3, nonzero mod EVERY odd prime p >= 3!
    countFixedF625 = (5, 2, 10) ∧
    ((5 + 1 : Int) - 2) = 4 ∧
    ((5 + 1 : Int) - 10) = -4 ∧
    ((4 : Int) - (-4)) = 8 := by
  decide
