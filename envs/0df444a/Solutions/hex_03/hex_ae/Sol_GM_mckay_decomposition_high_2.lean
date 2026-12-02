-- Prove2me | solution 2 for GM.mckay_decomposition_high
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:29:45.218447+00:00
-- url     : https://prove2.me/submissions/cc642c43-0e75-44f1-b6df-212224380235

import Definitions.hex_ec.hex_a5.Def_GM
import Mathlib
import Mathlib.Tactic

/-!
The higher McKay decompositions, including both alternative decompositions of the q⁴
and q⁵ coefficients — "the representation may be in more than one way":
"864299970=2r1+2r2+r3+r4", "20245856256=3r1+3r2+r3+2r4+r5=2r1+3r2+2r3+r4+r6",
"333202640600=5r1+5r2+2r3+3r4+2r5+r7=4r1+5r2+3r3+2r4+r5+r6+r7".
-/

namespace GM

theorem _root_.solution :
    GM.jCoeff 3 = 2 * 1 + 2 * 196883 + 21296876 + 842609326
    ∧ GM.jCoeff 4 = 3 * 1 + 3 * 196883 + 21296876 + 2 * 842609326 + 18538750076
    ∧ GM.jCoeff 4 = 2 * 1 + 3 * 196883 + 2 * 21296876 + 842609326 + 19360062527
    ∧ GM.jCoeff 5 = 5 * 1 + 5 * 196883 + 2 * 21296876 + 3 * 842609326
        + 2 * 18538750076 + 293553734298
    ∧ GM.jCoeff 5 = 4 * 1 + 5 * 196883 + 3 * 21296876 + 2 * 842609326
        + 18538750076 + 19360062527 + 293553734298  := by
  intros
  unfold jCoeff at *
  norm_num
  done


end GM
