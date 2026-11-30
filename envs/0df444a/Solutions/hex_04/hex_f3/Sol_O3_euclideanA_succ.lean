-- Prove2me | solution 1 for O3.euclideanA_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:58.275433+00:00
-- url     : https://prove2.me/submissions/e4f4780e-aa4a-4443-a893-4a2ff15879fc

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (k : ℕ) :
    euclideanA (k + 1) = euclideanA k + euclideanWeight (euclideanA k) := rfl
end O3
