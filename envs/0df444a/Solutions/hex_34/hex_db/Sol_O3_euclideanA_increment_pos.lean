-- Prove2me | solution 1 for O3.euclideanA_increment_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:06.37496+00:00
-- url     : https://prove2.me/submissions/cbf499bc-7fe4-4d65-933c-ddd39e429f7e

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Theorems.hex_1f.hex_70.Thm_O3_euclideanA_nonneg
import Theorems.hex_85.hex_2d.Thm_O3_euclideanWeight_pos


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (k : ℕ) :
    0 < euclideanWeight (euclideanA k) :=
  euclideanWeight_pos (euclideanA_nonneg k)
end O3
