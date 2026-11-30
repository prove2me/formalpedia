-- Prove2me | solution 1 for Csg.idsCSG_bwInd_two_healthy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:43:10.706809+00:00
-- url     : https://prove2.me/submissions/bb794b92-9ace-4d65-b700-f48d0b1f2a25

import Definitions.hex_b1.hex_aa.Def_Csg_BackwardInduction
import Definitions.hex_d5.hex_d6.Def_Csg_CsgMonotone
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_55.hex_95.Def_Csg_IntrusionDetection
import Theorems.hex_77.hex_04.Thm_Csg_idsCSG_bwInd_two

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution : idsCSG.bwInd (fun _ => 0) 2 .healthy = 25 / 21 :=
  idsCSG_bwInd_two .healthy
end Csg
