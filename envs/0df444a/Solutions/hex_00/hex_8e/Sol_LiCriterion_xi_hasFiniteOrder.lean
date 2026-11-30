-- Prove2me | solution 1 for LiCriterion.xi_hasFiniteOrder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:22.331596+00:00
-- url     : https://prove2.me/submissions/15a9920c-fedb-46c3-a15d-3cfda0f6bb53

import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Theorems.hex_18.hex_4b.Thm_LiCriterion_XiGrowth_riemannXi_hasFiniteOrder


set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution : Hadamard.hasFiniteOrder riemannXi :=
  XiGrowth.riemannXi_hasFiniteOrder
end LiCriterion
