-- Prove2me | solution 1 for LiCriterion.riemannXi_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:59.491812+00:00
-- url     : https://prove2.me/submissions/3ddbb468-a944-4ad3-a72c-006b7512d847

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity

set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  rw [riemannXi, riemannXi, completedRiemannZeta₀_one_sub]
  ring
end LiCriterion
