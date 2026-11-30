-- Prove2me | solution 1 for GlobalTheory.RegularisedMaxTwo.rmRho_convexOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:28.344467+00:00
-- url     : https://prove2.me/submissions/f667f60c-c2b6-4d0c-a676-d82053b6cf8b

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Theorems.hex_76.hex_1d.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_rmRho__monotone_29154a1d1bb7
import Theorems.hex_7d.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Y_rmRho_deriv
import Theorems.hex_09.hex_bf.Thm_ReciprocityTheory_L2DbarEstimates_Y_rmRho_hasDerivAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.RegularisedMaxTwo
open ReciprocityTheory.L2DbarEstimates.Y
noncomputable section
namespace GlobalTheory.RegularisedMaxTwo
theorem _root_.solution : ConvexOn ℝ Set.univ rmRho :=
  Monotone.convexOn_univ_of_deriv (fun t => (rmRho_hasDerivAt t).differentiableAt)
    (by rw [rmRho_deriv]; exact rmRho'_monotone)
end GlobalTheory.RegularisedMaxTwo
