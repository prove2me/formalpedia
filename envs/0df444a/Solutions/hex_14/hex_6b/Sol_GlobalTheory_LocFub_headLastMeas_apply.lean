-- Prove2me | solution 1 for GlobalTheory.LocFub.headLastMeas_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:55.252632+00:00
-- url     : https://prove2.me/submissions/20f5ab4a-48e3-42a5-b0ba-7a22fabb0b60

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LocFub
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocFub
namespace GlobalTheory.LocFub
theorem _root_.solution (n : ℕ) (v : V (n + 1)) : headLastMeas n v = (headL n v, v (Fin.last n)) := rfl
end GlobalTheory.LocFub
