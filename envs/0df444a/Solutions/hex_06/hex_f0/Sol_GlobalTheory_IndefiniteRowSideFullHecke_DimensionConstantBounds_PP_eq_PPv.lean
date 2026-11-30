-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.PP_eq_PPv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:45.405647+00:00
-- url     : https://prove2.me/submissions/2a255101-b126-4254-82a9-f45aad908567

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Theorems.hex_04.hex_b7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_Z_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
open Formalism.BasicNotions Formalism.MainNotions.WeightFamilies NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
theorem _root_.solution {D : D7} (L : SizeData₂ D) (CP : ℝ) : PP L CP = PPv D L CP 12 := by
  unfold PP grade PPv
  rw [Z_eq, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
end GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
