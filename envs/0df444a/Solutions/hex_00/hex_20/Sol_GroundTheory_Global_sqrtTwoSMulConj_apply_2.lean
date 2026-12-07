-- Prove2me | solution 2 for GroundTheory.Global.sqrtTwoSMulConj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:44.04738+00:00
-- url     : https://prove2.me/submissions/0c80e960-0d1a-4989-884d-ebdc434c1772

import Mathlib
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_ea.hex_74.Def_GroundTheory_GlobalFields_TateThesis_TraceFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped Classical ComplexConjugate RealInnerProductSpace FourierTransform Real ENNReal SchwartzMap
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
theorem solution (z : ℂ) : sqrtTwoSMulConj z = (√2 : ℝ) • conj z := by 
  rfl
