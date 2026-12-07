-- Prove2me | solution 2 for GroundTheory.Brauer.CentralizerModule.mulRight_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:39.453713+00:00
-- url     : https://prove2.me/submissions/1e6019ad-352d-4115-93e0-cabcc61e7bf7

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct Module
open SkolemNoether
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] (B : Subalgebra K A)
open GroundTheory.Brauer.CentralizerModule
theorem solution (c : Subalgebra.centralizer K (B : Set A)) (x : Twist B.val) :
    (mulRight B c x).val = x.val * c := by 
  rfl
