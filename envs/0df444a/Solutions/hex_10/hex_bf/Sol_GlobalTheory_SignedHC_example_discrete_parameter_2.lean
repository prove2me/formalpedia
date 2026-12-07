-- Prove2me | solution 2 for GlobalTheory.SignedHC.example_discrete_parameter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:08.770477+00:00
-- url     : https://prove2.me/submissions/edb2f5ab-5b41-4ac1-bad9-602c9a610711

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
theorem solution : exGrid.parD0 = {(2, true), (1, true), (0, true), (-1, true), (-7, false)} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
