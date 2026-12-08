-- Prove2me | solution 2 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.rG_rE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:51:53.446153+00:00
-- url     : https://prove2.me/submissions/1d54b677-e7f5-45ca-bf4f-7529ff8f086b

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem solution (s : Scale) : rG s = rE s.eps := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
