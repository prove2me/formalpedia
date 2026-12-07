-- Prove2me | solution 2 for Formalism.MainNotions.RadialRules.Adm_indep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:21.432478+00:00
-- url     : https://prove2.me/submissions/4183d533-b97b-4ac9-995d-21a673df4a87

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRules
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (D D' : Formalism.BasicNotions.D7) (CB Ca : ℝ) : admitted D CB Ca ↔ admitted D' CB Ca := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
