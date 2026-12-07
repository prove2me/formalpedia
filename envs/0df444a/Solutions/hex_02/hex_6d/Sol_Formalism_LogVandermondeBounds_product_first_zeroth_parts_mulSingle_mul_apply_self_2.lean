-- Prove2me | solution 2 for Formalism.LogVandermondeBounds.product_first_zeroth_parts.mulSingle_mul_apply_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:52.000902+00:00
-- url     : https://prove2.me/submissions/baf449c7-a301-4a36-b5cf-8b096540f27f

import Definitions.hex_f2.hex_43.Def_Formalism_LogVandermondeBounds_FinrankFiberSumZero
import Definitions.hex_44.hex_5f.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_MulSingleMulApplySelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LogVandermondeBounds Formalism.LogVandermondeBounds.product_first_zeroth_parts
open Finset
variable {ι H K : Type} [Fintype ι] [DecidableEq ι] [Group H] [Fintype H] [DecidableEq H] [Field K]
omit [Fintype H]
theorem solution (v : ι) (c : H) (h : ι → H) :
    ((Pi.mulSingle v c : ι → H) * h) v = c * h v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
