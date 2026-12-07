-- Prove2me | solution 2 for QEC.Locality.sum_double_delta
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:23:05.117637+00:00
-- url     : https://prove2.me/submissions/28143e64-bc4c-4870-be36-25ddf32a47fa

import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_2d.hex_fd.Def_QEC_Locality_CorrectableRegions_LocalPauliErasureTransfer
set_option autoImplicit false
open QEC QEC.Locality
open scoped TensorProduct BigOperators
open QEC Semantics
open Coding
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution {α : Type u} [Fintype α] [DecidableEq α]
    (a : α) (c v : Complex) :
    (∑ x : α, c * (if a = x then 1 else 0) * (if x = a then 1 else 0) * v) =
      c * v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
