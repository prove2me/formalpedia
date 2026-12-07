-- Prove2me | solution 2 for QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:20:57.821634+00:00
-- url     : https://prove2.me/submissions/f4e597a3-44d4-4920-8945-17538b2b697c

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u
open QEC.Semantics.FiniteSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (S : FiniteSubsystem ι)
    (A : Operator S.selectedSystem) (h : S.selectedSystem) :
    S.extendLocal A (S.localEmbedding h) = S.localEmbedding (A h) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
