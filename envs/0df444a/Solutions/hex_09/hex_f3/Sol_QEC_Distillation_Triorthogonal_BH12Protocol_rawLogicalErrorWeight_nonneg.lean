-- Prove2me | solution 1 for QEC.Distillation.Triorthogonal.BH12Protocol.rawLogicalErrorWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T17:04:27.070281+00:00
-- url     : https://prove2.me/submissions/c94fede8-f9a0-4ac5-bfc3-c50ef0395727

import Definitions.hex_fa.hex_b8.Def_QEC_Distillation_Triorthogonal_EvenFamily
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_ed.hex_1e.Def_QEC_Distillation_Triorthogonal_Protocol

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open QEC.Distillation.Triorthogonal.BH12Protocol
open Semantics
open Coding
open Coding.PauliSymplectic
open BH12EvenFamily
open BH12NoisyInjection
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
namespace QEC.Distillation.Triorthogonal.BH12Protocol
theorem _root_.solution (q : Nat) (p : ErrorParameter)
    (logical : Word (ZMod 2) (OddRow q)) :
    0 ≤ rawLogicalErrorWeight q p logical := by
  apply Finset.sum_nonneg
  intro error _
  split_ifs
  · exact errorWordProbability_nonneg p error
  · rfl
end QEC.Distillation.Triorthogonal.BH12Protocol
