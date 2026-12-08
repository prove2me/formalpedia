-- Prove2me | solution 2 for QEC.Distillation.HH18Parameterized.routedDepthScheduleActualOutputError_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:46:38.615229+00:00
-- url     : https://prove2.me/submissions/62a7c0a3-9340-466b-a346-392d9515840e

import Definitions.hex_ea.hex_12.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PathYield
import Definitions.hex_ca.hex_eb.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Schedule
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
attribute [local instance 100] Fintype.ofFinite
theorem solution {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon) :
    routedDepthScheduleActualOutputError h hdegree epsilon hsmall 0 = epsilon.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
