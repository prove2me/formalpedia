-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.routedDepthPathRate_le_scheduleActualOutputError
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T20:07:55.526502+00:00
-- url     : https://prove2.me/submissions/e1cfba3c-71b2-4e10-a3ff-f4daf66c59ba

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
namespace QEC.Distillation.HH18Parameterized
theorem _root_.solution {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon)
    (depth : Nat) (path : routedDepthOutputSlots m w depth) :
    (routedDepthPathRate h hdegree epsilon hsmall depth path).1 ≤
      routedDepthScheduleActualOutputError h hdegree epsilon hsmall depth := by
  classical
  unfold routedDepthScheduleActualOutputError
  exact Finset.le_sup' (fun other =>
    (routedDepthPathRate h hdegree epsilon hsmall depth other).1)
    (Finset.mem_univ path)
end QEC.Distillation.HH18Parameterized
