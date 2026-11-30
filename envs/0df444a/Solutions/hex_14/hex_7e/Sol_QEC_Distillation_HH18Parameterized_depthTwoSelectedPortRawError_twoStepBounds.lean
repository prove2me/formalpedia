-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.depthTwoSelectedPortRawError_twoStepBounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T04:48:25.226985+00:00
-- url     : https://prove2.me/submissions/61f3e90c-d815-4fec-af98-ab9cd408367b

import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_fe.hex_8c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_ResourceMeasurement
import Definitions.hex_7a.hex_c2.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_SelectedPort
import Definitions.hex_52.hex_2c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_DepthTwoRouting
import Theorems.hex_f7.hex_2a.Thm_QEC_Distillation_HH18Parameterized_depthTwoChildSelectedPortRawError_le_two_mul_acceptedResidual
import Theorems.hex_25.hex_1f.Thm_QEC_Distillation_HH18Parameterized_selectedLogicalPortRawError_le_two_mul_acceptedResidual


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
    (epsilon : HH18NoisyInput.DiagonalErrorRate) (child : LogicalSite m w)
    (hhalf : selectedLogicalPortRawError h hdegree epsilon child ≤ 1 / 2)
    (port : LogicalSite m w) :
    selectedLogicalPortRawError h hdegree epsilon child ≤
        2 * acceptedResidualError h hdegree epsilon ∧
      depthTwoChildSelectedPortRawError h hdegree epsilon child hhalf port ≤
        2 * acceptedResidualError h hdegree
          (selectedLogicalPortNextInputRate h hdegree epsilon child hhalf) :=
  ⟨selectedLogicalPortRawError_le_two_mul_acceptedResidual h hdegree epsilon child,
    depthTwoChildSelectedPortRawError_le_two_mul_acceptedResidual h hdegree epsilon
      child hhalf port⟩
end QEC.Distillation.HH18Parameterized
