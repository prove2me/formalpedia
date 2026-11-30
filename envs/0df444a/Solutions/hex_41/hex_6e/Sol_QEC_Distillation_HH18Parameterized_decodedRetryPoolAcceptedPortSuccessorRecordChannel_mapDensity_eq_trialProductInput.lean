-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.decodedRetryPoolAcceptedPortSuccessorRecordChannel_mapDensity_eq_trialProductInput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T21:07:28.387569+00:00
-- url     : https://prove2.me/submissions/5f3538da-f7b2-4ee8-9157-509d38dd595a

import Definitions.hex_90.hex_0e.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Records_AcceptedPortRecordProduct
import Definitions.hex_b3.hex_bb.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Records_MeasuredRecordProduct
import Definitions.hex_4c.hex_18.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Successor_Routing
import Definitions.hex_05.hex_a2.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Successor_RecordRouting
import Theorems.hex_fa.hex_0d.Thm_QEC_Distillation_HH18Parameterized_decodedRetryPoolAcceptedPortSuccessorRecordChannel_mapDensity
import Theorems.hex_5c.hex_c9.Thm_QEC_Distillation_HH18Parameterized_decodedRetryPoolSuccessorPortRecordProductDensity_eq_trialProductInput

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open Semantics.FiniteInstrument
open Triorthogonal.BH12NoisyInjection
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
namespace QEC.Distillation.HH18Parameterized
theorem _root_.solution
    {w r m : Nat} (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (z q : Nat) (stage : Fin z) (hstage : stage.1 + 1 < z)
    (port : LogicalSite m w)
    (hhalf : selectedLogicalPortRawError h hdegree epsilon port ≤ 1 / 2)
    (rhoUnit : DensityOperator
      (tensorPowerCarrier (PhysicalRegister m w) 0)) :
    (decodedRetryPoolAcceptedPortSuccessorRecordChannel
      m w z q stage hstage port).mapDensity
        (decodedRetryPoolAcceptedProductDensity h hdegree epsilon rhoUnit
          (decodedRetryPoolBackwardSchedule m w z q stage)) =
      tensorPowerRegisterProductDensity (PhysicalSite m w)
        (prepareMeasuredResources m w
          (noisyResources m w
            (selectedLogicalPortNextInputRate
              h hdegree epsilon port hhalf)))
        rhoUnit
        (decodedRetryPoolBackwardAttempts m w z q
          ⟨stage.1 + 1, hstage⟩) := by
  rw [decodedRetryPoolAcceptedPortSuccessorRecordChannel_mapDensity
    h hdegree epsilon rhoUnit z q stage hstage port]
  exact decodedRetryPoolSuccessorPortRecordProductDensity_eq_trialProductInput
    h hdegree epsilon z q stage hstage port hhalf rhoUnit
end QEC.Distillation.HH18Parameterized
