-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.decodedRetryPoolPhysicalProtocolTerminalOutputSlots_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T20:53:22.019198+00:00
-- url     : https://prove2.me/submissions/2eb64395-d9ae-4007-acd9-6e458b7c84a3

import Definitions.hex_04.hex_d9.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_Accounting
import Definitions.hex_05.hex_a2.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Successor_RecordRouting
import Definitions.hex_ca.hex_eb.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Schedule
import Definitions.hex_d6.hex_41.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_ScheduleBridge
import Theorems.hex_18.hex_21.Thm_QEC_Distillation_HH18Parameterized_decodedRetryPoolBackwardTerminalGoodCarrier_card


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open Semantics.FiniteInstrument
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
namespace QEC.Distillation.HH18Parameterized
theorem _root_.solution
    (m w z q : Nat) :
    Fintype.card (decodedRetryPoolPhysicalProtocolTerminalOutputSlots m w z q) =
      q * logicalOutputCount m w ^ z :=
  decodedRetryPoolBackwardTerminalGoodCarrier_card m w z q
end QEC.Distillation.HH18Parameterized
