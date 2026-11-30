-- Prove2me | Definitions.hex_1a.hex_55.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_BornMass
-- name    : QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_BornMass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-11T19:58:01.530559+00:00
-- url     : https://prove2.me/theorems/1a55de6a-77cb-4afc-9d2d-ea5fdb0322fc
-- title:
--   Born Mass
-- statement:
--   Definitions and structural lemmas for Born Mass, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Physical/BornMass.lean

import Definitions.hex_8a.hex_a5.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_SuccessEvent
import Definitions.hex_bf.hex_09.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Schedule_SuccessBudget
import Definitions.hex_7f.hex_b9.Def_QEC_Semantics_Instruments_Sequential_BornMass
set_option autoImplicit false
noncomputable section
namespace QEC
namespace Distillation
namespace HH18Parameterized
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.FiniteInstrument
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
end HH18Parameterized
end Distillation
end QEC


