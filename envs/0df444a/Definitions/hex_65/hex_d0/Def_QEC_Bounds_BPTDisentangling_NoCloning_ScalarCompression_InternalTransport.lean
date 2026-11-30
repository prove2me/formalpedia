-- Prove2me | Definitions.hex_65.hex_d0.Def_QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_InternalTransport
-- name    : QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_InternalTransport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-06T06:02:37.169101+00:00
-- url     : https://prove2.me/theorems/65d0aacc-0d16-46cb-9118-8b094f8e3c79
-- title:
--   Internal Transport
-- statement:
--   Definitions and structural lemmas for Internal Transport, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/NoCloning/ScalarCompression/InternalTransport.lean

import Definitions.hex_be.hex_3b.Def_QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_Core
set_option autoImplicit false
noncomputable section
namespace QEC
namespace Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
namespace BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 1600000
end BPTCommutingProjectorModel
end Bounds
end QEC


