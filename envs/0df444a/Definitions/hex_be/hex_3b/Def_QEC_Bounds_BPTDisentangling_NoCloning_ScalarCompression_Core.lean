-- Prove2me | Definitions.hex_be.hex_3b.Def_QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_Core
-- name    : QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_Core
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-06T05:55:20.437264+00:00
-- url     : https://prove2.me/theorems/be3b2a55-bdf4-45d8-805c-c6570fce8390
-- title:
--   Core
-- statement:
--   Definitions and structural lemmas for Core, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/NoCloning/ScalarCompression/Core.lean

import Definitions.hex_48.hex_ed.Def_QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_Data
set_option autoImplicit false
noncomputable section
namespace QEC
namespace Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
namespace BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 800000
end BPTCommutingProjectorModel
end Bounds
end QEC


