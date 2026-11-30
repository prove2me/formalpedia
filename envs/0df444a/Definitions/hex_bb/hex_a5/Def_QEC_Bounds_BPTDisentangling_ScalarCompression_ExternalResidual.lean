-- Prove2me | Definitions.hex_bb.hex_a5.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_ExternalResidual
-- name    : QEC_Bounds_BPTDisentangling_ScalarCompression_ExternalResidual
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T15:01:22.004034+00:00
-- url     : https://prove2.me/theorems/bba5e455-48fb-406c-aae3-867294ba5551
-- title:
--   External Residual
-- statement:
--   Definitions and structural lemmas for External Residual, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/ScalarCompression/ExternalResidual.lean

import Definitions.hex_31.hex_02.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_ExternalLocal
set_option autoImplicit false
noncomputable section
namespace QEC
namespace Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
namespace BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
end BPTCommutingProjectorModel
end Bounds
end QEC


