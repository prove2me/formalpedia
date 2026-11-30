-- Prove2me | Definitions.hex_71.hex_b8.Def_QEC_Bounds_BPTDisentangling_Joint_Compression_FirstCutCodeProjection
-- name    : QEC_Bounds_BPTDisentangling_Joint_Compression_FirstCutCodeProjection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T16:37:33.424923+00:00
-- url     : https://prove2.me/theorems/71b8dcfe-5d1d-492f-ba31-37170c798cc7
-- title:
--   First Cut Code Projection
-- statement:
--   Definitions and structural lemmas for First Cut Code Projection, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/Joint/Compression/FirstCutCodeProjection.lean

import Definitions.hex_c0.hex_74.Def_QEC_Bounds_BPTDisentangling_Joint_Compression_FirstCutFactorNonzero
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


