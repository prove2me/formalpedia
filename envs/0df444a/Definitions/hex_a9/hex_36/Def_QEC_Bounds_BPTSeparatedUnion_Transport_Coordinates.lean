-- Prove2me | Definitions.hex_a9.hex_36.Def_QEC_Bounds_BPTSeparatedUnion_Transport_Coordinates
-- name    : QEC_Bounds_BPTSeparatedUnion_Transport_Coordinates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-19T06:17:03.275181+00:00
-- url     : https://prove2.me/theorems/a9369167-21dd-413c-88a7-dcf16f8125b4
-- title:
--   Coordinates
-- statement:
--   Definitions and structural lemmas for Coordinates, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Transport/Coordinates.lean

import Definitions.hex_3f.hex_bd.Def_QEC_Bounds_BPTSeparatedUnion_Separation
import Definitions.hex_ab.hex_79.Def_QEC_Bounds_GeometricLocalityTradeoff_Entropy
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


