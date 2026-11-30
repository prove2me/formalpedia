-- Prove2me | Definitions.hex_2e.hex_fc.Def_QEC_Bounds_BPTSeparatedUnion_Assembly_IntertwiningCore
-- name    : QEC_Bounds_BPTSeparatedUnion_Assembly_IntertwiningCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-19T06:14:38.411031+00:00
-- url     : https://prove2.me/theorems/2efc831e-c947-4498-a6c6-b6c819017378
-- title:
--   Intertwining Core
-- statement:
--   Definitions and structural lemmas for Intertwining Core, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Assembly/IntertwiningCore.lean

import Definitions.hex_d6.hex_c0.Def_QEC_Bounds_BPTSeparatedUnion_Assembly_IntertwiningAlgebra
import Definitions.hex_b3.hex_b1.Def_QEC_Bounds_BPTDisentangling_SeparatedUnionBridge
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


