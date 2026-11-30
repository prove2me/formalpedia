-- Prove2me | Definitions.hex_58.hex_20.Def_QEC_Bounds_BPTDisentangling_SecondCut_LeftPhysical
-- name    : QEC_Bounds_BPTDisentangling_SecondCut_LeftPhysical
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T14:28:23.423531+00:00
-- url     : https://prove2.me/theorems/5820ab95-04ae-4049-add1-94ebc0a7a647
-- title:
--   Left Physical
-- statement:
--   Definitions and structural lemmas for Left Physical, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/SecondCut/LeftPhysical.lean

import Definitions.hex_6b.hex_03.Def_QEC_Bounds_BPTDisentangling_SecondCut_LeftProjection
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


