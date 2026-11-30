-- Prove2me | Definitions.hex_3d.hex_cd.Def_QEC_Bounds_BPTSeparatedUnion_Factorizations_Factorization
-- name    : QEC_Bounds_BPTSeparatedUnion_Factorizations_Factorization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-19T08:03:53.337419+00:00
-- url     : https://prove2.me/theorems/3dcd738f-858b-4d41-a284-12adee1846a8
-- title:
--   Factorization
-- statement:
--   Definitions and structural lemmas for Factorization, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Factorizations/Factorization.lean

import Definitions.hex_bd.hex_d6.Def_QEC_Bounds_BPTSeparatedUnion_Factorizations_ActualDataFactorization
import Definitions.hex_3f.hex_bd.Def_QEC_Bounds_BPTSeparatedUnion_Separation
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


