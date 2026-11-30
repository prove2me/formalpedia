-- Prove2me | Definitions.hex_4e.hex_4a.Def_QEC_Bounds_BPTDisentangling_Joint_CommonFactorization
-- name    : QEC_Bounds_BPTDisentangling_Joint_CommonFactorization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T19:51:35.833376+00:00
-- url     : https://prove2.me/theorems/4e4abe48-3a5d-4944-bad0-3bd7f29aace4
-- title:
--   Common Factorization
-- statement:
--   Definitions and structural lemmas for Common Factorization, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/Joint/CommonFactorization.lean

import Definitions.hex_98.hex_84.Def_QEC_Bounds_BPTDisentangling_Joint_Sequential_Blocks
import Definitions.hex_92.hex_56.Def_QEC_Bounds_BPTDisentangling_Joint_Sequential_Factorization
import Definitions.hex_2c.hex_70.Def_QEC_Bounds_BPTDisentangling_Joint_CommonFactorizationData
import Definitions.hex_26.hex_d2.Def_QEC_Bounds_BPTDisentangling_Joint_CommonFactorizationNonzeroData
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


