-- Prove2me | Definitions.hex_d7.hex_ba.Def_QEC_Coding_QuantumTanner_TensorApproximation
-- name    : QEC_Coding_QuantumTanner_TensorApproximation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-07T00:22:53.966975+00:00
-- url     : https://prove2.me/theorems/d7ba6ee7-35ed-4365-b262-c884e6344c59
-- title:
--   Tensor Approximation
-- statement:
--   Definitions and structural lemmas for Tensor Approximation, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/TensorApproximation.lean

import Definitions.hex_b5.hex_21.Def_QEC_Coding_QuantumTanner_Goodness
set_option autoImplicit false
noncomputable section
namespace QEC.Coding.QuantumTanner
open Classical
universe v
variable {A B : Type v} [Fintype A] [Fintype B]
end QEC.Coding.QuantumTanner


