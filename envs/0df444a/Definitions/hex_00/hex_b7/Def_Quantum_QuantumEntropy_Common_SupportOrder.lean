-- Prove2me | Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
-- name    : Quantum_QuantumEntropy_Common_SupportOrder
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:43:09.417163+00:00
-- url     : https://prove2.me/theorems/00b7a422-f40d-5681-836f-5c194e0065aa
-- title:
--   Support Order
-- statement:
--   Definitions and structural lemmas for Support Order, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/SupportOrder.lean

import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
import Theorems.hex_6a.hex_db.Thm_QuantumChannel_nonneg_apply_eq_zero_of_inner_self_eq_zero
import Theorems.hex_d7.hex_b6.Thm_QuantumChannel_nonneg_eq_zero_of_le_of_apply_eq_zero

set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
@[deprecated (since := "2026-09-05")]
alias nonneg_apply_eq_zero_of_inner_self_eq_zero :=
  QuantumChannel.nonneg_apply_eq_zero_of_inner_self_eq_zero
@[deprecated (since := "2026-09-05")]
alias nonneg_eq_zero_of_le_of_apply_eq_zero := QuantumChannel.nonneg_eq_zero_of_le_of_apply_eq_zero
end SandwichedRenyiRelativeEntropy


