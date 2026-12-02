-- Prove2me | Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:40:17.180421+00:00
-- url     : https://prove2.me/theorems/80d84761-07a1-5d67-a1c9-848b9bcb50cd
-- title:
--   Monotonicity
-- statement:
--   Definitions and structural lemmas for Monotonicity, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/Monotonicity.lean

import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
section RepresentationSupport
open QuantumState
open scoped ComplexOrder NNReal Topology
universe uRep
variable {ℋ : Type uRep} [Qudit ℋ]
end RepresentationSupport
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
end SandwichedRenyiRelativeEntropy


