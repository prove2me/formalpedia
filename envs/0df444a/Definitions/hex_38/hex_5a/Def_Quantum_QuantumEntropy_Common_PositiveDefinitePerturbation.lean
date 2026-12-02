-- Prove2me | Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
-- name    : Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:42:44.309154+00:00
-- url     : https://prove2.me/theorems/385a52da-2396-56bf-b3ec-2bca781672ed
-- title:
--   Positive Definite Perturbation
-- statement:
--   Definitions and structural lemmas for Positive Definite Perturbation, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefinitePerturbation.lean

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
end SandwichedRenyiRelativeEntropy


