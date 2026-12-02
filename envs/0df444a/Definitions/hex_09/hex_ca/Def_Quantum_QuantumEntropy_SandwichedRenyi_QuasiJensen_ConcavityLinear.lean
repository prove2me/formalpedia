-- Prove2me | Definitions.hex_09.hex_ca.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavityLinear
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavityLinear
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:35:35.113698+00:00
-- url     : https://prove2.me/theorems/09ca0239-c5a7-5e65-b403-88410aeb24f7
-- title:
--   Concavity Linear
-- statement:
--   Definitions and structural lemmas for Concavity Linear, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavityLinear.lean

import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction QuasiJensenSupport
open scoped ComplexOrder NNReal Topology
universe u
section JensenHaarCore
end JensenHaarCore
end SandwichedRenyiRelativeEntropy


