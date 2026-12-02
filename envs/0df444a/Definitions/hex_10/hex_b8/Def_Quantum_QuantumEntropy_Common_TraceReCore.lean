-- Prove2me | Definitions.hex_10.hex_b8.Def_Quantum_QuantumEntropy_Common_TraceReCore
-- name    : Quantum_QuantumEntropy_Common_TraceReCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:35:06.090714+00:00
-- url     : https://prove2.me/theorems/10b88706-5f35-5571-b967-59ec8a2fe997
-- title:
--   Trace Re Core
-- statement:
--   Definitions and structural lemmas for Trace Re Core, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/TraceReCore.lean

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
set_option autoImplicit true
namespace QuantumEntropy
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
noncomputable def realTrace (a : B ℋ) : ℝ :=
  (Tr (a : L ℋ)).re
end
end QuantumEntropy


