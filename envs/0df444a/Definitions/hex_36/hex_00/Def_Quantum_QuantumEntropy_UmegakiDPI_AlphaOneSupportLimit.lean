-- Prove2me | Definitions.hex_36.hex_00.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
-- name    : Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:52:30.744262+00:00
-- url     : https://prove2.me/theorems/36000103-fbb2-5d98-91b7-7cab11c6ea97
-- title:
--   Alpha One Support Limit
-- statement:
--   Definitions and structural lemmas for Alpha One Support Limit, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportLimit.lean

import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
namespace SandwichedRenyiRelativeEntropy
open AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
end SandwichedRenyiRelativeEntropy


