-- Prove2me | Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
-- name    : Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:50:24.026572+00:00
-- url     : https://prove2.me/theorems/c0de8f22-3320-50fc-9cb9-12474cb19b35
-- title:
--   Alpha One Support Continuity
-- statement:
--   Definitions and structural lemmas for Alpha One Support Continuity, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportContinuity.lean

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology UniformConvergence
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport


