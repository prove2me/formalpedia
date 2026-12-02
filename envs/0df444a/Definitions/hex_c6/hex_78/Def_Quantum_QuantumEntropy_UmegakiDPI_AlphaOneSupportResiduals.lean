-- Prove2me | Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
-- name    : Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:49:51.591886+00:00
-- url     : https://prove2.me/theorems/c678384f-7fa0-5532-ac0c-93ee86e2b42f
-- title:
--   Alpha One Support Residuals
-- statement:
--   Definitions and structural lemmas for Alpha One Support Residuals, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
set_option autoImplicit true
section EigenvectorTransport
open QuantumState
end EigenvectorTransport
section RepresentationSupport
open QuantumState SandwichedRenyiRelativeEntropy
open scoped ComplexOrder NNReal Topology
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]
end RepresentationSupport
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
noncomputable def weightedScalar (s x : ℝ) : ℝ :=
  (|x| ^ s * Real.log (|x| ^ s)) / s
end SandwichedRenyiRelativeEntropy.AlphaOneSupport


