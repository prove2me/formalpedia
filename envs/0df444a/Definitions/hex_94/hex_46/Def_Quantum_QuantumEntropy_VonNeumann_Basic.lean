-- Prove2me | Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
-- name    : Quantum_QuantumEntropy_VonNeumann_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:39:17.333514+00:00
-- url     : https://prove2.me/theorems/94464609-60b7-5d88-b660-fcb82bda4823
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/Basic.lean

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
set_option autoImplicit true
namespace VonNeumann
open QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]
noncomputable def vonNeumannEntropy (ρ : L ℋ) : ℝ :=
  -(Tr (ρ * CFC.log ρ)).re
section
attribute [local instance 2000]
  instCStarAlgebraContinuousLinearMapComplexIdOfCompleteSpace
end
end VonNeumann


