-- Prove2me | Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
-- name    : Quantum_QuantumMechanics_OperatorNotation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:38:46.624157+00:00
-- url     : https://prove2.me/theorems/1ded433f-9b2c-577d-853d-cb048b56ae2b
-- title:
--   Operator Notation
-- statement:
--   Definitions and structural lemmas for Operator Notation, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorNotation.lean

import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Algebra.Module.LinearMap
set_option autoImplicit true
namespace QuantumState
universe u
abbrev L (ℋ : Type u) [AddCommGroup ℋ] [Module ℂ ℋ] : Type u :=
  ℋ →ₗ[ℂ] ℋ
abbrev B (ℋ : Type u) [AddCommGroup ℋ] [Module ℂ ℋ] [TopologicalSpace ℋ] : Type u :=
  ℋ →L[ℂ] ℋ
end QuantumState


