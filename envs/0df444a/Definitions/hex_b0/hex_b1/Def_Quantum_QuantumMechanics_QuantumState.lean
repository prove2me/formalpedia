-- Prove2me | Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
-- name    : Quantum_QuantumMechanics_QuantumState
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:33:57.349433+00:00
-- url     : https://prove2.me/theorems/b0b145dc-a266-5a3a-8581-daa7f32ed015
-- title:
--   Quantum State
-- statement:
--   Definitions and structural lemmas for Quantum State, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/QuantumState.lean

import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
set_option autoImplicit true
namespace QuantumState
universe u v
class Qudit (a : Type u) extends
  NormedAddCommGroup a,
  InnerProductSpace ℂ a,
  CompleteSpace a,
  FiniteDimensional ℂ a
abbrev I (ℋ : Type u) [AddCommGroup ℋ] [Module ℂ ℋ] : L ℋ :=
  LinearMap.id
notation "⟨" x "∣" y "⟩" => inner ℂ x y
notation X "†" => LinearMap.adjoint X
variable {ℋ : Type u} [Qudit ℋ]
noncomputable abbrev Tr : L ℋ →ₗ[ℂ] ℂ := LinearMap.trace ℂ ℋ
example (X : L ℋ) : Prop := IsStarNormal X
example (X : L ℋ) : Prop := IsSelfAdjoint X
example (X : L ℋ) : Prop := X.IsPositive
def IsPositiveDefinite (X : L ℋ) : Prop :=
  X.IsPositive ∧ X.det ≠ 0
def IsProjective (X : L ℋ) : Prop :=
  X.IsPositive ∧ IsIdempotentElem X
def IsDensity (X : L ℋ) : Prop :=
  X.IsPositive ∧ Tr X = 1
example (X : L ℋ) : Prop := X ∈ unitary (L ℋ)
end QuantumState


