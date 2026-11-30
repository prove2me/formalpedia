-- Prove2me | Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:54:18.533957+00:00
-- url     : https://prove2.me/theorems/03d245a8-4deb-4641-a71e-34a0e2afc714
-- title:
--   Cok Len Le Of Range Le
-- statement:
--   Definitions and structural lemmas for Cok Len Le Of Range Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/CokLenLeOfRangeLe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.PropA
variable (l : ℕ) [Fact l.Prime]
def GenBy (R : ℕ) (X : Type) [AddCommGroup X] [Module ℤ_[l] X] : Prop :=
  ∃ π : (Fin R → ℤ_[l]) →ₗ[ℤ_[l]] X, Function.Surjective π
abbrev jZero (l R : ℕ) : ℕ := Nat.log l R + 3
abbrev vl (x : ℤ_[l]) : ℕ∞ := IsDiscreteValuationRing.addVal ℤ_[l] x
def IsLevel (u : ℤ_[l]) (c : ℕ) : Prop := vl l (u - 1) = c ∧ 1 ≤ c ∧ (l = 2 → 2 ≤ c)
variable {l} {X : Type} [AddCommGroup X] [Module ℤ_[l] X]
def cokLen (f : Module.End ℤ_[l] X) : ℕ∞ := Module.length ℤ_[l] (X ⧸ LinearMap.range f)
def InPow (k : ℕ) (f : Module.End ℤ_[l] X) : Prop := ∀ x : X, ∃ y : X, f x = (l : ℤ_[l]) ^ k • y
def Unip (γ : Module.End ℤ_[l] X) : Prop := ∃ N : ℕ, InPow 1 ((γ - 1) ^ N)
def twLen (γ : Module.End ℤ_[l] X) (u : ℤ_[l]) (e m : ℕ) : ℕ∞ := cokLen ((u ^ e • γ) ^ l ^ m - 1)
end UpperTheory.V.PropA
end


