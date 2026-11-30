-- Prove2me | Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:15:38.806586+00:00
-- url     : https://prove2.me/theorems/0399f8c4-357b-5f7a-adb1-a661c1cd6024
-- title:
--   Exists Same Images Matrix
-- statement:
--   Definitions and structural lemmas for Exists Same Images Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSameImagesMatrix.lean

import Mathlib
import Definitions.hex_dc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantSchwartzMemSpanLatticeIndicators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.DownLift.SplitGen
section Matrices
variable (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
  [Field K] [Algebra O K] [IsFractionRing O K] (n r : ℕ)
def invFun (d : O) : Submodule ℂ (Matrix (Fin n) (Fin r) K → ℂ) where
  carrier := {Φ | (∀ x (z : Matrix (Fin n) (Fin r) O), Φ (x + (d • z).map (algebraMap O K)) = Φ x) ∧
    (∀ x, Φ x ≠ 0 → ∃ z : Matrix (Fin n) (Fin r) O, algebraMap O K d • x = z.map (algebraMap O K)) ∧
    ∀ (h : GL (Fin n) O) x, Φ ((h : Matrix _ _ O).map (algebraMap O K) * x) = Φ x}
  zero_mem' := ⟨fun _ _ => rfl, fun _ h => absurd rfl h, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun x z => by simp only [Pi.add_apply, a1, b1], fun x hx => ?_, fun h x => by simp only [Pi.add_apply, a3, b3]⟩
    by_cases h : a x = 0
    · exact b2 x fun h' => hx (by simp [h, h'])
    · exact a2 x h
  smul_mem' := by
    rintro c a ⟨a1, a2, a3⟩
    exact ⟨fun x z => by simp only [Pi.smul_apply, a1], fun x hx => a2 x fun h => hx (by simp [h]),
      fun h x => by simp only [Pi.smul_apply, a3]⟩
variable {O K n r}
end Matrices
end GlobalTheory.DownLift.SplitGen


