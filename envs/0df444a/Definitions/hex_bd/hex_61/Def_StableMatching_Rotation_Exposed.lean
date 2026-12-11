-- Prove2me | Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
-- name    : StableMatching_Rotation_Exposed
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:55:30.931897+00:00
-- url     : https://prove2.me/theorems/bd61a612-6bef-5575-b5fe-cf2618be331d
-- title:
--   Exposed rotation cycles and their quotient
-- statement:
--   Defines ExposedRotation and cyclic successor and predecessor indices. Rotation-pair data specify the entries of an exposed cycle. The bundle supplies an equivalence relation on exposed representatives and their quotient, used when comparing with the abstract rotation.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Exposed.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Exposed.lean#L15-L26, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Exposed.lean#L7-L9, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Exposed.lean#L11-L13, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Exposed.lean#L28-L29
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Theorem 2.11 (corresponding result or component), PDF page 11, https://arxiv.org/pdf/2611.06604v1#page=11

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

def cycleNext {k : Nat} (hk : 1 < k) (i : Fin k) : Fin k :=
  have h1 : 0 < k := by omega
  ⟨(i.val + 1) % k, Nat.mod_lt (i.val + 1) h1⟩

def cyclePrev {k : Nat} (hk : 1 < k) (i : Fin k) : Fin k :=
  have h1 : 0 < k := by omega
  ⟨(i.val + k - 1) % k, Nat.mod_lt (i.val + k - 1) h1⟩

structure ExposedRotation (smp : SMP n) where
  M : StableMatching smp
  k : Nat
  hk : 1 < k
  man : Fin k → smp.Man
  woman : Fin k → smp.Woman
  man_injective : Function.Injective man
  matched : ∀ i, M.matching.partnerOfMan (man i) = woman i
  movesDown :∀ i, woman i ≺[man i] woman (cycleNext hk i)
  nextAccepts : ∀ i, man (cyclePrev hk i) ≺[woman i] man i
  nextIsBest : ∀ i w,
    (woman i ≺[man i] w) → (man i ≺[w] M.matching.partnerOfWoman w) → woman (cycleNext hk i) ≼[man i] w

def IsRotationPair (ρ : ExposedRotation smp) (m : smp.Man) (w : smp.Woman) : Prop :=
  ∃ i, m = ρ.man i ∧ w = ρ.woman i

def ExposedRotation.Equivalent
    (ρ₁ ρ₂ : ExposedRotation smp) : Prop :=
  ∀ m w,
    IsRotationPair ρ₁ m w ↔ IsRotationPair ρ₂ m w

theorem ExposedRotation.Equivalent.refl
    (ρ : ExposedRotation smp) :
    ρ.Equivalent ρ := by
  intro m w
  rfl

theorem ExposedRotation.Equivalent.symm
    {ρ₁ ρ₂ : ExposedRotation smp}
    (h : ρ₁.Equivalent ρ₂) :
    ρ₂.Equivalent ρ₁ := by
  intro m w
  rw [h]

theorem ExposedRotation.Equivalent.trans
    {ρ₁ ρ₂ ρ₃ : ExposedRotation smp}
    (h₁₂ : ρ₁.Equivalent ρ₂)
    (h₂₃ : ρ₂.Equivalent ρ₃) :
    ρ₁.Equivalent ρ₃ := by
  intro m w
  rw [h₁₂, h₂₃]

def ExposedRotation.setoid (smp : SMP n) : Setoid (ExposedRotation smp) where
  r := ExposedRotation.Equivalent
  iseqv := ⟨ExposedRotation.Equivalent.refl, ExposedRotation.Equivalent.symm, ExposedRotation.Equivalent.trans⟩

/-- ExposedRotationを変更するペアのみに着目する同値関係で割ったもの -/
def ExposedRotationQuotient (smp : SMP n) : Type :=
  Quotient (ExposedRotation.setoid smp)

end Rotation

end SMP

end StableMatching


