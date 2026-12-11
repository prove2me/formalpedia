-- Prove2me | Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
-- name    : StableMatching_Basic_Stability
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:43:15.700801+00:00
-- url     : https://prove2.me/theorems/8910ce92-7a86-5942-bae1-3c9d96801842
-- title:
--   Blocking pairs, stable matchings, and their finite type
-- statement:
--   Defines IsBlockingPair, IsStable and the StableMatching subtype. Gives extensionality and change-of-side facts, finiteness and a finite stable matching type, and bounds the number of stable matchings by the factorial count of all matchings.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Stability.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Stability.lean#L8-L16, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Stability.lean#L18-L24, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Stability.lean#L26-L36, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Stability.lean#L40-L45
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Matching

/--
`(m, w)` が matching `M` の blocking pair であること。
-/
def IsBlockingPair
    {smp : SMP n}
    (M : smp.Matching)
    (m : smp.Man)
    (w : smp.Woman) : Prop :=
  (w ≺[m] M.partnerOfMan m) ∧ (m ≺[w] M.partnerOfWoman w)

/--
matching `M` が安定であること。
-/
def IsStable
    {smp : SMP n}
    (M : smp.Matching) : Prop :=
  ∀ m w, ¬ M.IsBlockingPair m w

/-- 安定なマッチングを男女交換しても安定性は保たれる。-/
theorem isStable_swap
    {smp : SMP n}
    {M : smp.Matching}
    (hM : M.IsStable) :
    (M.swap).IsStable := by
  intro m w blocking
  let oldW : smp.Woman := (smp.swapManEquiv).symm m
  let oldM : smp.Man := (smp.swapWomanEquiv).symm w
  apply hM oldM oldW
  exact ⟨blocking.2, blocking.1⟩

end Matching

/--
問題 `smp` の stable matching。
-/
structure StableMatching (smp : SMP n) where
  matching : smp.Matching
  isStable : matching.IsStable

@[ext]
theorem StableMatching.ext_partnerOfMan
    {smp : SMP n}
    {S₁ S₂ : smp.StableMatching}
    (h : ∀ m, S₁.matching.partnerOfMan m = S₂.matching.partnerOfMan m) :
    S₁ = S₂ := by
  let ⟨M₁, h₁⟩ := S₁
  let ⟨M₂, h₂⟩ := S₂
  have hM : M₁ = M₂ := Matching.ext_partnerOfMan h
  simp [hM]

/-- 二つの安定マッチングで相手が異なる男性全体。 -/
def StableMatching.changedMen {smp : SMP n}
    (M N : smp.StableMatching) : Set smp.Man :=
  {m | M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m}

/-- 安定マッチングを男女交換後の問題へ移す。-/
def StableMatching.swap
    {smp : SMP n}
    (S : smp.StableMatching) : (smp.swap).StableMatching :=
  {
    matching := S.matching.swap
    isStable := Matching.isStable_swap S.isStable
  }

@[simp]
theorem StableMatching.swap_swap
    {smp : SMP n}
    (S : smp.StableMatching) : S.swap.swap = S := by
  rfl

def StableMatching.toMatching {smp : SMP n} :
    StableMatching smp → Matching smp :=
  fun S => S.matching

theorem StableMatching.toMatching_injective {smp: SMP n} :
    Function.Injective (StableMatching.toMatching (smp := smp)) := by
  intro S₁ S₂ h
  let ⟨M₁, h₁⟩ := S₁
  let ⟨M₂, h₂⟩ := S₂
  simp [toMatching] at h
  ext m
  simp [h]

instance stableMatchingFinite
    {smp : SMP n} :
    Finite (StableMatching smp) :=
  Finite.of_injective (StableMatching.toMatching (smp := smp))
    (StableMatching.toMatching_injective (smp := smp))

noncomputable instance stableMatchingFintype
    {smp : SMP n} :
    Fintype (StableMatching smp) :=
  Fintype.ofFinite (StableMatching smp)

theorem card_stableMatching_le_factorial
    (smp : SMP n) :
    Fintype.card (StableMatching smp) ≤ n.factorial := by
  calc
    Fintype.card (StableMatching smp)
        ≤ Fintype.card (Matching smp) :=
      Fintype.card_le_of_injective
        (StableMatching.toMatching (smp := smp))
        (StableMatching.toMatching_injective (smp := smp))
    _ = n.factorial := Matching.card_matching smp

end SMP

end StableMatching


