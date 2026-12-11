-- Prove2me | Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
-- name    : StableMatching_Basic_Preference
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:42:15.828785+00:00
-- url     : https://prove2.me/theorems/7cd212c9-fb4d-5af3-ba38-5e0cf7631bec
-- title:
--   Strict and weak preference comparisons
-- statement:
--   Defines strict and weak preferences for both sides by their ranks, including the instance-dependent notation and decidability. Provides strict transitivity, asymmetry and total preference for distinct alternatives alongside the weak comparison laws and behavior under swapping the market.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Preference.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Preference.lean#L6-L13, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Preference.lean#L15-L22, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Preference.lean#L24-L31, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Preference.lean#L33-L40
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

/--
男性 `m` が `w₂` より `w₁` を好む。
-/
def Man.Prefers
    {smp : SMP n}
    (m : smp.Man)
    (w₁ w₂ : smp.Woman) : Prop :=
  manRank m w₁ < manRank m w₂

/--
男性 `m` が `w₂` より `w₁` を少なくとも同程度に好む。
-/
def Man.PrefersOrEqual
    {smp : SMP n}
    (m : smp.Man)
    (w₁ w₂ : smp.Woman) : Prop :=
  manRank m w₁ ≤ manRank m w₂

/--
女性 `w` が `m₂` より `m₁` を好む。
-/
def Woman.Prefers
    {smp : SMP n}
    (w : smp.Woman)
    (m₁ m₂ : smp.Man) : Prop :=
  womanRank w m₁ < womanRank w m₂

/--
女性 `w` が `m₂` より `m₁` を少なくとも同程度に好む。
-/
def Woman.PrefersOrEqual
    {smp : SMP n}
    (w : smp.Woman)
    (m₁ m₂ : smp.Man) : Prop :=
  womanRank w m₁ ≤ womanRank w m₂

notation:50 w₁ " ≺[" m "] " w₂ => Man.Prefers m w₁ w₂

notation:50 m₁ " ≺[" w "] " m₂ => Woman.Prefers w m₁ m₂

notation:50 w₁ " ≼[" m "] " w₂ => Man.PrefersOrEqual m w₁ w₂

notation:50 m₁ " ≼[" w "] " m₂ => Woman.PrefersOrEqual w m₁ m₂

@[simp]
theorem Man.prefers_swap
    {smp : SMP n} (w : smp.Woman) (m₁ m₂ : smp.Man) :
    (smp.swapWoman m₁ ≺[smp.swapMan w] smp.swapWoman m₂) ↔ (m₁ ≺[w] m₂) := by
  rfl

@[simp]
theorem Woman.prefers_swap
    {smp : SMP n} (m : smp.Man) (w₁ w₂ : smp.Woman) :
    (smp.swapMan w₁ ≺[smp.swapWoman m] smp.swapMan w₂) ↔ (w₁ ≺[m] w₂) := by
  rfl

@[simp]
theorem Man.prefers_swap_swap
    {smp : SMP n} (m : smp.Man) (w₁ w₂ : smp.Woman) :
    (smp.swap.swapWoman (smp.swapMan w₁) ≺[smp.swap.swapMan (smp.swapWoman m)]
      smp.swap.swapWoman (smp.swapMan w₂)) ↔ (w₁ ≺[m] w₂) := by
  rfl

@[simp]
theorem Woman.prefers_swap_swap
    {smp : SMP n} (w : smp.Woman) (m₁ m₂ : smp.Man) :
    (smp.swap.swapMan (smp.swapWoman m₁) ≺[smp.swap.swapWoman (smp.swapMan w)]
      smp.swap.swapMan (smp.swapWoman m₂)) ↔ (m₁ ≺[w] m₂) := by
  rfl

@[simp]
theorem Man.prefersOrEqual_swap_swap
    {smp : SMP n} (m : smp.Man) (w₁ w₂ : smp.Woman) :
    (smp.swap.swapWoman (smp.swapMan w₁) ≼[smp.swap.swapMan (smp.swapWoman m)]
      smp.swap.swapWoman (smp.swapMan w₂)) ↔ (w₁ ≼[m] w₂) := by
  rfl

@[simp]
theorem Woman.prefersOrEqual_swap_swap
    {smp : SMP n} (w : smp.Woman) (m₁ m₂ : smp.Man) :
    (smp.swap.swapMan (smp.swapWoman m₁) ≼[smp.swap.swapWoman (smp.swapMan w)]
      smp.swap.swapMan (smp.swapWoman m₂)) ↔ (m₁ ≼[w] m₂) := by
  rfl

@[simp]
theorem Man.prefersOrEqual_swap
    {smp : SMP n} (w : smp.Woman) (m₁ m₂ : smp.Man) :
    (smp.swapWoman m₁ ≼[smp.swapMan w] smp.swapWoman m₂) ↔ (m₁ ≼[w] m₂) := by
  rfl

@[simp]
theorem Woman.prefersOrEqual_swap
    {smp : SMP n} (m : smp.Man) (w₁ w₂ : smp.Woman) :
    (smp.swapMan w₁ ≼[smp.swapWoman m] smp.swapMan w₂) ↔ (w₁ ≼[m] w₂) := by
  rfl

instance manPrefersDecidable
    {smp : SMP n} (m : smp.Man) (w₁ w₂ : smp.Woman) :
    Decidable (w₁ ≺[m] w₂) := by
  unfold Man.Prefers
  infer_instance

instance womanPrefersDecidable
    {smp : SMP n} (w : smp.Woman) (m₁ m₂ : smp.Man) :
    Decidable (m₁ ≺[w] m₂) := by
  unfold Woman.Prefers
  infer_instance

instance manPrefersOrEqualDecidable
    {smp : SMP n} (m : smp.Man) (w₁ w₂ : smp.Woman) :
    Decidable (w₁ ≼[m] w₂) := by
  unfold Man.PrefersOrEqual
  infer_instance

instance womanPrefersOrEqualDecidable
    {smp : SMP n} (w : smp.Woman) (m₁ m₂ : smp.Man) :
    Decidable (m₁ ≼[w] m₂) := by
  unfold Woman.PrefersOrEqual
  infer_instance

@[simp]
theorem Man.prefersOrEqual_refl
    {smp : SMP n}
    (m : smp.Man) : ∀ w, w ≼[m] w := by
  intro w
  exact le_refl _

theorem Man.prefersOrEqual_trans
    {smp : SMP n}
    (m : smp.Man) : ∀ ⦃w₁ w₂ w₃⦄, (w₁ ≼[m] w₂) → (w₂ ≼[m] w₃) → (w₁ ≼[m] w₃) := by
  intro w₁ w₂ w₃ h₁ h₂
  exact le_trans h₁ h₂

theorem Man.prefersOrEqual_antisymm
    {smp : SMP n} {w₁ w₂ : smp.Woman} (m : smp.Man)
    (h₁ : w₁ ≼[m] w₂) (h₂ : w₂ ≼[m] w₁) : w₁ = w₂ := by
  unfold Man.PrefersOrEqual at h₁ h₂
  have : manRank m w₁ = manRank m w₂ := by omega
  exact manRank_injective m this

@[simp]
theorem Woman.prefersOrEqual_refl
    {smp : SMP n}
    (w : smp.Woman) : ∀ m, m ≼[w] m := by
  intro m
  exact le_refl _

theorem Woman.prefersOrEqual_trans
    {smp : SMP n}
    (w : smp.Woman) : ∀ ⦃m₁ m₂ m₃⦄, (m₁ ≼[w] m₂) → (m₂ ≼[w] m₃) → (m₁ ≼[w] m₃) := by
  intro m₁ m₂ m₃ h₁ h₂
  exact le_trans h₁ h₂

theorem Woman.prefersOrEqual_antisymm
    {smp : SMP n} {m₁ m₂ : smp.Man} (w : smp.Woman)
    (h₁ : m₁ ≼[w] m₂) (h₂ : m₂ ≼[w] m₁) : m₁ = m₂ := by
  unfold Woman.PrefersOrEqual at h₁ h₂
  have : womanRank w m₁ = womanRank w m₂ := by omega
  exact womanRank_injective w this

theorem Man.prefers_iff_not_prefersOrEqual
    {smp : SMP n}
    (m : smp.Man) (w₁ w₂ : smp.Woman) :
    (w₁ ≺[m] w₂) ↔ ¬ (w₂ ≼[m] w₁) := by
  unfold Man.Prefers Man.PrefersOrEqual
  exact lt_iff_not_ge

theorem Man.prefersOrEqual_iff_not_prefers
    {smp : SMP n}
    (m : smp.Man) (w₁ w₂ : smp.Woman) :
    (w₁ ≼[m] w₂) ↔ ¬ (w₂ ≺[m] w₁) := by
  unfold Man.Prefers Man.PrefersOrEqual
  exact not_lt.symm

theorem Man.prefers_iff_prefersOrEqual_and_ne
    {smp : SMP n}
    (m : smp.Man) (w₁ w₂ : smp.Woman) :
    (w₁ ≺[m] w₂) ↔ ((w₁ ≼[m] w₂) ∧ w₁ ≠ w₂) := by
  unfold Man.Prefers Man.PrefersOrEqual
  constructor
  · intro h
    constructor
    . omega
    · intro h_eq
      rw [h_eq] at h
      omega
  · rintro ⟨h_le, h_ne⟩
    apply lt_of_le_of_ne h_le
    intro h_eq
    exact h_ne (manRank_injective m h_eq)

theorem Woman.prefers_iff_not_prefersOrEqual
    {smp : SMP n}
    (w : smp.Woman) (m₁ m₂ : smp.Man) :
    (m₁ ≺[w] m₂) ↔ ¬ (m₂ ≼[w] m₁) := by
  unfold Woman.Prefers Woman.PrefersOrEqual
  exact lt_iff_not_ge

theorem Woman.prefersOrEqual_iff_not_prefers
    {smp : SMP n}
    (w : smp.Woman) (m₁ m₂ : smp.Man) :
    (m₁ ≼[w] m₂) ↔ ¬ (m₂ ≺[w] m₁) := by
  unfold Woman.Prefers Woman.PrefersOrEqual
  exact not_lt.symm

theorem Woman.prefers_iff_prefersOrEqual_and_ne
    {smp : SMP n}
    (w : smp.Woman) (m₁ m₂ : smp.Man) :
    (m₁ ≺[w] m₂) ↔ ((m₁ ≼[w] m₂) ∧ m₁ ≠ m₂) := by
  unfold Woman.Prefers Woman.PrefersOrEqual
  constructor
  · intro h
    constructor
    . omega
    · intro h_eq
      rw [h_eq] at h
      omega
  · rintro ⟨h_le, h_ne⟩
    apply lt_of_le_of_ne h_le
    intro h_eq
    exact h_ne (womanRank_injective w h_eq)

@[simp]
theorem Man.prefers_irrefl
    {smp : SMP n}
    (m : smp.Man) : ∀ w, ¬ (w ≺[m] w) := by
  intro w
  simp [Man.Prefers]

theorem Man.prefers_trans
    {smp : SMP n}
    (m : smp.Man) : ∀ ⦃w₁ w₂ w₃⦄, (w₁ ≺[m] w₂) → (w₂ ≺[m] w₃) → (w₁ ≺[m] w₃) := by
  intro w₁ w₂ w₃ h₁ h₂
  exact lt_trans h₁ h₂

theorem Man.prefers_asymm
    {smp : SMP n}
    (m : smp.Man) : ∀ ⦃w₁ w₂⦄, (w₁ ≺[m] w₂) → ¬ (w₂ ≺[m] w₁) := by
  intro w₁ w₂ h₁ h₂
  exact lt_asymm h₁ h₂

theorem Man.prefers_total
    {smp : SMP n}
    (m : smp.Man) {w₁ w₂ : smp.Woman} (h : w₁ ≠ w₂) :
    (w₁ ≺[m] w₂) ∨ (w₂ ≺[m] w₁) := by
  -- rcases lt_or_gt_of_ne (fun h' => h (manRank_injective m h')) with h' | h'
  -- · exact Or.inl h'
  -- · exact Or.inr h'
  have : manRank m w₁ ≠ manRank m w₂ := by
    intro h'
    exact h (manRank_injective m h')
  have : manRank m w₁ < manRank m w₂ ∨ manRank m w₂ < manRank m w₁ := by
    exact lt_or_gt_of_ne this
  simp_all [Man.Prefers]

@[simp]
theorem Woman.prefers_irrefl
    {smp : SMP n}
    (w : smp.Woman) : ∀ m, ¬ (m ≺[w] m) := by
  intro m
  simp [Woman.Prefers]

theorem Woman.prefers_trans
    {smp : SMP n}
    (w : smp.Woman) : ∀ ⦃m₁ m₂ m₃⦄, (m₁ ≺[w] m₂) → (m₂ ≺[w] m₃) → (m₁ ≺[w] m₃) := by
  intro m₁ m₂ m₃ h₁ h₂
  exact lt_trans h₁ h₂

theorem Woman.prefers_asymm
    {smp : SMP n}
    (w : smp.Woman) : ∀ ⦃m₁ m₂⦄, (m₁ ≺[w] m₂) → ¬ (m₂ ≺[w] m₁) := by
  intro m₁ m₂ h₁ h₂
  exact lt_asymm h₁ h₂

theorem Woman.prefers_total
    {smp : SMP n}
    (w : smp.Woman) {m₁ m₂ : smp.Man} (h : m₁ ≠ m₂) :
    (m₁ ≺[w] m₂) ∨ (m₂ ≺[w] m₁) := by
  -- rcases lt_or_gt_of_ne (fun h' => h (womanRank_injective w h')) with h' | h'
  -- · exact Or.inl h'
  -- · exact Or.inr h'
  have : womanRank w m₁ ≠ womanRank w m₂ := by
    intro h'
    exact h (womanRank_injective w h')
  have : womanRank w m₁ < womanRank w m₂ ∨ womanRank w m₂ < womanRank w m₁ := by
    exact lt_or_gt_of_ne this
  simp_all [Woman.Prefers]

end SMP

end StableMatching


