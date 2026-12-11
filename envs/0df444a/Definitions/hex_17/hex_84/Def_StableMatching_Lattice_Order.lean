-- Prove2me | Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
-- name    : StableMatching_Lattice_Order
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:50:31.107912+00:00
-- url     : https://prove2.me/theorems/1784b3ed-6c0b-5043-8e8d-f653795aa73d
-- title:
--   The partial order on stable matchings
-- statement:
--   Defines MenAtLeastAsGood and the associated order, where $M\le N$ if all men weakly prefer their partner in $M$ to their partner in $N$. This is equivalent to the reversed weak comparison on women's partners. Extensionality and rank comparison supply the partial order.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Order.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Order.lean#L8-L12, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Order.lean#L14-L15, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Order.lean#L17-L23, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Order.lean#L25-L35
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Lattice

/-- 男性側から見た安定マッチングの比較関係。 -/
def MenAtLeastAsGood
    {smp : SMP n}
    (S₁ S₂ : StableMatching smp) : Prop :=
  ∀ m : smp.Man, S₁.matching.partnerOfMan m ≼[m] S₂.matching.partnerOfMan m

instance : LE (StableMatching smp) where
  le := MenAtLeastAsGood

/-- le_reflの証明 -/
theorem le_refl_smp
    {smp : SMP n}
    (S : StableMatching smp) :
    S ≤ S := by
  intro m
  simp

/-- le_transの証明 -/
theorem le_trans_smp
    {smp : SMP n}
    (S₁ S₂ S₃ : StableMatching smp)
    (h₁₂ : S₁ ≤ S₂)
    (h₂₃ : S₂ ≤ S₃) :
    S₁ ≤ S₃ := by
  intro m
  have h₁₂m := h₁₂ m
  have h₂₃m := h₂₃ m
  exact Man.prefersOrEqual_trans m h₁₂m h₂₃m

/-- le_antisymmの証明 -/
theorem le_antisymm_smp
    {smp : SMP n}
    (S₁ S₂ : StableMatching smp)
    (h₁₂ : S₁ ≤ S₂)
    (h₂₁ : S₂ ≤ S₁) :
    S₁ = S₂ := by
  let ⟨M₁, h₁⟩ := S₁
  let ⟨M₂, h₂⟩ := S₂
  have hM : M₁ = M₂ := by
    ext m
    have h₁m := h₁₂ m
    have h₂m := h₂₁ m
    simp_all
    exact Man.prefersOrEqual_antisymm m h₁m h₂m
  simp [hM]

/-- SMPに半順序関係を定義-/
instance : PartialOrder (StableMatching smp) where
  le := MenAtLeastAsGood
  le_refl := le_refl_smp
  le_trans := le_trans_smp
  le_antisymm := le_antisymm_smp

theorem le_iff_women_reverse
    (M₁ M₂ : StableMatching smp) :
    M₁ ≤ M₂ ↔
      ∀ w,
        M₂.matching.partnerOfWoman w ≼[w]
        M₁.matching.partnerOfWoman w := by
  constructor
  case mp =>
    intro h w
    by_contra h'
    have better1 : M₁.matching.partnerOfWoman w ≺[w] M₂.matching.partnerOfWoman w := by
      rw [← Woman.prefers_iff_not_prefersOrEqual] at h'
      exact h'
    set m := M₁.matching.partnerOfWoman w with hm
    have hw : M₁.matching.partnerOfMan m = w := by simp [hm]
    have better2 : w ≼[m] M₂.matching.partnerOfMan m := by
      rw [← hw]
      exact h m
    have better3 : w ≺[m] M₂.matching.partnerOfMan m := by
      by_contra h''
      rw [← Man.prefersOrEqual_iff_not_prefers] at h''
      have : M₂.matching.partnerOfMan m = w := Man.prefersOrEqual_antisymm m h'' better2
      have : M₂.matching.partnerOfWoman w = m := by simp [←this]
      simp [this] at better1
    --better1とbetter3から安定性に反することを導く
    have h_stable := M₂.isStable
    exact h_stable m w ⟨better3, better1⟩
  case mpr =>
    intro h m
    by_contra h'
    have better1 : M₂.matching.partnerOfMan m ≺[m] M₁.matching.partnerOfMan m := by
      rw [← Man.prefers_iff_not_prefersOrEqual] at h'
      exact h'
    set w := M₂.matching.partnerOfMan m with hw
    have hw' : M₂.matching.partnerOfWoman w = m := by simp [hw]
    have better2 : m ≼[w] M₁.matching.partnerOfWoman w := by
      rw [← hw']
      exact h w
    have better3 : m ≺[w] M₁.matching.partnerOfWoman w := by
      by_contra h''
      rw [← Woman.prefersOrEqual_iff_not_prefers] at h''
      have : M₁.matching.partnerOfWoman w = m := Woman.prefersOrEqual_antisymm w h'' better2
      have : M₁.matching.partnerOfMan m = w := by simp [←this]
      simp [this] at better1
    --better1とbetter3から安定性に反することを導く
    have h_stable := M₁.isStable
    exact h_stable m w ⟨better1, better3⟩

/-- M_1 < M_2 であるための必要十分条件 -/
theorem lt_iff_le_and_not_eq_man
    (M₁ M₂ : StableMatching smp) :
    M₁ < M₂ ↔
      M₁ ≤ M₂ ∧ ∃m, M₁.matching.partnerOfMan m ≺[m] M₂.matching.partnerOfMan m := by
  constructor
  case mp =>
    intro h
    constructor
    case left =>
      exact h.le
    case right =>
      have h_ne :∃ m, M₁.matching.partnerOfMan m ≠ M₂.matching.partnerOfMan m := by
        by_contra h'
        push_neg at h'
        have h_eq : M₁ = M₂ := by
          ext m
          exact h' m
        exact h.ne h_eq
      obtain ⟨m, h_m⟩ := h_ne
      exists m
      have h_m' : M₁.matching.partnerOfMan m ≼[m] M₂.matching.partnerOfMan m := h.le m
      apply (Man.prefers_iff_not_prefersOrEqual m (M₁.matching.partnerOfMan m) (M₂.matching.partnerOfMan m)).mpr
      intro h_not
      have h_eq : M₁.matching.partnerOfMan m = M₂.matching.partnerOfMan m := Man.prefersOrEqual_antisymm m h_m' h_not
      contradiction
  case mpr =>
    intro h
    have h_ne : M₁ ≠ M₂ := by
      by_contra h_eq
      obtain ⟨m, h_m⟩ := h.right
      have h_eq' : M₁.matching.partnerOfMan m = M₂.matching.partnerOfMan m := by rw [h_eq]
      simp [h_eq'] at h_m
    exact lt_of_le_of_ne h.1 h_ne

end Lattice

end SMP

end StableMatching


