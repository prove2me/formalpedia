-- Prove2me | Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
-- name    : StableMatching_Rotation_Elimination_PartnerConstruction
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:56:01.994395+00:00
-- url     : https://prove2.me/theorems/de229560-3b95-50f2-8209-9e7425099ec9
-- title:
--   Partners after an exposed cycle is applied
-- statement:
--   Defines participant membership, cycle indices, and eliminatedPartner. Proves that the new partner assignment is injective and produces eliminatedMatching with partner formulas for both sides. The final stability result uses the exposed rotation conditions.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean#L8-L13, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean#L15-L20, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean#L26-L40, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean#L42-L53
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

/-- 回転に男性mが含まれるかどうか -/
def ExposedRotation.ContainsMan
    {smp : SMP n}
    (ρ : ExposedRotation smp)
    (m : smp.Man) : Prop :=
  ∃ i, ρ.man i = m

/-- 回転に女性wが含まれるかどうか -/
def ExposedRotation.ContainsWoman
    {smp : SMP n}
    (ρ : ExposedRotation smp)
    (w : smp.Woman) : Prop :=
  ∃ i, ρ.woman i = w

namespace ExposedRotation

variable {smp : SMP n} {M : StableMatching smp}

/-- cycleNextは固定点を持たない-/
@[simp]
theorem cycleNext_ne_self
    (ρ : ExposedRotation smp) (i : Fin ρ.k) (h : cycleNext ρ.hk i = i) : False := by
  simp [cycleNext] at h
  by_cases hi : i.val + 1 < ρ.k
  .
    have hval := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt hi] at hval
  .
    have : i.val + 1 = ρ.k := by omega
    simp [this] at h
    simp [← h] at this
    have hk := ρ.hk
    omega

/-- PrevのあとにNextを適用すると元の要素に戻ることを示す定理 -/
@[simp]
theorem cycleNext_cyclePrev
    (ρ : ExposedRotation smp) (i : Fin ρ.k) :
    cycleNext ρ.hk (cyclePrev ρ.hk i) = i := by
  apply Fin.ext
  unfold cycleNext cyclePrev
  simp
  have : i.val + ρ.k - 1 + 1 = i.val + ρ.k := by omega
  simp [this]
  apply Nat.mod_eq_of_lt
  exact i.isLt

/-- NextのあとにPrevを適用すると元の要素に戻ることを示す定理 -/
@[simp]
theorem cyclePrev_cycleNext
    (ρ : ExposedRotation smp) (i : Fin ρ.k) :
    cyclePrev ρ.hk (cycleNext ρ.hk i) = i := by
  apply Fin.ext
  unfold cycleNext cyclePrev
  simp

  have hi : (i : Nat) < ρ.k := i.isLt
  have hk : 1 < ρ.k := by exact ρ.hk

  calc
    ((↑i + 1) % ρ.k + ρ.k - 1) % ρ.k = ((↑i + 1) % ρ.k + (ρ.k - 1)) % ρ.k := by
        congr 1
        omega
    _ = ((↑i + 1) + (ρ.k - 1)) % ρ.k := by rw [Nat.mod_add_mod]
    _ = (↑i + ρ.k) % ρ.k := by
        congr 1
        omega
    _ = ↑i % ρ.k := by simp
    _ = ↑i := Nat.mod_eq_of_lt i.isLt

/-- Nextが単射であることを示す定理 -/
theorem cycleNext_injective
    (ρ : ExposedRotation smp) :
    Function.Injective (cycleNext ρ.hk) := by
  intro i j h
  rw [← ρ.cyclePrev_cycleNext i, ← ρ.cyclePrev_cycleNext j]
  rw [h]

/-- 回転に同じ女性がダブって現れることはない-/
theorem woman_injective
    (ρ : ExposedRotation smp) :
    Function.Injective ρ.woman := by
  intro i j h
  apply ρ.man_injective
  apply ρ.M.matching.partnerOfMan_injective
  simp [ρ.matched]
  exact h

/-- woman iのpartnerはman iである -/
@[simp]
theorem matching_partnerOfWoman_woman
    (ρ : ExposedRotation smp) (i : Fin ρ.k) :
    ρ.M.matching.partnerOfWoman (ρ.woman i) = ρ.man i := by
  rw [← ρ.matched i]
  simp

/-- 回転に含まれる男性の添字を返す -/
noncomputable def indexOf
    (ρ : ExposedRotation smp) (m : smp.Man)
    (hm : ρ.ContainsMan m) : Fin ρ.k :=
  Classical.choose hm

/-- indexOfが男性mの添字を返す -/
theorem man_indexOf
    (ρ : ExposedRotation smp) (m : smp.Man)
    (hm : ρ.ContainsMan m) :
    ρ.man (ρ.indexOf m hm) = m :=
  Classical.choose_spec hm

/-- indexOfが男性mの添字を返す -/
theorem indexOf_man
    (ρ : ExposedRotation smp) (i : Fin ρ.k) :
    ρ.indexOf (ρ.man i) ⟨i, rfl⟩ = i := by
  apply ρ.man_injective
  exact ρ.man_indexOf (ρ.man i) ⟨i, rfl⟩

/-- indexOfが指定された男性の添字を返す -/
theorem indexOf_eq
    (ρ : ExposedRotation smp) (m : smp.Man)
    (hm : ρ.ContainsMan m) (i : Fin ρ.k)
    (hi : ρ.man i = m) :
    ρ.indexOf m hm = i := by
  apply ρ.man_injective
  rw [ρ.man_indexOf m hm]
  exact hi.symm

/-- indexOfが単射であることを示す定理 -/
theorem indexOf_injective
    (ρ : ExposedRotation smp)
    (m₁ m₂ : smp.Man) (hm₁ : ρ.ContainsMan m₁) (hm₂ : ρ.ContainsMan m₂)
    (h : ρ.indexOf m₁ hm₁ = ρ.indexOf m₂ hm₂) :
    m₁ = m₂ := by
  have := ρ.man_indexOf m₁ hm₁
  rw [h] at this
  rw [man_indexOf] at this
  exact this.symm

/-- eliminatedPartnerは回転の除去後の男性mのパートナーを返す -/
noncomputable def eliminatedPartner
    (ρ : ExposedRotation smp) (m : smp.Man) : smp.Woman :=
  by
    classical
    exact if hm : ρ.ContainsMan m then
      ρ.woman (cycleNext ρ.hk (ρ.indexOf m hm))
    else
      ρ.M.matching.partnerOfMan m

/-- man iのパートーはwoman i+1 である-/
@[simp]
theorem eliminatedPartner_man
    (ρ : ExposedRotation smp) (i : Fin ρ.k) :
    ρ.eliminatedPartner (ρ.man i) =
      ρ.woman (cycleNext ρ.hk i) := by
  unfold eliminatedPartner
  have hm: ρ.ContainsMan (ρ.man i) := ⟨i, rfl⟩
  simp [hm]
  congr
  exact ρ.indexOf_eq (ρ.man i) hm i rfl

/-- 回転に含まれない男性mのeliminatedPartnerは、mの元のパートナーである -/
theorem eliminatedPartner_of_not_contains
    (ρ : ExposedRotation smp) (m : smp.Man)
    (hm : ¬ ρ.ContainsMan m) :
    ρ.eliminatedPartner m = ρ.M.matching.partnerOfMan m := by
  simp [eliminatedPartner, hm]

/-- eliminatedPartnerは単射である -/
theorem eliminatedPartner_injective
    (ρ : ExposedRotation smp) :
    Function.Injective ρ.eliminatedPartner := by
  intro m₁ m₂ h
  -- ¬ ρ.containsman mであって、w=M.matching.partnerofman mのとき、w=rho.woman iとなるiは存在しないことを先に示しておく
  have not_exists (m : smp.Man) (hm : ¬ ρ.ContainsMan m) :
      ¬ ∃ i, ρ.woman i = ρ.M.matching.partnerOfMan m := by
    intro h
    obtain ⟨i, hi⟩ := h
    unfold ContainsMan at hm
    push_neg at hm
    have hmi := hm i
    have : ρ.M.matching.partnerOfWoman (ρ.woman i) = ρ.M.matching.partnerOfWoman (ρ.M.matching.partnerOfMan m) := by rw [hi]
    simp at this
    contradiction

  by_cases h₁ : ρ.ContainsMan m₁ <;> simp [eliminatedPartner, h₁] at h
  .
    by_cases h₂ : ρ.ContainsMan m₂ <;> simp [h₂] at h
    .
      apply ρ.woman_injective at h
      apply ρ.cycleNext_injective at h
      exact ρ.indexOf_injective m₁ m₂ h₁ h₂ h
    .
      have := not_exists m₂ h₂
      exfalso
      apply this
      exists cycleNext ρ.hk (ρ.indexOf m₁ h₁)
  .
    by_cases h₂ : ρ.ContainsMan m₂ <;> simp [h₂] at h
    .
      have := not_exists m₁ h₁
      exfalso
      apply this
      exists cycleNext ρ.hk (ρ.indexOf m₂ h₂)
      exact h.symm
    .
      exact ρ.M.matching.partnerOfMan_injective m₁ m₂ h

/-- eliminatedMatchingは回転の除去後のマッチングを返す -/
noncomputable def eliminatedMatching (ρ : ExposedRotation smp) : Matching smp :=
  {
    equiv := Equiv.ofBijective ρ.eliminatedPartner
      ⟨ρ.eliminatedPartner_injective,
        (Finite.injective_iff_surjective_of_equiv ρ.M.matching.equiv).mp
          ρ.eliminatedPartner_injective⟩
  }

/-- eliminatedMatchingは回転の除去後のマッチングを返す -/
@[simp]
theorem eliminatedMatching_partnerOfMan
    (ρ : ExposedRotation smp) (m : smp.Man) :
    ρ.eliminatedMatching.partnerOfMan m = ρ.eliminatedPartner m := by
  rfl

/-- woman iの回転除去後のpartnerはman i-1である -/
@[simp]
theorem eliminatedMatching_partnerOfWoman_woman
    (ρ : ExposedRotation smp) (i : Fin ρ.k) :
    ρ.eliminatedMatching.partnerOfWoman (ρ.woman i) =
      ρ.man (cyclePrev ρ.hk i) := by
  have h := ρ.eliminatedMatching.partnerOfWoman_partnerOfMan
    (ρ.man (cyclePrev ρ.hk i))
  simp at h
  exact h

/-- womanが回転に含まれない場合のpartnerOfWoman は元のマッチングのpartnerである -/
theorem eliminatedMatching_partnerOfWoman_of_not_contains
    (ρ : ExposedRotation smp) (w : smp.Woman)
    (hw : ¬ ρ.ContainsWoman w) :
    ρ.eliminatedMatching.partnerOfWoman w = ρ.M.matching.partnerOfWoman w := by
  set m := ρ.M.matching.partnerOfWoman w with hm
  have hm' : ¬ ρ.ContainsMan m := by
    intro h
    unfold ContainsMan at h
    obtain ⟨i, hi⟩ := h
    apply hw
    exists i
    rw [← ρ.matched i]
    rw [hi, hm]
    simp
  have eliminated_partner : ρ.eliminatedMatching.partnerOfMan m = w := by
    simp
    rw [ρ.eliminatedPartner_of_not_contains m hm']
    simp [hm]
  set eliminated_matching := ρ.eliminatedMatching with hρ
  rw [←eliminated_partner]
  simp

/-- 除去後にwomanからみたpreferanceは改善 -/
theorem woman_prefersOrEqual_eliminatedPartner
    (ρ : ExposedRotation smp) (w : smp.Woman) :
    ρ.eliminatedMatching.partnerOfWoman w ≼[w]
      ρ.M.matching.partnerOfWoman w := by
  by_cases hw : ρ.ContainsWoman w
  ·
    obtain ⟨i, woman_i⟩ := hw
    rw [← woman_i]
    rw [ρ.eliminatedMatching_partnerOfWoman_woman,
      ρ.matching_partnerOfWoman_woman]
    exact le_of_lt (ρ.nextAccepts i)
  ·
    rw [ρ.eliminatedMatching_partnerOfWoman_of_not_contains w hw]
    simp

/-- eliminatedMatchingは安定である -/
theorem eliminatedMatching_isStable
    (ρ : ExposedRotation smp) :
    ρ.eliminatedMatching.IsStable := by
  intro m w hblocking
  unfold Matching.IsBlockingPair at hblocking
  have hwoman : m ≺[w] ρ.M.matching.partnerOfWoman w := lt_of_lt_of_le hblocking.right (ρ.woman_prefersOrEqual_eliminatedPartner w)
  by_cases hm : ρ.ContainsMan m
  ·
    -- ρに男性mが含まれる場合
    -- obtain ⟨i, rfl⟩ := hm
    obtain ⟨i, him⟩ := hm
    rw [← him] at hblocking hwoman
    rw [ρ.eliminatedMatching_partnerOfMan,
      ρ.eliminatedPartner_man] at hblocking
    have hne : w ≠ ρ.woman i := by
      intro h
      rw [h] at hwoman
      rw [ρ.matching_partnerOfWoman_woman] at hwoman
      exact (Woman.prefers_irrefl (ρ.woman i) (ρ.man i)) hwoman
    cases Man.prefers_total (ρ.man i) hne with
    | inl hbetter =>
      -- ρ.man iとwがblocking pairであることを示す
      have : Matching.IsBlockingPair ρ.M.matching (ρ.man i) w := by
        constructor
        .
          simp [ρ.matched]
          exact hbetter
        .
          exact hwoman
      exact ρ.M.isStable (ρ.man i) w this
    | inr hworse =>
      have hnext := ρ.nextIsBest i w hworse hwoman
      exact not_lt_of_ge hnext hblocking.left
  ·
    -- ρに男性mが含まれない場合
    apply ρ.M.isStable m w
    constructor
    ·
      rw [ρ.eliminatedMatching_partnerOfMan,
        ρ.eliminatedPartner_of_not_contains m hm] at hblocking
      exact hblocking.1
    · exact hwoman

end ExposedRotation

end Rotation

end SMP

end StableMatching


