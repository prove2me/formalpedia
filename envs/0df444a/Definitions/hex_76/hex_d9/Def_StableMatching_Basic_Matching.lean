-- Prove2me | Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
-- name    : StableMatching_Basic_Matching
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:42:43.63581+00:00
-- url     : https://prove2.me/theorems/76d94f4c-c778-5f7f-a2b2-bdc8b25084b6
-- title:
--   Matchings as equivalences and partner lookups
-- statement:
--   Defines perfect matchings as equivalences between the two agent types, with mutually inverse partner lookups and the swap operation. Provides extensionality by men's partners, equality of partner images under complement agreement, and a finite representation for counting matchings.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Matching.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Matching.lean#L6-L10, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Matching.lean#L14-L33, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Matching.lean#L36-L40, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Matching.lean#L42-L49
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

/--
問題 `smp` に対する完全マッチング。
-/
structure Matching (smp : SMP n) where
  equiv : smp.Man ≃ smp.Woman

namespace Matching

/-- 男女を交換した問題上の対応する完全マッチング。-/
def swap
    (smp : SMP n)
    (M : smp.Matching) : (smp.swap).Matching :=
  {
    equiv := {
      toFun := fun m =>
        smp.swapWomanEquiv
          (M.equiv.symm (smp.swapManEquiv.symm m))
      invFun := fun w =>
        smp.swapManEquiv
          (M.equiv (smp.swapWomanEquiv.symm w))
      left_inv := by
        intro m
        simp
      right_inv := by
        intro w
        simp
    }
  }

@[simp]
theorem swap_swap
    {smp : SMP n}
    (M : smp.Matching) : M.swap.swap = M := by
  rfl

/--
男性 `m` のパートナー。
-/
def partnerOfMan
    {smp : SMP n}
    (M : smp.Matching)
    (m : smp.Man) : smp.Woman :=
  M.equiv m

/--
女性 `w` のパートナー。
-/
def partnerOfWoman
    {smp : SMP n}
    (M : smp.Matching)
    (w : smp.Woman) : smp.Man :=
  M.equiv.symm w

@[simp]
theorem partnerOfMan_swap
    {smp : SMP n}
    (M : smp.Matching) (w : smp.Woman) :
    (M.swap).partnerOfMan (smp.swapMan w) =
      smp.swapWoman (M.partnerOfWoman w) := by
  rfl

@[simp]
theorem partnerOfWoman_swap
    {smp : SMP n}
    (M : smp.Matching) (m : smp.Man) :
    (M.swap).partnerOfWoman (smp.swapWoman m) =
      smp.swapMan (M.partnerOfMan m) := by
  rfl

@[simp]
theorem partnerOfWoman_partnerOfMan
    {smp : SMP n}
    (M : smp.Matching) (m : smp.Man) :
    M.partnerOfWoman (M.partnerOfMan m) = m := by
  simp [partnerOfWoman, partnerOfMan]

@[simp]
theorem partnerOfMan_partnerOfWoman
    {smp : SMP n}
    (M : smp.Matching) (w : smp.Woman) :
    M.partnerOfMan (M.partnerOfWoman w) = w := by
  simp [partnerOfWoman, partnerOfMan]

/-- 補集合上で相手が一致する完全マッチングは、指定した男性集合の相手集合も一致する。 -/
theorem image_partnerOfMan_eq_of_eqOn_compl {smp : SMP n}
    {M N : Matching smp} (S : Set smp.Man)
    (h : Set.EqOn M.partnerOfMan N.partnerOfMan Sᶜ) :
    M.partnerOfMan '' S = N.partnerOfMan '' S := by
  have hCompl : M.equiv '' Sᶜ = N.equiv '' Sᶜ := Set.image_congr h
  simp only [Equiv.image_compl] at hCompl
  exact compl_injective hCompl

/-- partnerOfManの単射性 -/
theorem partnerOfMan_injective
    {smp : SMP n}
    (M : smp.Matching)
    (m₁ m₂ : smp.Man) :
    (M.partnerOfMan m₁ = M.partnerOfMan m₂) → m₁ = m₂ := by
  intro h
  rw [partnerOfMan] at h
  exact M.equiv.injective h

/-- partnerOfWomanの単射性 -/
theorem partnerOfWoman_injective
    {smp : SMP n}
    (M : smp.Matching)
    (w₁ w₂ : smp.Woman) :
    (M.partnerOfWoman w₁ = M.partnerOfWoman w₂) → w₁ = w₂ := by
  intro h
  rw [partnerOfWoman] at h
  exact M.equiv.symm.injective h

@[ext]
theorem ext_partnerOfMan
    {smp : SMP n}
    {M₁ M₂ : smp.Matching}
    (h : ∀ m, M₁.partnerOfMan m = M₂.partnerOfMan m) :
    M₁ = M₂ := by
  let ⟨e1⟩ := M₁
  let ⟨e2⟩ := M₂
  have he : e1 = e2 := by
    apply Equiv.ext
    intro m
    have := h m
    simp [partnerOfMan] at this
    exact this
  rw [he]

def matchingEquiv {smp : SMP n} :
    Matching smp ≃ (smp.Man ≃ smp.Woman) :=
{
  toFun := Matching.equiv
  invFun := fun e => ⟨e⟩
  left_inv := by intro M; cases M; rfl
  right_inv := by intro e; rfl
}

instance matchingFintype
    {smp : SMP n} :
    Fintype (Matching smp) :=
  Fintype.ofEquiv (smp.Man ≃ smp.Woman) (matchingEquiv (smp := smp)).symm

theorem card_matching
    (smp : SMP n) :
    Fintype.card (Matching smp) = n.factorial := by
  let manWomanEquiv : smp.Man ≃ smp.Woman :=
    { toFun := fun m => ⟨m.val⟩
      invFun := fun w => ⟨w.val⟩
      left_inv := by intro m; rfl
      right_inv := by intro w; rfl }
  rw [Fintype.card_congr (matchingEquiv (smp := smp))]
  rw [Fintype.card_equiv manWomanEquiv]
  rw [smp.card_man]

end Matching

end SMP

end StableMatching


