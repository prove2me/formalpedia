-- Prove2me | Definitions.hex_1e.hex_f5.Def_MTightCornerDoubleClock
-- name    : MTightCornerDoubleClock
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:04:41.11893+00:00
-- url     : https://prove2.me/theorems/1ef57ac1-a7fc-5f85-acf5-c98cf47096d8
-- title:
--   Matroid prophet module Submission.TightCorner.DoubleClock
-- statement:
--   Module `Submission.TightCorner.DoubleClock` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/DoubleClock.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_fd.hex_d8.Def_MOAIProbabilityMatroidProphetSafeStatistics

namespace TightCorner.Zen
open OAI.MatroidProphet Set
variable {α : Type*} [Fintype α]

/-- Duplicate each guard update, not its density decision. This is an analytical
clock for applying the marked-stream certificate to every nominal birth. -/
def dd (D : ℕ → Set α) (i : ℕ) : Set α := if i%2 = 0 then ∅ else D (i/2)
def cc (C : ℕ → Set α) (i : ℕ) : Set α := if i = 0 then ∅ else C ((i-1)/2)

@[simp] theorem dd_odd (D : ℕ → Set α) (h : ℕ) : dd D (2*h+1) = D h := by
  simp [dd,show (2*h+1)%2 ≠ 0 by omega,show (2*h+1)/2 = h by omega]

@[simp] theorem cc_odd (C : ℕ → Set α) (h : ℕ) : cc C (2*h+1) = C h := by simp [cc]

@[simp] theorem cc_even (C : ℕ → Set α) (h : ℕ) : cc C (2*h+1+1) = C h := by
  simp [cc,show (2*h+1)/2 = h by omega]

@[simp] theorem act2 (h : ℕ) : activation (2*h+1) = 2 * activation h := by
  unfold activation; omega

variable (M : Matroid α) (hE : M.E = univ) (κ : ℕ) (hκ : 0 < κ) (D C : ℕ → Set α)

include hκ in
private theorem even_stage {j : ℕ} (hj : j%2 = 0) (k : ℤ) :
    nominalPath M hE κ (dd D) (cc C) j k = guardedPath M hE κ (dd D) (cc C) j k := by
  unfold nominalPath densityEnabled
  rw [show dd D j = ∅ by simp [dd,hj]]
  split
  · rw [← densityExpansion_generated M hE κ hκ ∅, empty_inter, union_empty,
      (guardedPath_flat M hE κ (dd D) (cc C) j k).closure]
  · rfl

include hκ in
private theorem twice (h : ℕ) (k : ℤ) :
    guardedPath M hE κ (dd D) (cc C) (2*h+1+1+1) k =
    M.closure (nominalPath M hE κ (dd D) (cc C) (2*h+1) k ∪
      (C h ∩ nominalPath M hE κ (dd D) (cc C) (2*h+1) (k+2))) := by
  let X := nominalPath M hE κ (dd D) (cc C) (2*h+1)
  let F := guardedPath M hE κ (dd D) (cc C) (2*h+1+1)
  have he : (2*h+1+1)%2 = 0 := by omega
  rw [guardedPath_succ, even_stage M hE κ hκ D C he, even_stage M hE κ hκ D C he,cc_even]
  have hf (l : ℤ) : F l = M.closure (X l ∪ (C h ∩ X (l+1))) := by
    unfold F X; rw [guardedPath_succ,cc_odd]
  change M.closure (F k ∪ (C h ∩ F (k+1))) = M.closure (X k ∪ (C h ∩ X (k+2)))
  apply Subset.antisymm
  · apply M.closure_subset_closure_of_subset_closure
    apply Set.union_subset
    · rw [hf]
      exact M.closure_mono (union_subset_union Set.Subset.rfl
        (inter_subset_inter Set.Subset.rfl (nominalPath_mono M hE κ (dd D) (cc C) (2*h+1) (by omega))))
    · intro x hx
      have hsub : F (k+1) ⊆ X (k+2) := by
        rw [show k+2=k+1+1 by omega]
        exact guarded_subset_next_nominal M hE κ (dd D) (cc C) (2*h+1) (k+1)
      exact M.mem_closure_of_mem (Or.inr ⟨hx.1,hsub hx.2⟩) (by simp [hE])
  · apply M.closure_mono
    apply union_subset_union (nominal_subset_guarded M hE κ (dd D) (cc C) (2*h+1) k)
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [hf,show k+1+1=k+2 by omega]
    exact M.mem_closure_of_mem (Or.inr hx) (by simp [hE])

private theorem nominal_of_guard (h : ℕ) (k : ℤ)
    (hg : guardedPath M hE κ (dd D) (cc C) (2*h+1) k = guardedPath M hE κ D C h (k/2)) :
    nominalPath M hE κ (dd D) (cc C) (2*h+1) k = nominalPath M hE κ D C h (k/2) := by
  unfold nominalPath densityEnabled
  simp only [dd_odd, act2, hg, show 2*activation h ≤ k ↔ activation h ≤ k/2 by omega]

include hκ in
theorem double_guard (h : ℕ) (k : ℤ) :
    guardedPath M hE κ (dd D) (cc C) (2*h+1) k = guardedPath M hE κ D C h (k/2) := by
  induction h generalizing k with
  | zero =>
    rw [Nat.mul_zero, guardedPath_succ, even_stage M hE κ hκ D C (show 0%2=0 from rfl),
      show cc C 0 = ∅ by simp [cc], empty_inter, union_empty, (guardedPath_flat M hE κ _ _ _ _).closure]
    simp only [guardedPath,show k < 0 ↔ k/2 < 0 by omega]
  | succ h ih =>
    rw [show 2*(h+1)+1 = 2*h+1+1+1 by omega, twice M hE κ hκ D C, guardedPath_succ,
      nominal_of_guard M hE κ D C h k (ih k), nominal_of_guard M hE κ D C h (k+2) (ih _),
      show (k+2)/2 = k/2+1 by omega]

include hκ in
theorem double_nom (h : ℕ) (k : ℤ) :
    nominalPath M hE κ (dd D) (cc C) (2*h+1) k = nominalPath M hE κ D C h (k/2) :=
  nominal_of_guard M hE κ D C h k (double_guard M hE κ hκ D C h k)

theorem no_comp (b : ℤ) (h : ℕ) : lowerCompetition M hE κ D C (fun _ => ∅) b h = ∅ := by
  induction h with
  | zero => rfl
  | succ h ih => simp [lowerCompetition,ih]

end TightCorner.Zen


