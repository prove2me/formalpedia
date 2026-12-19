-- Prove2me | solution 1 for ChoresWMMS.lemma_1_window_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:20:05.735625+00:00
-- url     : https://prove2.me/submissions/e4aa3328-4777-4260-be09-04df7198add6

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS.SCW

open Finset

variable {n m : ℕ}

theorem owner_le (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (hrun : IsAlgorithm1Run I own) (e : Fin m) (b : Fin n) (hb : b ∈ activeSet I own e) :
    ∃ a, own e = some a ∧ I.v a e ≤ I.v b e := by
  rcases hrun e with ⟨hempty, _⟩ | ⟨a, _, hown, hmin, _⟩
  · rw [hempty] at hb; exact absurd hb (Finset.notMem_empty b)
  · exact ⟨a, hown, hmin b hb⟩

theorem inter_eq (own : Fin m → Option (Fin n)) (h : ℕ) (S : Finset (Fin m))
    (hS : ∀ e ∈ S, e.val + 1 ≤ h) (a : Fin n) :
    bundleAfter own h a ∩ S = S.filter (fun e => own e = some a) := by
  ext e
  simp only [bundleAfter, mem_inter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩; exact ⟨⟨hS e h3, h2⟩, h3⟩

theorem window_bound (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (hrun : IsAlgorithm1Run I own) (h : ℕ) (S : Finset (Fin m)) (hS : ∀ e ∈ S, e.val + 1 ≤ h)
    (b : Fin n) (hb : ∀ e ∈ S, b ∈ activeSet I own e) :
    ∑ a, I.cost a (bundleAfter own h a ∩ S) ≤ I.cost b S := by
  simp only [inter_eq own h S hS, Instance.cost, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  obtain ⟨a0, hown, hle⟩ := owner_le I own hrun e b (hb e he)
  have : (∑ a : Fin n, if own e = some a then I.v a e else 0) = I.v a0 e := by
    rw [Finset.sum_eq_single a0]
    · rw [if_pos hown]
    · intro a _ hne
      rw [if_neg]
      rw [hown]; intro hh; exact hne (Option.some_injective _ hh).symm
    · intro hh; exact absurd (mem_univ a0) hh
  rw [this]; exact hle

theorem split (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (h : ℕ)
    (S : Finset (Fin m)) :
    socialCost I own h univ =
      ∑ a, I.cost a (bundleAfter own h a ∩ S) + ∑ a, I.cost a (bundleAfter own h a \ S) := by
  unfold socialCost
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold Instance.cost
  exact (sum_inter_add_sum_sdiff _ _ _).symm

end ChoresWMMS.SCW

open ChoresWMMS ChoresWMMS.SCW Finset in
theorem solution {n m : ℕ} (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (hrun : IsAlgorithm1Run I own) (h : ℕ) (S : Finset (Fin m)) (hS : ∀ e ∈ S, e.val + 1 ≤ h)
    (b : Fin n) (hb : ∀ e ∈ S, b ∈ activeSet I own e) :
    (∀ e ∈ S, ∃ a, own e = some a ∧ I.v a e ≤ I.v b e) ∧
    ∑ a, I.cost a (bundleAfter own h a ∩ S) ≤ I.cost b S ∧
    socialCost I own h univ =
      ∑ a, I.cost a (bundleAfter own h a ∩ S) + ∑ a, I.cost a (bundleAfter own h a \ S) :=
  ⟨fun e he => owner_le I own hrun e b (hb e he), window_bound I own hrun h S hS b hb,
    split I own h S⟩
