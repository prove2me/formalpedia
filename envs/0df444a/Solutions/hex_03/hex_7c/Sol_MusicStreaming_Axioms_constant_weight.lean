-- Prove2me | solution 1 for MusicStreaming.Axioms.constant_weight
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:06:19.194266+00:00
-- url     : https://prove2.me/submissions/0e7f2f18-3449-4721-91eb-813c1e28877a

import Mathlib
import Definitions.hex_95.hex_56.Def_MusicStreaming_Axioms_Setting

open MusicStreaming.Axioms

namespace A_Music

lemma wsingle {n : ℕ} (ω : ℕ → (Fin n → ℕ) → ℝ) (j : ℕ) (x : Fin n → ℕ) (hx : x ≠ 0)
    (i : Fin n) : weightedIndex ω (Finsupp.single j x) i = ω j x * x i := by
  unfold weightedIndex
  rw [Finsupp.support_single_ne_zero j hx, Finset.sum_singleton, Finsupp.single_eq_same]

lemma link {n : ℕ} (I : Index n) (hE : EqualIndividualImpact I)
    (ω : ℕ → (Fin n → ℕ) → ℝ) (hIω : ∀ t, I t = weightedIndex ω t)
    (j j' : ℕ) (hjj : j ≠ j') (x y : Fin n → ℕ) (i : Fin n) (hxy : x i = y i) (hpos : 0 < x i) :
    ω j x = ω j' y := by
  have hx : x ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hy : y ≠ 0 := fun h => by rw [h] at hxy; rw [hxy] at hpos; simp at hpos
  set t : Problem n := Finsupp.single j x + Finsupp.single j' y with ht
  have tj : t j = x := by simp [ht, Finsupp.single_apply, hjj]
  have tj' : t j' = y := by simp [ht, Finsupp.single_apply, hjj]
  have mj : j ∈ t.support := by rw [Finsupp.mem_support_iff, tj]; exact hx
  have mj' : j' ∈ t.support := by rw [Finsupp.mem_support_iff, tj']; exact hy
  have e1 : t.erase j = Finsupp.single j' y := by
    ext k : 1
    rw [Finsupp.erase_apply]
    split_ifs with h
    · subst h; simp [Finsupp.single_apply, hjj]
    · simp [ht, Finsupp.single_apply, h, eq_comm]
  have e2 : t.erase j' = Finsupp.single j x := by
    ext k : 1
    rw [Finsupp.erase_apply]
    split_ifs with h
    · subst h; simp [Finsupp.single_apply, hjj, Ne.symm hjj]
    · simp [ht, Finsupp.single_apply, h, eq_comm]
  have := hE t i j j' mj mj' (by rw [tj, tj', hxy])
  rw [e1, e2, hIω, hIω, wsingle ω j' y hy, wsingle ω j x hx, ← hxy] at this
  have hp : (0 : ℝ) < x i := by exact_mod_cast hpos
  exact (mul_right_cancel₀ hp.ne' this).symm

end A_Music

theorem solution {n : ℕ} (hn : 2 ≤ n) (I : Index n) (hI : IsIndex I)
    (hH : Homogeneity I) (hA : Additivity I) (hE : EqualIndividualImpact I)
    (ω : ℕ → (Fin n → ℕ) → ℝ) (hω : ∀ j x, 0 < ω j x) (hIω : ∀ t, I t = weightedIndex ω t) :
    ∀ (j j' : ℕ) (x y : Fin n → ℕ), x ≠ 0 → y ≠ 0 → ω j x = ω j' y := by
  have L := A_Music.link I hE ω hIω
  let one : Fin n → ℕ := fun _ => 1
  -- every weight equals the weight of `one` for user `u + 2`
  have key : ∀ u (x : Fin n → ℕ), x ≠ 0 → ω u x = ω (u + 2) one := by
    intro u x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i := by
      by_cases h : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    let z : Fin n → ℕ := Function.update one i (x i)
    have h1 : ω u x = ω (u + 1) z :=
      L u (u + 1) (by omega) x z i (by simp [z]) (Nat.pos_of_ne_zero hi)
    have h2 : ω (u + 1) z = ω (u + 2) one :=
      L (u + 1) (u + 2) (by omega) z one k (by simp [z, hk, one]) (by simp [z, hk, one])
    rw [h1, h2]
  have cst : ∀ a b : ℕ, ω a one = ω b one := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    · exact L a b hab one one ⟨0, by omega⟩ rfl (by simp [one])
  intro j j' x y hx hy
  rw [key j x hx, key j' y hy, cst]
