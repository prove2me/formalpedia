-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a183634
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:26.738487+00:00
-- url     : https://prove2.me/submissions/5e50cb8f-3fe7-4e70-8ee6-91c9d2ad01cf

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Sublemma_Rem_oeis_a183634

set_option autoImplicit false

open Problem

namespace Problem
open Classical PowerSeries

def R (r : Fin 2 → Fin 4) : ℕ := r 0 + (r 1 : ℕ)
def V n (x : Fin (n + 1) → Fin 2 → Fin 4) := ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)
def T (s j : ℕ) := if j % 2 = 0 then s else 6 - s
def c t := Fintype.card {r : Fin 2 → Fin 4 // R r = t}

lemma L (r) : R r ≤ 6 := by unfold R; omega

lemma VI n x : V n x ↔ ∀ j : Fin (n + 1), R (x j) = T (R (x 0)) j := by
  refine ⟨fun h j => ?_, fun h i => ?_⟩
  · have : ∀ j (hj : j < n + 1), R (x ⟨j, hj⟩) = T (R (x 0)) j := by
      intro j; induction j with
      | zero => simp [T]
      | succ k ih =>
        intro hj; have := ih (by omega); have hb := h ⟨k, by omega⟩
        unfold BlockOK at hb; have := L (x 0); unfold T R at *; simp at hb ⊢
        split_ifs at * <;> omega
    exact this j j.2
  · have h1 := h i.castSucc; have h2 := h i.succ; have := L (x 0)
    unfold T at h1 h2; unfold BlockOK; unfold R at *
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; split_ifs at h1 h2 <;> omega

lemma F n s : Fintype.card {x : {x // V n x} // R (x.1 0) = s} = ∏ j : Fin (n + 1), c (T s j) := by
  exact (Fintype.card_congr (β := ∀ j : Fin (n + 1), {r // R r = T s j})
    { toFun := fun x j => ⟨x.1.1 j, by rw [(VI n _).1 x.1.2 j, x.2]⟩
      invFun := fun f => ⟨⟨fun j => (f j).1, (VI n _).2 fun j => by
        rw [(f j).2, (f 0).2]; simp [T]⟩, by simpa [T] using (f 0).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans Fintype.card_pi

lemma A n : a n = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n) := by
  have : a n = ∑ s ∈ Finset.range 7, c s ^ (n + 1) := by
    rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := fun x => R (x 0)) (t := Finset.range 7)]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have : ∀ j : Fin (n + 1), c (T s j) = c s := by
        intro j; unfold T; split_ifs; rfl
        exact (show ∀ s : Fin 7, c (6 - s.1) = c s by unfold c R; decide) ⟨s, hs⟩
      rw [show c s ^ (n + 1) = ∏ j : Fin (n + 1), c (T s j) by simp [this], ← F, Fintype.card_subtype, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      congr 1; ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h, e⟩ => ⟨⟨x, h⟩, e, rfl⟩, fun ⟨⟨y, h⟩, e, r⟩ => by subst r; exact ⟨h, e⟩⟩
    · intro x _; have := L (x 0); simp; omega
  rw [this]; simp [Finset.sum_range_succ, show c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3 ∧
    c 5 = 2 ∧ c 6 = 1 by unfold c R; decide]; ring

theorem sol : ((∀ n : ℕ, 5 ≤ n →
      (a n : ℤ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → a n = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n))) := by
  refine ⟨fun n hn => ?_, ?_, fun n _ => A n⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, A]; push_cast; ring
  · have Q n : (a n : ℚ) = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n) := by rw [A]; push_cast; ring
    set b : ℕ → ℚ := fun n => if n = 0 then 0 else (a n : ℚ) with hb
    unfold G; rw [eq_mul_inv_iff_mul_eq (by simp)]
    have hX (k n) : coeff n ((X : ℚ⟦X⟧) ^ k * mk b) = if k ≤ n then b (n - k) else 0 := by
      rw [coeff_X_pow_mul']; simp
    rw [show mk b * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) : ℚ⟦X⟧) =
        mk b - C (10:ℚ) * (X ^ 1 * mk b) + C (35:ℚ) * (X ^ 2 * mk b) - C (50:ℚ) * (X ^ 3 * mk b)
          + C (24:ℚ) * (X ^ 4 * mk b) by simp only [map_ofNat]; ring,
      show (4 * X * (11 - 76 * X + 158 * X ^ 2 - 96 * X ^ 3) : ℚ⟦X⟧) =
        C (44:ℚ) * X ^ 1 - C (304:ℚ) * X ^ 2 + C (632:ℚ) * X ^ 3 - C (384:ℚ) * X ^ 4 by
          simp only [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, hX, coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | m <;> simp [hb, Q] <;> ring

end Problem

theorem solution :
    (∀ n : ℕ, 5 ≤ n →
      (a n : ℤ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → a n = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n)) := Problem.sol
