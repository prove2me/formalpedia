-- Prove2me | solution 1 for Miyadera2026.H_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:07:35.820131+00:00
-- url     : https://prove2.me/submissions/ef038325-346a-4833-90e3-1a33c146c174

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Algebra.BigOperators.ModEq

open Finset Matrix Miyadera2026

theorem solution (n : ℕ) (i : Fin n) :
    (∃! h : ℤ → ℤ, IsH n i h) ∧ ∀ h, IsH n i h → ∀ k, h k ≠ 0 → (k + n + 1) % 2 = 0 := by
  classical
  let flip (ε : Fin n → Bool) : Fin n → Bool := fun j => !(ε j)
  have flip_involutive : Function.Involutive flip := by
    intro ε
    funext j
    simp [flip]
  have flip_sgn (b : Bool) : sgn (!b) = -sgn b := by cases b <;> decide
  have flip_surplus (ε : Fin n → Bool) : surplus (flip ε) = -surplus ε := by
    simp [surplus, flip, flip_sgn, Finset.sum_neg_distrib]
  have flip_mem {k : ℤ} {ε : Fin n → Bool}
      (he : ε ∈ (adm n).filter (fun e => surplus e = k)) :
      flip ε ∈ (adm n).filter (fun e => surplus e = -k) := by
    simp only [Finset.mem_filter, adm, Finset.mem_univ, true_and] at he ⊢
    refine ⟨?_, by rw [flip_surplus, he.2]⟩
    intro j hj h
    exact he.1 j hj ⟨Bool.not_inj h.1, Bool.not_inj h.2⟩
  have coef_odd (k : ℤ) : gcoef n i (-k) = -gcoef n i k := by
    calc
      gcoef n i (-k) = ∑ ε ∈ (adm n).filter (fun e => surplus e = k), -sgn (ε i) := by
        unfold gcoef
        refine Finset.sum_nbij' flip flip (fun _ he => ?_) (fun _ he => flip_mem he)
          (fun ε _ => flip_involutive ε) (fun ε _ => flip_involutive ε) ?_
        · simpa only [neg_neg] using flip_mem he
        · intro ε _
          simp [flip, flip_sgn]
      _ = -gcoef n i k := by simp only [gcoef, Finset.sum_neg_distrib]
  have surplus_le (ε : Fin n → Bool) : surplus ε ≤ (n : ℤ) := by
    calc
      surplus ε ≤ ∑ _j : Fin n, (1 : ℤ) :=
        Finset.sum_le_sum (fun j _ => by cases ε j <;> decide)
      _ = n := by simp
  have surplus_parity (ε : Fin n → Bool) : surplus ε % 2 = (n : ℤ) % 2 := by
    have hs : (∑ j : Fin n, sgn (ε j)) ≡ (∑ _j : Fin n, (1 : ℤ)) [ZMOD 2] :=
      Int.ModEq.sum (fun j _ => by cases ε j <;> decide)
    simpa [surplus, Int.ModEq] using hs
  have coef_zero {k : ℤ} (hk : ∀ ε : Fin n → Bool, surplus ε ≠ k) : gcoef n i k = 0 := by
    simp [gcoef, hk]
  have coef_above {k : ℤ} (hk : (n : ℤ) < k) : gcoef n i k = 0 :=
    coef_zero (fun ε he => by have := surplus_le ε; omega)
  have coef_parity {k : ℤ} (hk : k % 2 ≠ (n : ℤ) % 2) : gcoef n i k = 0 :=
    coef_zero (fun ε he => hk (he ▸ surplus_parity ε))
  -- On nonnegative indices the coefficient recurrence telescopes along one parity class.
  let tail (k : ℤ) : ℤ := ∑ j ∈ range (n + 1), gcoef n i (k + 1 + 2 * (j : ℤ))
  have tail_step (k : ℤ) (hk : 0 ≤ k) : tail k = gcoef n i (k + 1) + tail (k + 2) := by
    have hlast : gcoef n i (k + 2 + 1 + 2 * (n : ℤ)) = 0 := coef_above (by omega)
    dsimp only [tail]
    rw [Finset.sum_range_succ' (fun j : ℕ => gcoef n i (k + 1 + 2 * (j : ℤ))) n,
      Finset.sum_range_succ (fun j : ℕ => gcoef n i (k + 2 + 1 + 2 * (j : ℤ))) n,
      hlast, add_zero]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    push_cast
    ring
  let h (k : ℤ) : ℤ := tail |k|
  have hsupport (k : ℤ) (hk : (n : ℤ) < |k|) : h k = 0 := by
    exact Finset.sum_eq_zero (fun j _ => coef_above (by omega))
  have hsym (k : ℤ) : h (-k) = h k := by simp [h]
  have equation_pos (k : ℤ) (hk : 0 < k) : gcoef n i k = h (k - 1) - h (k + 1) := by
    change gcoef n i k = tail |k - 1| - tail |k + 1|
    rw [abs_of_nonneg (by omega : 0 ≤ k - 1), abs_of_nonneg (by omega : 0 ≤ k + 1)]
    have hs := tail_step (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hs
    omega
  have hh : IsH n i h := by
    refine ⟨⟨n, hsupport⟩, hsym, fun k => ?_⟩
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hp := equation_pos (-k) (by omega)
      rw [coef_odd, show -k - 1 = -(k + 1) by omega,
        show -k + 1 = -(k - 1) by omega, hsym, hsym] at hp
      omega
    · have hz := coef_odd 0
      have hs := hsym 1
      norm_num at hz ⊢
      omega
    · exact equation_pos k hk
  have uniq (u : ℤ → ℤ) (hu : IsH n i u) : u = h := by
    obtain ⟨N, hN⟩ := hu.1
    funext k
    have shift (m : ℕ) : u (k + 2 * (m : ℤ)) - h (k + 2 * (m : ℤ)) = u k - h k := by
      induction m with
      | zero => simp
      | succ m hm =>
        have he := (hu.2.2 (k + 2 * (m : ℤ) + 1)).symm.trans
          (hh.2.2 (k + 2 * (m : ℤ) + 1))
        rw [show k + 2 * (m : ℤ) + 1 - 1 = k + 2 * (m : ℤ) by omega,
          show k + 2 * (m : ℤ) + 1 + 1 = k + 2 * ((m + 1 : ℕ) : ℤ) by omega] at he
        omega
    let m := N + n + k.natAbs + 1
    have hlarge : (N : ℤ) < k + 2 * (m : ℤ) ∧ (n : ℤ) < k + 2 * (m : ℤ) := by
      have hk := neg_abs_le k
      have habs := abs_nonneg k
      dsimp only [m]
      push_cast
      omega
    have habs := le_abs_self (k + 2 * (m : ℤ))
    have hs := shift m
    rw [hN _ (hlarge.1.trans_le habs), hsupport _ (hlarge.2.trans_le habs)] at hs
    omega
  refine ⟨⟨h, hh, uniq⟩, fun u hu k hne => ?_⟩
  rw [uniq u hu] at hne
  by_contra hk
  apply hne
  apply Finset.sum_eq_zero
  intro j _
  apply coef_parity
  intro hj
  apply hk
  rcases le_or_gt 0 k with hsign | hsign
  · rw [abs_of_nonneg hsign] at hj
    omega
  · rw [abs_of_neg hsign] at hj
    omega

