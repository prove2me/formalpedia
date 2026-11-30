-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.gap_below_p2_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:16:34.025872+00:00
-- url     : https://prove2.me/submissions/9f2f072c-1b30-44cb-844a-08b794927f5b

import Mathlib

set_option autoImplicit false

theorem solution (cls out Q : Finset (ℤ × ℤ)) (p c : ℤ) (hp : 0 < p) (hout : out ⊆ cls)
    (hQ : Q ⊆ cls) (hcls : ∀ x ∈ cls, (x.1 + x.2) % p = c % p) :
    p ^ 2 * (((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
        (Q.filter (fun x => x.1 + x.2 = c)).card) ≤
        ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 ∧
      (∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 < p ^ 2 →
        (Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card =
          (Q.filter (fun x => x.1 + x.2 = c)).card) := by
  set Qn := Q.filter (fun x => x.1 + x.2 ≠ c) with hQn
  have hsplit : (Q.filter (fun x => x.1 + x.2 = c)).card + Qn.card = Q.card := by
    rw [hQn]
    simpa only [ne_eq] using Finset.card_filter_add_card_filter_not (s := Q)
      (p := fun x => x.1 + x.2 = c)
  have hinter : (out ∩ Q).filter (fun x => x.1 + x.2 ≠ c) = Qn ∩ out := by
    ext x; simp only [hQn, Finset.mem_filter, Finset.mem_inter]; tauto
  have hdiff : (Qn \ out).card + (Qn ∩ out).card = Qn.card := Finset.card_sdiff_add_card_inter _ _
  have hkey : ((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
      (Q.filter (fun x => x.1 + x.2 = c)).card = (Qn \ out).card := by
    rw [hinter]; omega
  have hsub : Qn \ out ⊆ (cls \ out).filter (fun x => x.1 + x.2 ≠ c) := by
    intro x hx
    simp only [hQn, Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
    exact ⟨⟨hQ hx.1.1, hx.2⟩, hx.1.2⟩
  have h1 : ((Qn \ out).card : ℤ) ≤ ((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hgap : p ^ 2 * (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ) ≤
      ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 := by
    rw [← Finset.sum_sdiff hout, add_sub_cancel_right]
    calc p ^ 2 * (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ)
        = ∑ x ∈ (cls \ out).filter (fun x => x.1 + x.2 ≠ c), p ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ (cls \ out).filter (fun x => x.1 + x.2 ≠ c), (x.1 + x.2 - c) ^ 2 := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          simp only [Finset.mem_filter, Finset.mem_sdiff] at hx
          have hne : x.1 + x.2 - c ≠ 0 := sub_ne_zero.mpr hx.2
          have hdvd : p ∣ x.1 + x.2 - c := Int.ModEq.dvd (hcls x hx.1.1).symm
          have habs : p ≤ |x.1 + x.2 - c| :=
            Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
          calc p ^ 2 ≤ |x.1 + x.2 - c| ^ 2 := pow_le_pow_left₀ hp.le habs 2
            _ = (x.1 + x.2 - c) ^ 2 := sq_abs _
      _ ≤ ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
  have hp2 : 0 < p ^ 2 := by positivity
  have hmain : p ^ 2 * (((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
      (Q.filter (fun x => x.1 + x.2 = c)).card) ≤
      ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 := by
    rw [hkey]
    exact (mul_le_mul_of_nonneg_left h1 hp2.le).trans hgap
  refine ⟨hmain, fun hlt => ?_⟩
  have hnn : (0 : ℤ) ≤ ((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
      (Q.filter (fun x => x.1 + x.2 = c)).card := by rw [hkey]; positivity
  have hlt1 : ((Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card) -
      (Q.filter (fun x => x.1 + x.2 = c)).card < 1 := by
    by_contra hge'
    have hge := not_lt.mp hge'
    have := mul_le_mul_of_nonneg_left hge hp2.le
    linarith
  linarith
