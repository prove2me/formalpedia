-- Prove2me | solution 1 for ShiftedSemigroupCore.four_gen_peak_residue_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:03:12.810627+00:00
-- url     : https://prove2.me/submissions/8a824d15-4167-4b12-abb8-721f26a7709e

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution
    (b c p x m1 mb mc b0 r s g0 u v : Nat)
    (hb : 2 ≤ b) (hbc : b < c) (hp : 1 ≤ p)
    (hnot : ¬ InFourGen b c (p - 1) x)
    (hm1_le : m1 ≤ b - 1)
    (hr_lt : r < b) (hu_lt : u < b)
    (heq0_p : m1 + mb + mc = p) (heq0_x : m1 + mb * b + mc * c = x)
    (heqb_p : b0 + r + s = p) (heqb_x : r + s * c = x + b)
    (heqc_p : g0 + u + v = p) (heqc_x : u + v * b = x + c) :
    mc < s ∧ mb < v ∧ r + u + 1 ≤ m1 ∧ r + u ≤ b - 2 ∧ r + u ≤ c - 3 := by
  have hs_gt : mc < s := by
    cases Nat.lt_or_ge mc s with
    | inl hlt => exact hlt
    | inr hms =>
      have h1 : (mb + 1) * b = mb * b + b := Nat.succ_mul mb b
      have h2 : mc * c = s * c + (mc - s) * c := by
        rw [← Nat.add_mul]; congr 1; omega
      have hdiff_x : m1 + (mb + 1) * b + (mc - s) * c = r := by omega
      have hmb1 : b ≤ (mb + 1) * b := by omega
      omega
  have hv_gt : mb < v := by
    cases Nat.lt_or_ge mb v with
    | inl hlt => exact hlt
    | inr hmv =>
      have h1 : (mc + 1) * c = mc * c + c := Nat.succ_mul mc c
      have h2 : mb * b = v * b + (mb - v) * b := by
        rw [← Nat.add_mul]; congr 1; omega
      have hdiff_x : m1 + (mb - v) * b + (mc + 1) * c = u := by omega
      have hmc1 : c ≤ (mc + 1) * c := by omega
      omega
  have hru_le : r + u + 1 ≤ m1 := by
    cases Nat.lt_or_ge (r + u) m1 with
    | inl hlt => omega
    | inr hge =>
      exfalso
      apply hnot
      refine ⟨b0 + g0 + 1, r + u - m1, v - mb - 1, s - mc - 1, ?_, ?_⟩
      · omega
      · have hvb : (v - mb - 1) * b + mb * b + b = v * b := by
          have h1 : (v - mb - 1 + mb + 1) * b = v * b := by congr 1; omega
          rw [Nat.succ_mul, Nat.add_mul] at h1
          exact h1
        have hsc : (s - mc - 1) * c + mc * c + c = s * c := by
          have h1 : (s - mc - 1 + mc + 1) * c = s * c := by congr 1; omega
          rw [Nat.succ_mul, Nat.add_mul] at h1
          exact h1
        omega
  refine ⟨hs_gt, hv_gt, hru_le, by omega, by omega⟩
