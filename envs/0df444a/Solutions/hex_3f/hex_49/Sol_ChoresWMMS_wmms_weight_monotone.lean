-- Prove2me | solution 1 for ChoresWMMS.wmms_weight_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:07:32.108633+00:00
-- url     : https://prove2.me/submissions/56ad0c8d-85c7-4450-9652-43fe7b1ed2a2

import Theorems.hex_2c.hex_5b.Thm_ChoresWMMS_wmms_weight_sandwich

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : ChoresWMMS.Instance N M) (hv : I'.v = I.v) (hpos : ∀ j, 0 < I.w j)
    (hle : ∀ j, I.w j ≤ I'.w j) (i : N) (hnn : ∀ e, 0 ≤ I.v i e) :
    ((∀ j, j ≠ i → I'.w j = I.w j) → WMMS I i ≤ WMMS I' i) ∧
      (I'.w i = I.w i → WMMS I' i ≤ WMMS I i) := by
  have hpos' : ∀ j, 0 < I'.w j := fun j => lt_of_lt_of_le (hpos j) (hle j)
  constructor
  · intro hother
    set c := I'.w i / I.w i with hc
    have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ (hpos i), one_mul]; exact hle i
    have hge : ∀ j, I'.w j ≤ c * I.w j := by
      intro j
      by_cases hj : j = i
      · rw [hj, hc, div_mul_cancel₀ _ (hpos i).ne']
      · rw [hother j hj]; nlinarith [hpos j]
    have h := (wmms_weight_sandwich I I' hv hpos c hle hge i hnn).1
    have hcw : c * I.w i = I'.w i := by rw [hc, div_mul_cancel₀ _ (hpos i).ne']
    rw [hcw, div_le_div_iff_of_pos_right (hpos' i)] at h
    exact h
  · intro hi
    set c := ∑ j, I'.w j / I.w j with hc
    have hge : ∀ j, I'.w j ≤ c * I.w j := by
      intro j
      have h1 : I'.w j / I.w j ≤ c :=
        Finset.single_le_sum (f := fun j => I'.w j / I.w j)
          (fun k _ => (div_pos (hpos' k) (hpos k)).le) (mem_univ j)
      rwa [div_le_iff₀ (hpos j)] at h1
    have h := (wmms_weight_sandwich I I' hv hpos c hle hge i hnn).2
    rw [hi, div_le_div_iff_of_pos_right (hpos i)] at h
    exact h
