-- Prove2me | solution 1 for PrimeGap186.trial_polynomial_cell_error
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:49:12.982779+00:00
-- url     : https://prove2.me/submissions/ff2eee94-cda9-4474-9ade-1c4d06d55822

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_11.hex_f5.Thm_PrimeGap186_trial_two_delay_polynomial_error
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 2200000 in
theorem solution (k j n : ℕ) (hk : 0 < k) (hu : 2*(j+1) ≤ 5*k) :
    let R := fun t : ℝ => (∑ i ∈ Finset.range n, (1-t/(2*(k:ℝ)))^i) / (2*(k:ℝ))
    let P := fun t : ℝ => ∫ u in (k:ℝ)..t, R u
    let Q := fun t : ℝ => ∫ u in 2*(k:ℝ)..t, P (u-k) * R u
    let f := fun x : ℝ => if x ≤ k then (1:ℝ) else
        1 - Real.log (x/k) + if x ≤ 2*(k:ℝ) then 0 else
          ∫ u in 2*(k:ℝ)..x, Real.log ((u-k)/k) / u
    let d := if j < k then 1 else ∫ x in (j:ℝ)..(j:ℝ)+1, f x
    let a := if j < k then 1 else ∫ x in (j:ℝ)..(j:ℝ)+1,
        1 - P x + if 2*k ≤ j then Q x else 0
    0 ≤ d ∧ |d-a| ≤ 7 * (1/2:ℝ)^n := by
  intro R P Q f d a
  by_cases hj : j < k
  · simp [d,a,hj]
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hl : (k:ℝ) ≤ j := by exact_mod_cast le_of_not_gt hj
  have ht : 2*((j:ℝ)+1) ≤ 5*(k:ℝ) := by exact_mod_cast hu
  let l := (j:ℝ)
  let r := l+1
  have lr : l ≤ r := by unfold r;linarith
  have low (x : ℝ) (hx : x ∈ Icc l r) : (k:ℝ) ≤ x := hl.trans hx.1
  have high (x : ℝ) (hx : x ∈ Icc l r) : x ≤ 5/2*(k:ℝ) := by
    have := hx.2
    unfold r l at this
    linarith
  let H := fun u : ℝ => Real.log ((u-k)/k) / u
  let F := fun x : ℝ => 1 - Real.log (x/k) +
    if 2*k ≤ j then ∫ u in 2*(k:ℝ)..x, H u else 0
  let A := fun x : ℝ => 1 - P x + if 2*k ≤ j then Q x else 0
  have step (x : ℝ) (hx : x ∈ Icc l r) (g : ℝ → ℝ) (hg : g (2*(k:ℝ)) = 0) :
      (if 2*k ≤ j then g x else 0) = (if x ≤ 2*(k:ℝ) then 0 else g x) := by
    by_cases b : 2*k ≤ j
    · have h : 2*(k:ℝ) ≤ x := le_trans (show 2*(k:ℝ) ≤ j by exact_mod_cast b) hx.1
      rw [if_pos b]
      split
      · rw [le_antisymm (by assumption) h,hg]
      · rfl
    · have hn : (j:ℝ)+1 ≤ 2*(k:ℝ) := by exact_mod_cast (show j+1 ≤ 2*k by omega)
      rw [if_neg b,if_pos (hx.2.trans hn)]
  have ef (x : ℝ) (hx : x ∈ Icc l r) : F x =
      1 - Real.log (x/k) + if x ≤ 2*(k:ℝ) then 0 else ∫ u in 2*(k:ℝ)..x, H u := by
    exact congrArg (fun z => 1 - Real.log (x/k) + z)
      (step x hx (fun y => ∫ u in 2*(k:ℝ)..y, H u) (by simp))
  have ed : d = ∫ x in l..r, F x := by
    unfold d
    rw [if_neg hj]
    apply intervalIntegral.integral_congr_Ioo_of_le lr
    intro x hx
    rw [ef x ⟨hx.1.le,hx.2.le⟩]
    exact if_neg (not_le_of_gt (hl.trans_lt hx.1))
  have ea : a = ∫ x in l..r, A x := by unfold a; rw [if_neg hj]
  rw [ed,ea]
  constructor
  · apply intervalIntegral.integral_nonneg lr
    intro x hx
    rw [ef x hx]
    have lx : Real.log (x/k) ≤ 1 := by
      apply (Real.log_le_iff_le_exp (div_pos (hp.trans_le (low x hx)) hp)).mpr
      exact ((div_le_iff₀ hp).mpr (high x hx)).trans (by linarith [Real.exp_one_gt_d9])
    apply add_nonneg (sub_nonneg.mpr lx)
    split
    · exact le_rfl
    · apply intervalIntegral.integral_nonneg (by linarith)
      intro u hu'
      exact div_nonneg (Real.log_nonneg ((one_le_div hp).mpr (by linarith [hu'.1])))
        (by linarith [hu'.1])
  have cf : ContinuousOn F (Icc l r) := by
    apply ContinuousOn.add
    · exact continuousOn_const.sub (ContinuousOn.log (by fun_prop)
        (fun x hx => (div_pos (hp.trans_le (low x hx)) hp).ne'))
    by_cases b : 2*k ≤ j
    · have hh : 2*(k:ℝ) ≤ l := by unfold l; exact_mod_cast b
      have ch : ContinuousOn H (Icc (2*(k:ℝ)) r) := by
        apply ContinuousOn.div _ continuousOn_id (fun t ht' => ne_of_gt (show 0 < t by linarith [ht'.1]))
        apply ContinuousOn.log (by fun_prop)
        intro t ht'
        exact (div_pos (by linarith [ht'.1]) hp).ne'
      have ci : IntervalIntegrable H volume (2*(k:ℝ)) r :=
        ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (hh.trans lr)]; exact ch)
      have cv := intervalIntegral.continuousOn_primitive_interval' ci left_mem_uIcc
      rw [uIcc_of_le (hh.trans lr)] at cv
      simp only [if_pos b]
      exact cv.mono (Icc_subset_Icc hh le_rfl)
    · simp only [if_neg b]; exact continuousOn_const
  have cr : Continuous R := by unfold R;fun_prop
  have cp : Continuous P := intervalIntegral.continuous_primitive cr.intervalIntegrable _
  have cq : Continuous Q := intervalIntegral.continuous_primitive
    (show Continuous (fun u : ℝ => P (u-k) * R u) by fun_prop).intervalIntegrable _
  have ca : Continuous A := by unfold A;split <;> fun_prop
  have fi : IntervalIntegrable F volume l r :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le lr];exact cf)
  rw [← intervalIntegral.integral_sub fi (ca.intervalIntegrable _ _),← Real.norm_eq_abs]
  have bd (x : ℝ) (hx : x ∈ uIoc l r) : ‖F x - A x‖ ≤ 7*(1/2:ℝ)^n := by
    rw [uIoc_of_le lr] at hx
    have h : x ∈ Icc l r := ⟨hx.1.le,hx.2⟩
    rw [Real.norm_eq_abs,ef x h]
    unfold A
    rw [step x h Q (by simp [Q])]
    exact trial_two_delay_polynomial_error k x hp (low x h) (by linarith [high x h]) n
  simpa [r] using intervalIntegral.norm_integral_le_of_norm_le_const bd
