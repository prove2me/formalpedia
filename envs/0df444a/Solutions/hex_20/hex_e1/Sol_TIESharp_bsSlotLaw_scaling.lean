-- Prove2me | solution 1 for TIESharp.bsSlotLaw_scaling
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:03:46.751907+00:00
-- url     : https://prove2.me/submissions/ce80a6d6-c128-48dd-914c-1abd147def95

import Mathlib
import Definitions.hex_5c.hex_c5.Def_TIESharp_Nonneg
import Definitions.hex_bd.hex_29.Def_TIESharp_opt
import Definitions.hex_bf.hex_40.Def_TIESharp_IsBSSlotLaw

open TIESharp

private theorem bsCol_scale {n : ℕ} (c : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    bsCol (fun k => c k / r) = bsCol c := by
  funext i
  have hinf : (⨅ k, c k / r) = (⨅ k, c k) / r := by
    have := Real.mul_iInf_of_nonneg (inv_nonneg.2 hr.le) c
    simp only [div_eq_inv_mul]
    exact this.symm
  have hle : ∀ x : ℝ, x / r ≤ 2 * ((⨅ k, c k) / r) ↔ x ≤ 2 * (⨅ k, c k) := by
    intro x
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hr]
  have hinv : ∀ x : ℝ, (x / r)⁻¹ ^ 2 = r ^ 2 * x⁻¹ ^ 2 := by
    intro x
    rw [inv_div, div_pow, inv_pow, div_eq_mul_inv]
  have hr2 : r ^ 2 ≠ 0 := by positivity
  unfold bsCol
  simp only [hinf]
  by_cases h0 : (⨅ k, c k) = 0
  · have h0' : (⨅ k, c k) / r = 0 := by rw [h0, zero_div]
    simp [h0, h0', hr.ne']
  · have h0' : (⨅ k, c k) / r ≠ 0 := div_ne_zero h0 hr.ne'
    simp only [h0, h0', if_false, hle, hinv]
    rw [← Finset.mul_sum]
    by_cases hc : c i ≤ 2 * ⨅ k, c k
    · simp only [hc, if_true]
      rw [mul_div_mul_left _ _ hr2]
    · simp [hc]

private theorem bsProb_scale {n m : ℕ} (t : Fin n → Fin m → ℝ) (c : ℝ) (hc : 0 < c) :
    bsProb (fun i j => t i j / c) = bsProb t := by
  funext i j
  unfold bsProb
  exact congrFun (bsCol_scale (fun k => t k j) c hc) i

private theorem slotStart_scale {n m : ℕ} (t : Fin n → Fin m → ℝ) (c : ℝ) (hc : 0 < c) :
    slotStart (fun i j => t i j / c) = slotStart t := by
  funext i j
  unfold slotStart
  rw [bsProb_scale t c hc]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro j' _
  simp only [div_lt_div_iff_of_pos_right hc, div_left_inj' hc.ne']

private theorem overlap_scale {n m : ℕ} (t : Fin n → Fin m → ℝ) (c : ℝ) (hc : 0 < c) :
    overlap (fun i j => t i j / c) = overlap t := by
  funext i j k
  unfold overlap
  rw [bsProb_scale t c hc, slotStart_scale t c hc]

private theorem slotFeasible_scale {n m : ℕ} (t : Fin n → Fin m → ℝ) (c : ℝ) (hc : 0 < c)
    (A : Fin m → Fin n) :
    SlotFeasible (fun i j => t i j / c) A ↔ SlotFeasible t A := by
  unfold SlotFeasible
  rw [overlap_scale t c hc]

theorem solution (m : ℕ) (t : Fin 7 → Fin m → ℝ) (c : ℝ) (hc : 0 < c)
    (y : (Fin m → Fin 7) → ℝ) :
    (TIESharp.IsBSSlotLaw (fun i j => t i j / c) y ↔ TIESharp.IsBSSlotLaw t y) ∧
    TIESharp.opt (fun i j => t i j / c) = TIESharp.opt t / c ∧
    ∀ A : Fin m → Fin 7,
      MatousekLP.Scheduling.makespan (Matrix.of (fun i j => t i j / c)) A =
        MatousekLP.Scheduling.makespan (Matrix.of t) A / c := by
  have hms : ∀ A : Fin m → Fin 7,
      MatousekLP.Scheduling.makespan (Matrix.of (fun i j => t i j / c)) A =
        MatousekLP.Scheduling.makespan (Matrix.of t) A / c := by
    intro A
    unfold MatousekLP.Scheduling.makespan MatousekLP.Scheduling.load
    have := Real.mul_iSup_of_nonneg (inv_nonneg.2 hc.le)
      (fun i : Fin 7 => ∑ j ∈ Finset.univ.filter (fun j => A j = i), (Matrix.of t) i j)
    simp only [div_eq_inv_mul]
    rw [this]
    congr 1
    funext i
    rw [Finset.mul_sum]
    rfl
  refine ⟨?_, ?_, hms⟩
  · unfold IsBSSlotLaw
    rw [bsProb_scale t c hc]
    simp only [slotFeasible_scale t c hc]
  · unfold opt
    simp only [hms]
    have := Real.mul_iInf_of_nonneg (inv_nonneg.2 hc.le)
      (fun A : Fin m → Fin 7 => MatousekLP.Scheduling.makespan (Matrix.of t) A)
    simp only [div_eq_inv_mul]
    exact this.symm
