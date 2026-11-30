-- Prove2me | solution 1 for NullConeDirectUncut.finite_gaussian_product_mass_bounds
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T20:12:14.161298+00:00
-- url     : https://prove2.me/submissions/7d68b529-eca2-4198-b875-4f121592de4a

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace NullConeDirectUncut

noncomputable section

variable {ι : Type*}

/-- The inverse determinant of the doubled Gaussian precision after removal of
one squared singular value from the identity for each mode. -/
def normSq (modes : Finset ι) (a : ι → ℝ) : ℝ :=
  ∏ i ∈ modes, (1 - a i)⁻¹

theorem log_one_sub_bounds {a q : ℝ} (ha : 0 ≤ a) (haq : a ≤ q) (hq : q < 1) :
    a ≤ -Real.log (1 - a) ∧ -Real.log (1 - a) ≤ a / (1 - q) := by
  have gap : 0 < 1 - a := sub_pos.mpr (haq.trans_lt hq)
  constructor
  · linarith [Real.log_le_sub_one_of_pos gap]
  · calc
      -Real.log (1 - a) = Real.log ((1 - a)⁻¹) := (Real.log_inv _).symm
      _ ≤ (1 - a)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr gap)
      _ = a / (1 - a) := by
        field_simp
        ring
      _ ≤ a / (1 - q) := div_le_div_of_nonneg_left ha (sub_pos.mpr hq) (by linarith)

theorem normSq_pos (modes : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ modes, a i < 1) :
    0 < normSq modes a :=
  Finset.prod_pos fun i hi => inv_pos.mpr (sub_pos.mpr (ha i hi))

theorem one_le_factor {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) :
    1 ≤ (1 - a)⁻¹ := by
  rw [← one_div]
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)

theorem log_normSq_bounds (modes : Finset ι) (a : ι → ℝ) {q : ℝ}
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i ≤ q) (hq : q < 1) :
    (∑ i ∈ modes, a i) ≤ Real.log (normSq modes a) ∧
    Real.log (normSq modes a) ≤ (∑ i ∈ modes, a i) / (1 - q) := by
  unfold normSq
  rw [Real.log_prod (fun i hi => inv_ne_zero (sub_pos.mpr ((ha i hi).2.trans_lt hq)).ne')]
  simp only [Real.log_inv]
  constructor
  · exact Finset.sum_le_sum fun i hi => (log_one_sub_bounds (ha i hi).1 (ha i hi).2 hq).1
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (log_one_sub_bounds (ha i hi).1 (ha i hi).2 hq).2

theorem normSq_le_exp (modes : Finset ι) (a : ι → ℝ) {q budget : ℝ}
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i ≤ q) (hq : q < 1)
    (ht : (∑ i ∈ modes, a i) ≤ budget) :
    normSq modes a ≤ Real.exp (budget / (1 - q)) := by
  have h := (log_normSq_bounds modes a ha hq).2.trans
    (div_le_div_of_nonneg_right ht (sub_nonneg.mpr hq.le))
  simpa only [Real.exp_log (normSq_pos modes a (fun i hi => (ha i hi).2.trans_lt hq))]
    using Real.exp_le_exp.mpr h

/-- A single near-unit singular direction obstructs an absolute mass bound. -/
theorem factor_le_normSq (modes : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i < 1) {i : ι} (hi : i ∈ modes) :
    (1 - a i)⁻¹ ≤ normSq modes a := by
  classical
  calc
    (1 - a i)⁻¹ = ∏ j ∈ ({i} : Finset ι), (1 - a j)⁻¹ := by simp
    _ ≤ normSq modes a := by
      unfold normSq
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hi)
        (fun j hj => by simpa [Finset.mem_singleton.mp hj] using
          (inv_pos.mpr (sub_pos.mpr (ha i hi).2)).le)
        (fun j hj _ => one_le_factor (ha j hj).1 (ha j hj).2)

theorem gap_of_normSq_bound (modes : Finset ι) (a : ι → ℝ) {B : ℝ}
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i < 1) (hB : 0 < B)
    (hbound : normSq modes a ≤ B) {i : ι} (hi : i ∈ modes) :
    a i ≤ 1 - B⁻¹ := by
  have hfactor := (factor_le_normSq modes a ha hi).trans hbound
  rw [← one_div] at hfactor
  have hone := (div_le_iff₀ (sub_pos.mpr (ha i hi).2)).mp hfactor
  have hgap : 1 / B ≤ 1 - a i := (div_le_iff₀ hB).mpr (by simpa [mul_comm] using hone)
  rw [one_div] at hgap
  linarith


end
end NullConeDirectUncut

theorem solution {ι : Type*} (modes : Finset ι) (a : ι → ℝ) {q : ℝ}
    (ha : ∀ i ∈ modes, 0 ≤ a i ∧ a i ≤ q) (hq : q < 1) :
    let mass := ∏ i ∈ modes, (1 - a i)⁻¹
    (∑ i ∈ modes, a i) ≤ Real.log mass ∧
      mass ≤ Real.exp ((∑ i ∈ modes, a i) / (1 - q)) ∧
      ∀ B : ℝ, 0 < B → mass ≤ B →
        (∑ i ∈ modes, a i) ≤ Real.log B ∧ ∀ i ∈ modes, a i ≤ 1 - B⁻¹ := by
  have logLower := (NullConeDirectUncut.log_normSq_bounds modes a ha hq).1
  have expUpper := NullConeDirectUncut.normSq_le_exp modes a ha hq le_rfl
  have hlt : ∀ i ∈ modes, 0 ≤ a i ∧ a i < 1 :=
    fun i hi => ⟨(ha i hi).1, (ha i hi).2.trans_lt hq⟩
  have positive := NullConeDirectUncut.normSq_pos modes a (fun i hi => (hlt i hi).2)
  refine ⟨logLower, expUpper, ?_⟩
  intro B hB bound
  exact ⟨logLower.trans (Real.log_le_log positive bound),
    fun i hi => NullConeDirectUncut.gap_of_normSq_bound modes a hlt hB bound hi⟩
