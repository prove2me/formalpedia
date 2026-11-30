-- Prove2me | solution 1 for qform_bdMat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:32:22.658077+00:00
-- url     : https://prove2.me/submissions/068421fd-e120-4f78-b83e-1af683107227

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {m : ℕ} (h d : Fin m → ℝ → ℂ) (hh : ∀ i, Continuous (h i))
    (hd : ∀ i, Continuous (d i)) (C : ℝ) (c : Fin m → ℂ) :
    qform (bdMat h d C) c =
      -(∫ θ in (0 : ℝ)..(2 * π), conj (∑ i, c i * h i θ) * ∑ j, c j * d j θ).re -
        C * ∫ θ in (0 : ℝ)..(2 * π), ‖∑ i, c i * h i θ‖ ^ 2 := by
  have hcont : ∀ i j, Continuous fun θ => conj (c i) *
      (-(conj (h i θ) * d j θ) - C * (conj (h i θ) * h j θ)) * c j := by
    intro i j
    have := (hh i).star
    fun_prop
  have h1 : ∑ i, ∑ j, conj (c i) * bdMat h d C i j * c j =
      ∫ θ in (0 : ℝ)..(2 * π), ∑ i, ∑ j, conj (c i) *
        (-(conj (h i θ) * d j θ) - C * (conj (h i θ) * h j θ)) * c j := by
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      (continuous_finset_sum _ fun j _ => hcont i j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum fun j _ => (hcont i j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bdMat, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have h2 : ∀ θ, ∑ i, ∑ j, conj (c i) *
        (-(conj (h i θ) * d j θ) - C * (conj (h i θ) * h j θ)) * c j =
      -(conj (∑ i, c i * h i θ) * ∑ j, c j * d j θ) -
        (C : ℂ) * ((‖∑ i, c i * h i θ‖ ^ 2 : ℝ) : ℂ) := by
    intro θ
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]; ring
  have hs : Continuous fun θ => ∑ i, c i * h i θ := continuous_finset_sum _ fun i _ => by
      have := hh i; fun_prop
  have hc1 : Continuous fun θ => conj (∑ i, c i * h i θ) * ∑ j, c j * d j θ := by
    have h' : Continuous fun θ => ∑ j, c j * d j θ := continuous_finset_sum _ fun i _ => by
      have := hd i; fun_prop
    exact hs.star.mul h'
  have hc2 : Continuous fun θ => ‖∑ i, c i * h i θ‖ ^ 2 := by fun_prop
  have i1 : IntervalIntegrable (fun θ => -(conj (∑ i, c i * h i θ) * ∑ j, c j * d j θ))
      MeasureTheory.volume 0 (2 * π) := hc1.neg.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (C : ℂ) * ((‖∑ i, c i * h i θ‖ ^ 2 : ℝ) : ℂ))
      MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _
  unfold qform
  rw [h1, funext h2, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  simp
