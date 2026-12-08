-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.tilted_renewal_sum_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:40:11.460483+00:00
-- url     : https://prove2.me/submissions/7df52ae7-e960-404c-ba0a-1e60a9ef34d9

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Theorems.hex_22.hex_a4.Thm_LoeffenRenaud2010_Bridges_tilted_renewal_power_integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution (f : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hpos : ∀ x ≥ (0 : ℝ), 0 ≤ f x)
    (hf : IntegrableOn (fun y => Real.exp (-θ*y)*f y) (Ioi 0))
    (hsmall : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y) < 1) :
    let T := fun x => Real.exp (-θ*x) * ∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x
    IntegrableOn T (Ioi 0) ∧ (∫ x in Ioi (0 : ℝ), T x) =
      (1-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y))⁻¹ / θ := by
  let G := fun n x => Real.exp (-θ*x)*LoeffenRenaud2010.renewalPower f n x
  let k := ∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f y
  let T := fun x => Real.exp (-θ*x) * ∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x
  have hk : 0 ≤ k := by
    exact setIntegral_nonneg measurableSet_Ioi (fun y hy => mul_nonneg (Real.exp_nonneg _) (hpos y hy.le))
  have hg (n : ℕ) (x : ℝ) : 0 ≤ LoeffenRenaud2010.renewalPower f n x := by
    induction n generalizing x with
    | zero => by_cases h : 0 ≤ x <;> simp [LoeffenRenaud2010.renewalPower,h]
    | succ n ih =>
      by_cases h : 0 ≤ x
      · simpa only [LoeffenRenaud2010.renewalPower,if_pos h] using
          (intervalIntegral.integral_nonneg (f := fun y => LoeffenRenaud2010.renewalPower f n (x-y)*f y)
            h (fun y hy => mul_nonneg (ih (x-y)) (hpos y hy.1)))
      · simp [LoeffenRenaud2010.renewalPower,h]
  have hgInt (n : ℕ) : Integrable (G n) ∧ (∫ x,G n x) = k^n / θ :=
    LoeffenRenaud2010.Bridges.tilted_renewal_power_integral f θ hθ hf n
  have gh (n : ℕ) (x : ℝ) : 0 ≤ G n x := mul_nonneg (Real.exp_nonneg _) (hg n x)
  have hkabs : ‖k‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hk]; exact hsmall
  have hh : Summable (fun n : ℕ => k^n/θ) :=
    (summable_geometric_of_norm_lt_one hkabs).div_const θ
  have hnorm (n : ℕ) : (∫ x, ‖G n x‖) = k^n/θ := by
    calc
      _ = ∫ x, G n x := integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (gh n x))
      _ = _ := (hgInt n).2
  have hsum : Summable (fun n : ℕ => ∫ x, ‖G n x‖) := by simpa only [hnorm] using hh
  have hTi : (∫ x,T x) = (1-k)⁻¹ / θ := by
    have H := integral_tsum_of_summable_integral_norm (fun n => (hgInt n).1) hsum
    have ht (x : ℝ) : ∑' n, G n x = T x := by simp only [T,G,tsum_mul_left]
    rw [show (fun x => ∑' n, G n x) = T from funext ht] at H
    rw [← H]
    calc
      (∑' n, ∫ x, G n x) = (∑' n : ℕ, k^n/θ) := tsum_congr fun n => (hgInt n).2
      _ = _ := by rw [tsum_div_const,tsum_geometric_of_lt_one hk hsmall]
  have hTiPos : 0 < (∫ x,T x) := by rw [hTi]; exact div_pos (inv_pos.mpr (sub_pos.mpr hsmall)) hθ
  have hTInt : Integrable T := by
    by_contra! h
    exact hTiPos.ne' (integral_undef h)
  have hTi' : (∫ x in Ioi (0 : ℝ), T x) = (∫ x,T x) := by
    rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae (ae_of_all _ ?_)
    intro x
    by_cases h : 0 ≤ x
    · simp [Set.indicator_of_mem (mem_Ici.mpr h)]
    · have hng (n : ℕ) : LoeffenRenaud2010.renewalPower f n x = 0 := by
        cases n <;> simp [LoeffenRenaud2010.renewalPower,h]
      simp [T,Set.indicator_of_notMem (show x ∉ Ici 0 from h),hng]
  exact ⟨hTInt.integrableOn,hTi'.trans hTi⟩
