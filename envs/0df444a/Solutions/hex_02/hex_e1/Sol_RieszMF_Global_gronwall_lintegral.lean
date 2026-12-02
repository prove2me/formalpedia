-- Prove2me | solution 1 for RieszMF.Global.gronwall_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:24:12.049772+00:00
-- url     : https://prove2.me/submissions/8dc764c1-1b7e-4255-8230-67a98dc75b23

import Mathlib

open MeasureTheory Set
open scoped NNReal ENNReal

namespace GR

lemma hasDerivAt_C {c : ℝ → ℝ} (hc : Continuous c) (x : ℝ) :
    HasDerivAt (fun t => ∫ κ in (0:ℝ)..t, c κ) (c x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma C_nonneg {c : ℝ → ℝ} (hc0 : ∀ x, 0 ≤ c x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ κ in (0:ℝ)..t, c κ :=
  intervalIntegral.integral_nonneg ht (fun x _ => hc0 x)

/-- `∫_0^t c(κ) C(κ)^k / k! dκ = C(t)^{k+1}/(k+1)!`. -/
lemma integral_c_pow {c : ℝ → ℝ} (hc : Continuous c) (k : ℕ) (t : ℝ) :
    ∫ κ in (0:ℝ)..t, c κ * ((∫ τ in (0:ℝ)..κ, c τ) ^ k / k.factorial) =
      (∫ τ in (0:ℝ)..t, c τ) ^ (k + 1) / (k + 1).factorial := by
  set C : ℝ → ℝ := fun t => ∫ κ in (0:ℝ)..t, c κ with hCdef
  have hCc : Continuous C := by
    refine continuous_iff_continuousAt.2 (fun x => (hasDerivAt_C hc x).continuousAt)
  have hd : ∀ x, HasDerivAt (fun t => C t ^ (k + 1) / (k + 1).factorial)
      (c x * (C x ^ k / k.factorial)) x := by
    intro x
    have h1 : HasDerivAt (fun t => C t ^ (k + 1)) (↑(k + 1) * C x ^ k * c x) x := by
      have := (hasDerivAt_pow (k + 1) (C x)).comp x (hasDerivAt_C hc x)
      simpa [Function.comp_def] using this
    refine (h1.div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · simp [C]
  · exact (hc.mul ((hCc.pow k).div_const _)).intervalIntegrable _ _

lemma lint_ofReal_eq {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ κ in Icc 0 t, ENNReal.ofReal (f κ) = ENNReal.ofReal (∫ κ in (0:ℝ)..t, f κ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht]
  · exact hf.integrableOn_Icc
  · exact Filter.Eventually.of_forall hf0

theorem gronwall_main (φ : ℝ → ℝ≥0∞) (c : ℝ → ℝ) (α B : ℝ≥0∞) (T : ℝ)
    (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x) (hB : B ≠ ⊤) (hφB : ∀ t ∈ Icc 0 T, φ t ≤ B)
    (h : ∀ t ∈ Icc 0 T, φ t ≤ α + ∫⁻ κ in Icc 0 t, ENNReal.ofReal (c κ) * φ κ) :
    ∀ t ∈ Icc 0 T, φ t ≤ α * ENNReal.ofReal (Real.exp (∫ κ in (0:ℝ)..t, c κ)) := by
  set C : ℝ → ℝ := fun t => ∫ κ in (0:ℝ)..t, c κ with hCdef
  have hCc : Continuous C :=
    continuous_iff_continuousAt.2 (fun x => (hasDerivAt_C hc x).continuousAt)
  set S : ℕ → ℝ → ℝ := fun n t => ∑ k ∈ Finset.range n, C t ^ k / k.factorial with hS
  have hScont : ∀ n, Continuous (S n) := fun n =>
    continuous_finsetSum _ (fun k _ => (hCc.pow k).div_const _)
  -- iteration
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      φ t ≤ α * ENNReal.ofReal (S n t) + B * ENNReal.ofReal (C t ^ n / n.factorial) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp [S]
      exact hφB t ht
    | succ n ih =>
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hle : ∫⁻ κ in Icc 0 t, ENNReal.ofReal (c κ) * φ κ ≤
          ∫⁻ κ in Icc 0 t, (α * ENNReal.ofReal (c κ * S n κ) +
            B * ENNReal.ofReal (c κ * (C κ ^ n / n.factorial))) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro κ hκ
        have hκT : κ ∈ Icc 0 T := ⟨hκ.1, hκ.2.trans ht.2⟩
        calc ENNReal.ofReal (c κ) * φ κ
            ≤ ENNReal.ofReal (c κ) * (α * ENNReal.ofReal (S n κ) +
                B * ENNReal.ofReal (C κ ^ n / n.factorial)) := by gcongr; exact ih κ hκT
          _ = _ := by
            rw [ENNReal.ofReal_mul (hc0 κ), ENNReal.ofReal_mul (hc0 κ)]
            ring
      have hS0 : ∀ κ ∈ Icc 0 t, 0 ≤ S n κ := by
        intro κ hκ
        exact Finset.sum_nonneg (fun k _ => div_nonneg (pow_nonneg (C_nonneg hc0 hκ.1) _)
          (Nat.cast_nonneg _))
      have hmeas1 : Measurable (fun κ => ENNReal.ofReal (c κ * S n κ)) :=
        ENNReal.measurable_ofReal.comp (hc.mul (hScont n)).measurable
      have hmeas2 : Measurable (fun κ => ENNReal.ofReal (c κ * (C κ ^ n / n.factorial))) :=
        ENNReal.measurable_ofReal.comp (hc.mul ((hCc.pow n).div_const _)).measurable
      rw [lintegral_add_left (hmeas1.const_mul _), lintegral_const_mul _ hmeas1,
        lintegral_const_mul B hmeas2] at hle
      -- compute the two integrals
      have e1 : ∫⁻ κ in Icc 0 t, ENNReal.ofReal (c κ * S n κ) =
          ENNReal.ofReal (∑ k ∈ Finset.range n, C t ^ (k + 1) / (k + 1).factorial) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0]
          congr 1
          simp only [S, Finset.mul_sum]
          rw [intervalIntegral.integral_finsetSum]
          · exact Finset.sum_congr rfl (fun k _ => integral_c_pow hc k t)
          · intro k _
            exact (hc.mul ((hCc.pow k).div_const _)).intervalIntegrable _ _
        · exact (hc.mul (hScont n)).integrableOn_Icc
        · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall (fun κ hκ => mul_nonneg (hc0 κ) (hS0 κ hκ))
      have e2 : ∫⁻ κ in Icc 0 t, ENNReal.ofReal (c κ * (C κ ^ n / n.factorial)) =
          ENNReal.ofReal (C t ^ (n + 1) / (n + 1).factorial) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0]
          rw [integral_c_pow hc n t]
        · exact (hc.mul ((hCc.pow n).div_const _)).integrableOn_Icc
        · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall (fun κ hκ => mul_nonneg (hc0 κ)
            (div_nonneg (pow_nonneg (C_nonneg hc0 hκ.1) _) (Nat.cast_nonneg _)))
      rw [e1, e2] at hle
      have hsum : S (n + 1) t = 1 + ∑ k ∈ Finset.range n, C t ^ (k + 1) / (k + 1).factorial := by
        simp only [S]
        rw [Finset.sum_range_succ', add_comm]
        simp
      have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, C t ^ (k + 1) / (k + 1).factorial :=
        Finset.sum_nonneg (fun k _ => div_nonneg (pow_nonneg (C_nonneg hc0 ht0) _)
          (Nat.cast_nonneg _))
      calc φ t ≤ α + ∫⁻ κ in Icc 0 t, ENNReal.ofReal (c κ) * φ κ := h t ht
        _ ≤ α + (α * ENNReal.ofReal (∑ k ∈ Finset.range n, C t ^ (k + 1) / (k + 1).factorial) +
              B * ENNReal.ofReal (C t ^ (n + 1) / (n + 1).factorial)) := by gcongr
        _ = α * ENNReal.ofReal (S (n + 1) t) +
              B * ENNReal.ofReal (C t ^ (n + 1) / (n + 1).factorial) := by
          rw [hsum, ENNReal.ofReal_add zero_le_one hsum0, ENNReal.ofReal_one]
          ring
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have hC0 : 0 ≤ C t := C_nonneg hc0 ht0
  have key2 : ∀ n : ℕ, φ t ≤ α * ENNReal.ofReal (Real.exp (C t)) +
      B * ENNReal.ofReal (C t ^ n / n.factorial) := by
    intro n
    refine (key n t ht).trans ?_
    gcongr
    exact Real.sum_le_exp_of_nonneg hC0 n
  have hlim : Filter.Tendsto (fun n : ℕ => α * ENNReal.ofReal (Real.exp (C t)) +
      B * ENNReal.ofReal (C t ^ n / n.factorial)) Filter.atTop
      (nhds (α * ENNReal.ofReal (Real.exp (C t)) + B * ENNReal.ofReal 0)) := by
    refine tendsto_const_nhds.add ?_
    exact ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_ofReal (FloorSemiring.tendsto_pow_div_factorial_atTop (C t)))
        (Or.inr hB)
  rw [ENNReal.ofReal_zero, mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key2

end GR

open GR in
theorem solution :
    ∀ (φ : ℝ → ℝ≥0∞) (c : ℝ → ℝ) (α B : ℝ≥0∞) (T : ℝ),
      Continuous c → (∀ x, 0 ≤ c x) → B ≠ ⊤ → (∀ t ∈ Icc 0 T, φ t ≤ B) →
      (∀ t ∈ Icc 0 T, φ t ≤ α + ∫⁻ κ in Icc 0 t, ENNReal.ofReal (c κ) * φ κ) →
      ∀ t ∈ Icc 0 T, φ t ≤ α * ENNReal.ofReal (Real.exp (∫ κ in (0 : ℝ)..t, c κ)) := by
  intro φ c α B T hc hc0 hB hφB h
  exact GR.gronwall_main φ c α B T hc hc0 hB hφB h
