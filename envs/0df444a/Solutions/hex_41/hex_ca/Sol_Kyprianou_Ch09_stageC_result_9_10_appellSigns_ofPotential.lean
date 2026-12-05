-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_appellSigns_ofPotential
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:06:37.206934+00:00
-- url     : https://prove2.me/submissions/154c9098-121a-4245-b1f2-851cd62ab03d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Theorems.hex_6c.hex_e9.Thm_Kyprianou_Ch09_stageC_result_9_10_bernstein_deriv
import Theorems.hex_a0.hex_3c.Thm_Kyprianou_Ch09_stageC_result_9_10_appell_tilted_family
import Theorems.hex_55.hex_a2.Thm_Kyprianou_Ch09_stageC_result_9_10_tilted_evalZero_eq
import Theorems.hex_75.hex_a6.Thm_Kyprianou_Ch09_stageC_result_9_10_tilted_evalZero_tendsto
import Theorems.hex_88.hex_0a.Thm_Kyprianou_Ch09_stageC_result_9_10_appell_integrable_moments
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily μ Y n Q)
    (hBern' : ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
      0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
      (∀ θ : ℝ, 0 ≤ θ →
        (∫ ω, Real.exp (-θ * Y ω) ∂μ) = a0 / κ θ)),
    ∀ j : ℕ, 1 ≤ j → j ≤ n → (Q j).eval 0 ≤ 0 := by
  intro Ω _ μ _ Y n Q hn hY0 hQ hBern'
  obtain ⟨a0, d0, νH, κ, ha0, hd0, hνH0, hνHint, hκrep, hident⟩ := hBern'
  -- (1) strong measurability of Y from L6 at j = 1
  have hInt1 : Integrable (fun ω => (Y ω) ^ 1) μ :=
    Kyprianou.Ch09.stageC_result_9_10_appell_integrable_moments μ Y n Q hQ 1 hn
  have hIntY : Integrable Y μ := by
    have h : (fun ω => (Y ω) ^ 1) = Y := by funext ω; simp
    rwa [h] at hInt1
  have hYsm : AEStronglyMeasurable Y μ := hIntY.aestronglyMeasurable
  -- (2) tilted family from L3
  obtain ⟨β, Qt, hβ0, hβconv, hQform, hApp⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_appell_tilted_family μ Y hY0 hYsm n
  -- L1 derivative formulas
  have hL1 := Kyprianou.Ch09.stageC_result_9_10_bernstein_deriv
    a0 d0 νH κ hνH0 hνHint hκrep
  have hderiv := hL1.2.1
  have hiter := hL1.2.2
  intro j hj1 hjn
  -- (3) sign of β θ j for θ > 0
  have hsignθ : ∀ θ : ℝ, 0 < θ → β θ j ≤ 0 := by
    intro θ hθ
    -- (a) κ θ ≥ a0 and φ θ > 0
    have hint1 : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH := by
      apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hle : -θ * x ≤ 0 := by
        have hprod : 0 ≤ θ * x := mul_nonneg (le_of_lt hθ) (le_of_lt hx0)
        have heq : -θ * x = -(θ * x) := by ring
        rw [heq]
        exact neg_nonpos.mpr hprod
      have hexp : Real.exp (-θ * x) ≤ 1 := Real.exp_le_one_iff.mpr hle
      exact sub_nonneg.mpr hexp
    have hκlb : a0 ≤ κ θ := by
      rw [hκrep θ (le_of_lt hθ)]
      have hdθ : 0 ≤ d0 * θ := mul_nonneg hd0 (le_of_lt hθ)
      linarith
    have hκpos : 0 < κ θ := lt_of_lt_of_le ha0 hκlb
    have hφpos : 0 < ∫ ω, Real.exp (-θ * Y ω) ∂μ := by
      rw [hident θ (le_of_lt hθ)]
      exact div_pos ha0 hκpos
    -- (b) eval of tilted polynomial at 0
    have heval0 : (Qt θ j).eval 0 = β θ j := by
      rw [hQform θ hθ j, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow hi0]
      · simp
    -- (c) L4 identification
    have hL4 : (Qt θ j).eval 0 =
        (∫ ω, Real.exp (-θ * Y ω) ∂μ) * (-1 : ℝ) ^ j * iteratedDeriv j κ θ / a0 :=
      Kyprianou.Ch09.stageC_result_9_10_tilted_evalZero_eq μ Y hY0 hYsm
        a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep hident β Qt hβ0 hβconv hQform θ hθ j
    -- (d) sign of (-1)^j * iteratedDeriv j κ θ
    have hd : (-1 : ℝ) ^ j * iteratedDeriv j κ θ ≤ 0 := by
      by_cases hj_eq : j = 1
      · subst hj_eq
        rw [iteratedDeriv_one, hderiv θ hθ]
        have hint2 : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-θ * x) ∂νH := by
          apply MeasureTheory.integral_nonneg_of_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := hx
          exact mul_nonneg (le_of_lt hx0) (Real.exp_nonneg _)
        rw [pow_one]
        have hnn : 0 ≤ d0 + ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-θ * x) ∂νH :=
          add_nonneg hd0 hint2
        rw [neg_one_mul]
        exact neg_nonpos.mpr hnn
      · have hj2 : 2 ≤ j := by omega
        rw [hiter j hj2 θ hθ]
        have hint3 : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), x ^ j * Real.exp (-θ * x) ∂νH := by
          apply MeasureTheory.integral_nonneg_of_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := hx
          exact mul_nonneg (pow_nonneg (le_of_lt hx0) j) (Real.exp_nonneg _)
        have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
          rw [← pow_add]
          have he : j + (j + 1) = 2 * j + 1 := by ring
          rw [he, pow_succ]
          have hEven : Even (2 * j) := ⟨j, by ring⟩
          rw [hEven.neg_one_pow]
          ring
        have hEq : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ (j + 1) *
            ∫ x in Set.Ioi (0 : ℝ), x ^ j * Real.exp (-θ * x) ∂νH) =
            - ∫ x in Set.Ioi (0 : ℝ), x ^ j * Real.exp (-θ * x) ∂νH := by
          rw [← mul_assoc, hpow, neg_one_mul]
        rw [hEq]
        exact neg_nonpos.mpr hint3
    -- (e) assemble
    have hβeq : β θ j =
        (∫ ω, Real.exp (-θ * Y ω) ∂μ) * ((-1 : ℝ) ^ j * iteratedDeriv j κ θ) / a0 := by
      rw [← heval0, hL4, mul_assoc]
    rw [hβeq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hφpos) hd) (le_of_lt ha0)
  -- (4) transport θ → 0 via L5
  have htend := Kyprianou.Ch09.stageC_result_9_10_tilted_evalZero_tendsto
    μ Y n Q hY0 hQ β hβ0 hβconv j hjn
  exact le_of_tendsto_of_tendsto' htend tendsto_const_nhds
    (fun m => hsignθ (1 / ((m : ℝ) + 1)) (by positivity))
