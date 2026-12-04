-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_cmDensity_laplaceFromSurvival
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:33:55.363771+00:00
-- url     : https://prove2.me/submissions/bfd38cfa-b3de-437f-ab85-7760ac79f636

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_c8.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
    (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
    (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
      (Kyprianou.Ch09.B1.expMaximum X e) n Q)
    (hFact : ∃ b variance : ℝ, (0 ≤ variance ∧
      ∀ θ : ℝ,
        Integrable (fun y : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1 - Complex.I * (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) jumpMeasure ∧
        ∀ t : ℝ≥0,
          (∫ ω, Complex.exp (Complex.I * (θ : ℂ) * (X t ω : ℂ)) ∂P) =
          Complex.exp ((t : ℝ) * (Complex.I * (b : ℂ) * (θ : ℂ) -
            (variance : ℂ) * (θ : ℂ) ^ 2 / 2 +
            ∫ y, (fun y : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1 - Complex.I * (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) y ∂jumpMeasure))) ∧
      ∃ φp φm : ℝ → ℂ, (∀ θ : ℝ, 0 ≤ θ →
        (∫ pair, Complex.exp (-(θ : ℂ) * (Kyprianou.Ch09.B1.expMaximum X e pair : ℂ)) ∂(P.prod ν)) = φp θ ∧
        (∫ pair, Complex.exp (-(θ : ℂ) * ((X (WithTop.untopD 0 (e pair.2)) pair.1 - Kyprianou.Ch09.B1.expMaximum X e pair : ℝ) : ℂ)) ∂(P.prod ν)) = φm θ ∧
        φp θ * φm θ = (q : ℂ) / ((q : ℂ) - (-(b : ℂ) * (θ : ℂ) + (variance : ℂ) * (θ : ℂ) ^ 2 / 2 +
          ∫ y, (Complex.exp (-(θ : ℂ) * (y : ℂ)) - 1 + (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) ∂jumpMeasure))))
    (hSurv : ∃ a : ℝ, ∃ rho0 : Measure ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      rho0 (Set.Ici 0) ≤ 1 ∧ rho0 (Set.Iic 0) = 0 ∧
      a + (rho0 (Set.Ioi 0)).toReal = 1 ∧
      (∀ y : ℝ, 0 < y → ((P.prod ν) {pair : Ω × E | y < Kyprianou.Ch09.B1.expMaximum X e pair}).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0)),
    ∃ a : ℝ, ∃ rho0 : Measure ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      rho0 (Set.Ici 0) ≤ 1 ∧ rho0 (Set.Iic 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) =
        a + ∫ t in Set.Ioi (0 : ℝ), (1 + θ * t)⁻¹ ∂rho0) ∧
      (∀ y : ℝ, 0 < y → ((P.prod ν) {pair : Ω × E | y < Kyprianou.Ch09.B1.expMaximum X e pair}).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ hFact hSurv
  obtain ⟨a, rho0, ha0, ha1, hmass, hIic, hsum1, hsurv⟩ := hSurv
  set Y := Kyprianou.Ch09.B1.expMaximum X e with hYdef
  set μ := P.prod ν with hμdef
  haveI : IsProbabilityMeasure μ := by rw [hμdef]; infer_instance
  obtain ⟨hY, hnn, -, -⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  have hρfin : rho0 (Set.Ioi (0 : ℝ)) ≤ 1 :=
    le_trans (measure_mono Set.Ioi_subset_Ici_self) hmass
  haveI : IsFiniteMeasure (rho0.restrict (Set.Ioi (0 : ℝ))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt hρfin ENNReal.one_lt_top⟩
  have hLap : ∀ θ : ℝ, 0 ≤ θ →
      (∫ pair, Real.exp (-θ * Y pair) ∂μ) =
        a + ∫ t in Set.Ioi (0 : ℝ), (1 + θ * t)⁻¹ ∂rho0 := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ with rfl | hθpos
    · have e1 : (∫ pair, Real.exp (-(0 : ℝ) * Y pair) ∂μ) = 1 := by simp
      have e2 : (∫ t in Set.Ioi (0 : ℝ), (1 + (0 : ℝ) * t)⁻¹ ∂rho0)
          = (rho0 (Set.Ioi (0 : ℝ))).toReal := by
        rw [show (fun t : ℝ => (1 + (0 : ℝ) * t)⁻¹) = fun _ => (1 : ℝ) by
          funext t; simp]
        simp [setIntegral_const, Measure.real]
      rw [e1, e2]
      linarith [hsum1]
    · -- θ > 0: layer cake with g y = θ * exp (-θ * y), Φ z = 1 - exp (-θ * z).
      have hgcont : Continuous (fun y : ℝ => θ * Real.exp (-θ * y)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hIntval : ∀ z : ℝ, ∫ t in (0 : ℝ)..z, θ * Real.exp (-θ * t)
          = 1 - Real.exp (-θ * z) := by
        intro z
        have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.exp (-θ * s))
            (-(Real.exp (-θ * t) * -θ)) t := by
          intro t
          have h1 : HasDerivAt (fun s : ℝ => -θ * s) (-θ) t := by
            simpa using (hasDerivAt_id t).const_mul (-θ)
          exact ((Real.hasDerivAt_exp (-θ * t)).comp t h1).neg
        have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ => -Real.exp (-θ * s)) t :=
          fun t => (hder t).differentiableAt
        have hderivEq : deriv (fun s : ℝ => -Real.exp (-θ * s))
            = fun t => θ * Real.exp (-θ * t) := by
          funext t
          rw [(hder t).deriv]
          ring
        rw [← hderivEq, intervalIntegral.integral_deriv_eq_sub (fun t _ => hdiff t)
          (by rw [hderivEq]; exact hgcont.intervalIntegrable _ _)]
        show -Real.exp (-θ * z) - -Real.exp (-θ * (0 : ℝ)) = 1 - Real.exp (-θ * z)
        simp only [mul_zero, Real.exp_zero]
        ring
      have hA : ∫⁻ pair, ENNReal.ofReal (1 - Real.exp (-θ * Y pair)) ∂μ
          = ∫⁻ y in Set.Ioi 0, μ {pair | y < Y pair} *
              ENNReal.ofReal (θ * Real.exp (-θ * y)) := by
        have h := lintegral_comp_eq_lintegral_meas_lt_mul μ hnn hY
          (g := fun y => θ * Real.exp (-θ * y))
          (fun t _ => hgcont.intervalIntegrable 0 t)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            exact mul_nonneg hθpos.le (Real.exp_nonneg _))
        rw [← h]
        refine lintegral_congr (fun pair => ?_)
        congr 1
        exact (hIntval (Y pair)).symm
      have hB : ∀ y : ℝ, 0 < y →
          μ {pair | y < Y pair} * ENNReal.ofReal (θ * Real.exp (-θ * y))
          = ∫⁻ t in Set.Ioi 0,
              ENNReal.ofReal (Real.exp (-y / t) * (θ * Real.exp (-θ * y))) ∂rho0 := by
        intro y hy
        have hcont : ContinuousOn (fun t => Real.exp (-y / t)) (Set.Ioi (0 : ℝ)) := by
          apply Real.continuous_exp.continuousOn.comp _ (Set.mapsTo_univ _ _)
          exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt ht)
        have hIntExp : Integrable (fun t => Real.exp (-y / t))
            (rho0.restrict (Set.Ioi (0 : ℝ))) := by
          apply Integrable.of_bound
            ((hcont.aemeasurable measurableSet_Ioi).aestronglyMeasurable) 1
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) ht.le)
        have h1 : μ {pair | y < Y pair}
            = ENNReal.ofReal (∫ t in Set.Ioi 0, Real.exp (-y / t) ∂rho0) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hsurv y hy]
        have hInt2 : Integrable (fun t => Real.exp (-y / t) * (θ * Real.exp (-θ * y)))
            (rho0.restrict (Set.Ioi (0 : ℝ))) := hIntExp.mul_const _
        calc μ {pair | y < Y pair} * ENNReal.ofReal (θ * Real.exp (-θ * y))
            = ENNReal.ofReal ((∫ t in Set.Ioi 0, Real.exp (-y / t) ∂rho0)
                * (θ * Real.exp (-θ * y))) := by
              rw [h1, ← ENNReal.ofReal_mul (integral_nonneg_of_ae
                (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
                  exact Real.exp_nonneg _))]
          _ = ENNReal.ofReal (∫ t in Set.Ioi 0,
                Real.exp (-y / t) * (θ * Real.exp (-θ * y)) ∂rho0) := by
              rw [integral_mul_const]
          _ = ∫⁻ t in Set.Ioi 0,
                ENNReal.ofReal (Real.exp (-y / t) * (θ * Real.exp (-θ * y))) ∂rho0 := by
              rw [ofReal_integral_eq_lintegral_ofReal hInt2
                (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
                  exact mul_nonneg (Real.exp_nonneg _)
                    (mul_nonneg hθpos.le (Real.exp_nonneg _)))]
      have hC : ∫⁻ y in Set.Ioi 0, ∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-y / t) * (θ * Real.exp (-θ * y))) ∂rho0
          = ∫⁻ t in Set.Ioi 0, ∫⁻ y in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-y / t) * (θ * Real.exp (-θ * y))) ∂volume
            ∂rho0 := by
        have hmeas : AEMeasurable
            (Function.uncurry fun y t =>
              ENNReal.ofReal (Real.exp (-y / t) * (θ * Real.exp (-θ * y))))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod
              (rho0.restrict (Set.Ioi (0 : ℝ)))) := by
          apply Measurable.aemeasurable
          exact ENNReal.measurable_ofReal.comp
            ((Real.measurable_exp.comp (measurable_fst.neg.div measurable_snd)).mul
              (measurable_const.mul
                (Real.measurable_exp.comp (measurable_const.mul measurable_fst))))
        exact lintegral_lintegral_swap hmeas
      have hD : ∀ t : ℝ, 0 < t →
          ∫⁻ y in Set.Ioi 0,
            ENNReal.ofReal (Real.exp (-y / t) * (θ * Real.exp (-θ * y))) ∂volume
          = ENNReal.ofReal (θ * t / (1 + θ * t)) := by
        intro t ht
        have hfun : (fun y : ℝ => Real.exp (-y / t) * (θ * Real.exp (-θ * y)))
            = fun y => θ * Real.exp ((-(θ + 1 / t)) * y) := by
          funext y
          have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
          have e : (-(θ + 1 / t)) * y = -y / t + (-θ * y) := by
            field_simp
            ring
          rw [e, Real.exp_add]
          ring
        have hIntY : IntegrableOn
            (fun y => Real.exp (-y / t) * (θ * Real.exp (-θ * y)))
            (Set.Ioi 0) volume := by
          rw [hfun]
          exact (integrableOn_exp_mul_Ioi
            (show (-(θ + 1 / t)) < 0 by
              have : (0:ℝ) < θ + 1 / t := by positivity
              linarith) 0).const_mul θ
        have hval : (∫ y in Set.Ioi (0 : ℝ),
              Real.exp (-y / t) * (θ * Real.exp (-θ * y)))
            = θ * t / (1 + θ * t) := by
          rw [hfun, integral_const_mul,
            integral_exp_mul_Ioi (show (-(θ + 1 / t)) < 0 by
              have : (0:ℝ) < θ + 1 / t := by positivity
              linarith) 0]
          simp only [mul_zero, Real.exp_zero]
          have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
          have hpos : (0:ℝ) < θ + 1 / t := by positivity
          have hinv : (θ + 1 / t)⁻¹ = t / (1 + θ * t) := by
            rw [eq_div_iff (by
              have hnn' : (0:ℝ) ≤ θ * t := mul_nonneg hθpos.le ht.le
              exact ne_of_gt (by linarith))]
            field_simp
            ring
          rw [show -1 / (-(θ + 1 / t)) = (θ + 1 / t)⁻¹ by
            rw [neg_div_neg_eq, one_div], hinv, mul_div_assoc]
        rw [← ofReal_integral_eq_lintegral_ofReal hIntY
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
            exact mul_nonneg (Real.exp_nonneg _)
              (mul_nonneg hθpos.le (Real.exp_nonneg _))), hval]
      have hE : ∫⁻ pair, ENNReal.ofReal (1 - Real.exp (-θ * Y pair)) ∂μ
          = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (θ * t / (1 + θ * t)) ∂rho0 := by
        rw [hA]
        calc ∫⁻ y in Set.Ioi 0, μ {pair | y < Y pair} *
                ENNReal.ofReal (θ * Real.exp (-θ * y)) ∂volume
            = ∫⁻ y in Set.Ioi 0, ∫⁻ t in Set.Ioi 0,
                ENNReal.ofReal (Real.exp (-y / t) * (θ * Real.exp (-θ * y))) ∂rho0
                ∂volume := by
              apply lintegral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
              exact hB y hy
          _ = ∫⁻ t in Set.Ioi 0, ∫⁻ y in Set.Ioi 0,
                ENNReal.ofReal (Real.exp (-y / t) * (θ * Real.exp (-θ * y))) ∂volume
                ∂rho0 := hC
          _ = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (θ * t / (1 + θ * t)) ∂rho0 := by
              apply lintegral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact hD t ht
      -- Convert to Bochner integrals and finish.
      have hsm : AEStronglyMeasurable (fun pair => Real.exp (-θ * Y pair)) μ :=
        Real.continuous_exp.comp_aestronglyMeasurable
          ((hY.const_mul _).aestronglyMeasurable)
      have hIntExpY : Integrable (fun pair => Real.exp (-θ * Y pair)) μ := by
        apply Integrable.of_bound hsm 1
        filter_upwards [hnn] with pair hp
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hp, hθpos.le])
      have h1sub : (∫ pair, (1 - Real.exp (-θ * Y pair)) ∂μ)
          = (∫⁻ pair, ENNReal.ofReal (1 - Real.exp (-θ * Y pair)) ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (by
            filter_upwards [hnn] with pair hp
            exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hp, hθpos.le])))
          (aestronglyMeasurable_const.sub hsm)
      have hcontR : ContinuousOn (fun t : ℝ => θ * t / (1 + θ * t)) (Set.Ioi (0 : ℝ)) := by
        apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        intro t ht
        have hnn' : (0:ℝ) ≤ θ * t := mul_nonneg hθpos.le ht.le
        show (1 : ℝ) + θ * t ≠ 0
        linarith
      have hRHS : (∫ t in Set.Ioi (0 : ℝ), (θ * t / (1 + θ * t)) ∂rho0)
          = (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (θ * t / (1 + θ * t)) ∂rho0).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact div_nonneg (mul_nonneg hθpos.le ht.le)
              (by linarith [mul_nonneg hθpos.le ht.le]))
          (hcontR.aestronglyMeasurable measurableSet_Ioi)
      have key : 1 - (∫ pair, Real.exp (-θ * Y pair) ∂μ)
          = ∫ t in Set.Ioi (0 : ℝ), (θ * t / (1 + θ * t)) ∂rho0 := by
        have h1int : (∫ pair, (1 : ℝ) ∂μ) = 1 := by simp [integral_const]
        have hsub : (∫ pair, (1 - Real.exp (-θ * Y pair)) ∂μ)
            = 1 - ∫ pair, Real.exp (-θ * Y pair) ∂μ := by
          rw [integral_sub (integrable_const (1 : ℝ)) hIntExpY, h1int]
        rw [← hsub, h1sub, hE, ← hRHS]
      have hIntInv : IntegrableOn (fun t : ℝ => (1 + θ * t)⁻¹) (Set.Ioi (0 : ℝ)) rho0 := by
        have hcontI : ContinuousOn (fun t : ℝ => (1 + θ * t)⁻¹) (Set.Ioi (0 : ℝ)) :=
          (continuousOn_const.add
            (continuousOn_const.mul continuousOn_id)).inv₀
            (fun t ht => ne_of_gt (by
              have hnn' : (0:ℝ) ≤ θ * t := mul_nonneg hθpos.le ht.le
              show (0:ℝ) < 1 + θ * t
              linarith))
        apply Integrable.of_bound (hcontI.aestronglyMeasurable measurableSet_Ioi) 1
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg
          (inv_nonneg.mpr (by linarith [mul_nonneg hθpos.le ht.le] : (0:ℝ) ≤ 1 + θ * t))]
        exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg hθpos.le ht.le])
      have hsplit : ∫ t in Set.Ioi (0 : ℝ), (θ * t / (1 + θ * t)) ∂rho0
          = (rho0 (Set.Ioi (0 : ℝ))).toReal
            - ∫ t in Set.Ioi (0 : ℝ), (1 + θ * t)⁻¹ ∂rho0 := by
        have hcong : ∫ t in Set.Ioi (0 : ℝ), (θ * t / (1 + θ * t)) ∂rho0
            = ∫ t in Set.Ioi (0 : ℝ), (1 - (1 + θ * t)⁻¹) ∂rho0 := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have h1 : (1 : ℝ) + θ * t ≠ 0 := by
            have hnn' : (0:ℝ) ≤ θ * t := mul_nonneg hθpos.le ht.le
            linarith
          field_simp
          ring
        have hInt1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) rho0 :=
          integrableOn_const (C := (1 : ℝ)) (ne_of_lt (hρfin.trans_lt ENNReal.one_lt_top))
        rw [hcong, integral_sub hInt1 hIntInv, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def]
      -- ∫ exp = 1 - ∫ θt/(1+θt) = a + ∫ (1+θt)⁻¹
      linarith [key, hsplit, hsum1]
  exact ⟨a, rho0, ha0, ha1, hmass, hIic, hLap, hsurv⟩
