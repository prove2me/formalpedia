-- Prove2me | solution 1 for GenEmpLik.Coverage.Supplement.theorem_10_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:39.794342+00:00
-- url     : https://prove2.me/submissions/aaca0575-2ec8-4cef-a442-e9d7ec59efb3

import Mathlib
import Definitions.hex_ac.hex_70.Def_GenEmpLik_Coverage_AssumptionA
import Definitions.hex_05.hex_d7.Def_GenEmpLik_Coverage_Supplement_DonskerClass
import Definitions.hex_80.hex_ed.Def_GenEmpLik_Coverage_Supplement_Hadamard
import Definitions.hex_a0.hex_d5.Def_GenEmpLik_Coverage_Supplement_influenceFunction
import Definitions.hex_76.hex_5c.Def_GenEmpLik_Coverage_Supplement_coverageCounterexample

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open GenEmpLik
open GenEmpLik.Coverage
open GenEmpLik.Coverage.Supplement

/-- Counterexample to Theorem 10 as printed, p. 23. Every source hypothesis
is satisfied on the full probability domain of a three-atom population.
At radius rho=1 the zero fibre fixes two independent moments, so coverage
has the chi-square_2 limit, strictly below the claimed chi-square_1 limit. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → Fin 3)
    (hξmeas : ∀ i, Measurable (ξ i)) (hξindep : iIndepFun ξ μ)
    (hξlaw : ∀ i, μ.map (ξ i) = counterexampleLaw) :
    GenEmpLik.Coverage.AssumptionA counterexampleGenerator ∧
    (∃ Γ : Measure (ProcessSpace (Fin 2)),
      IsDonskerWith μ counterexampleLaw ξ counterexampleClass Γ ∧
      Γ (signedDomain counterexampleClass)ᶜ = 0) ∧
    (Measurable (fun _ : Fin 3 => (1 : ℝ)) ∧
      Integrable (fun _ : Fin 3 => (1 : ℝ) ^ 2) counterexampleLaw ∧
      ∀ i j, |counterexampleClass i j| ≤ 1) ∧
    HadamardAt (signedDomain counterexampleClass) (probabilityDomain counterexampleClass)
      (signedDomain counterexampleClass) counterexampleFunctional
      (measureProcess counterexampleClass counterexampleLaw) counterexampleDerivative ∧
    IsInfluence counterexampleClass counterexampleLaw counterexampleDerivative
      (counterexampleClass 0) ∧
    0 < variance (counterexampleClass 0) counterexampleLaw ∧
    Tendsto (fun n : ℕ => μ {ω |
      counterexampleFunctional (measureProcess counterexampleClass counterexampleLaw) ∈
        functionalImage counterexampleClass counterexampleFunctional counterexampleGenerator 1
          (fun i : Fin n => ξ i ω)}) atTop
      (𝓝 (ENNReal.ofReal (1 - Real.exp (-(1 : ℝ) / 2)))) ∧
    ENNReal.ofReal (1 - Real.exp (-(1 : ℝ) / 2)) <
      (gaussianReal 0 1) {x : ℝ | x ^ 2 ≤ 1} := by
        have pA : GenEmpLik.Coverage.AssumptionA counterexampleGenerator := by
          refine ⟨⟨fun t => EReal.coe_ne_bot _, fun t _ => EReal.coe_ne_top _, ?_, ?_⟩, ?_, 1/2, 2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
          · simp [counterexampleGenerator]
          · intro t u θ ht hu h0 h1
            simp only [counterexampleGenerator]
            rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
            have hk := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (t - u))
            linear_combination hk
          · have hc : Continuous counterexampleGenerator := by
              unfold counterexampleGenerator
              exact continuous_coe_real_ereal.comp (by fun_prop)
            exact hc.lowerSemicontinuous.lowerSemicontinuousOn _
          · simp only [counterexampleGenerator, EReal.toReal_coe]
            fun_prop
          · simp only [counterexampleGenerator, EReal.toReal_coe]
            have : HasDerivAt (fun t : ℝ => (t-1)^2) (2 * (1-1)) 1 := by
              convert! ((hasDerivAt_id (1:ℝ)).sub_const 1).pow 2 using 1
              norm_num
            rw [this.deriv]; norm_num
          · simp only [counterexampleGenerator, EReal.toReal_coe]
            rw [iteratedDeriv_succ, iteratedDeriv_one]
            have : deriv (fun t : ℝ => (t-1)^2) = fun t => 2 * (t-1) := by
              ext t
              have : HasDerivAt (fun t : ℝ => (t-1)^2) (2 * (t-1)) t := by
                convert! ((hasDerivAt_id t).sub_const 1).pow 2 using 1
                norm_num
              exact this.deriv
            rw [this]
            have : HasDerivAt (fun t : ℝ => 2 * (t-1)) 2 (1:ℝ) := by
              simpa using ((hasDerivAt_id (1:ℝ)).sub_const 1).const_mul 2
            exact this.deriv
        have pint : ∀ g : Fin 3 → ℝ, ∫ z, g z ∂counterexampleLaw = (g 0 + g 1 + g 2) / 3 := by
          intro g
          unfold counterexampleLaw
          rw [PMF.integral_eq_sum]
          simp [Fin.sum_univ_three]
          ring
        have pprob : IsProbabilityMeasure counterexampleLaw := by
          unfold counterexampleLaw; infer_instance
        have pbd : ∀ i j, |counterexampleClass i j| ≤ 1 := by
          intro i j
          fin_cases i <;> fin_cases j <;> norm_num [counterexampleClass]
        have hm : measureProcess counterexampleClass counterexampleLaw 0 = 0 ∧ measureProcess counterexampleClass counterexampleLaw 1 = 2/3 := by
          clear * - pint
          have h : ∀ i, measureProcess counterexampleClass counterexampleLaw i = ∫ z, counterexampleClass i z ∂counterexampleLaw := by
            intro i
            simp only [measureProcess, toProcess]
            rw [dif_pos (Memℓp.all _)]
          rw [h, h, pint, pint]
          norm_num [counterexampleClass]
        have hsig : signedDomain counterexampleClass = Set.univ := by
          clear * - μ
          ext v
          simp only [Set.mem_univ, iff_true]
          have hsing : ∀ c : ℝ, ENNReal.ofReal c = 0 ∨ ENNReal.ofReal (-c) = 0 := by
            intro c
            rcases le_total c 0 with h | h
            · left; exact ENNReal.ofReal_of_nonpos h
            · right; exact ENNReal.ofReal_of_nonpos (by linarith)
          set c := (v 0 + v 1) / 2 with hc
          set d := (v 1 - v 0) / 2 with hd
          let P : Measure (Fin 3) := ENNReal.ofReal c • Measure.dirac 2 + ENNReal.ofReal d • Measure.dirac 0
          let N : Measure (Fin 3) := ENNReal.ofReal (-c) • Measure.dirac 2 + ENNReal.ofReal (-d) • Measure.dirac 0
          have hf1 : ∀ (a : ℝ) (y : Fin 3), IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac y) := fun a y =>
            Measure.smul_finite _ ENNReal.ofReal_ne_top
          have hf2 : ∀ (a b : ℝ), IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (2 : Fin 3) + ENNReal.ofReal b • Measure.dirac (0 : Fin 3)) := fun a b => by
            have := hf1 a 2
            have := hf1 b 0
            infer_instance
          have hPf : IsFiniteMeasure P := hf2 c d
          have hNf : IsFiniteMeasure N := hf2 (-c) (-d)
          have h20 : (Measure.dirac (2 : Fin 3)) ⟂ₘ (Measure.dirac (0 : Fin 3)) := by
            refine ⟨{0}, MeasurableSet.singleton _, ?_, ?_⟩ <;> simp
          have hPN : P ⟂ₘ N := by
            refine Measure.MutuallySingular.add_left ?_ ?_
            · refine Measure.MutuallySingular.add_right ?_ ?_
              · rcases hsing c with h | h <;> rw [h, zero_smul]
                · exact Measure.MutuallySingular.zero_left
                · exact Measure.MutuallySingular.zero_right
              · exact ((h20.smul _).symm.smul _).symm
            · refine Measure.MutuallySingular.add_right ?_ ?_
              · exact ((h20.symm.smul _).symm.smul _).symm
              · rcases hsing d with h | h <;> rw [h, zero_smul]
                · exact Measure.MutuallySingular.zero_left
                · exact Measure.MutuallySingular.zero_right
          let J : JordanDecomposition (Fin 3) := { posPart := P, negPart := N, mutuallySingular := hPN }
          refine ⟨J.toSignedMeasure, fun i => ?_⟩
          rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]
          refine ⟨Integrable.of_finite, Integrable.of_finite, ?_⟩
          have hi : ∀ a b : ℝ, ∫ z, counterexampleClass i z ∂(ENNReal.ofReal a • Measure.dirac (2 : Fin 3) + ENNReal.ofReal b • Measure.dirac (0: Fin 3)) = max a 0 * counterexampleClass i 2 + max b 0 * counterexampleClass i 0 := by
            intro a b
            have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (2 : Fin 3)) := hf1 a 2
            have : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac (0 : Fin 3)) := hf1 b 0
            rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
            simp [ENNReal.toReal_ofReal']
          change v i = (∫ z, counterexampleClass i z ∂P) - ∫ z, counterexampleClass i z ∂N
          rw [hi, hi]
          have hm : ∀ x : ℝ, max x 0 - max (-x) 0 = x := by
            intro x; rcases le_total x 0 with h | h
            · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
            · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
          have e1 := hm c
          have e2 := hm d
          fin_cases i
          · norm_num [counterexampleClass]
            change v 0 = _
            have : v 0 = c - d := by rw [hc, hd]; ring
            rw [this]
            linarith only [e1, e2]
          · norm_num [counterexampleClass]
            change v 1 = _
            have : v 1 = c + d := by rw [hc, hd]; ring
            rw [this]
            linarith only [e1, e2]
        have pHad : HadamardAt (signedDomain counterexampleClass) (probabilityDomain counterexampleClass)
                (signedDomain counterexampleClass) counterexampleFunctional
                (measureProcess counterexampleClass counterexampleLaw) counterexampleDerivative := by
          clear * - hsig pprob hm
          have hcont : ∀ i, Continuous (fun v : ProcessSpace (Fin 2) => v i) := fun i => 
            (lp.evalCLM ℝ (fun _ : Fin 2 => ℝ) ⊤ i).continuous
          refine ⟨⟨counterexampleLaw, pprob, fun i => ⟨Integrable.of_finite, ?_⟩⟩, subset_rfl, by simp [counterexampleDerivative], fun v _ w _ => by simp [counterexampleDerivative], fun a v _ => by simp [counterexampleDerivative], (hcont 0).continuousOn, ?_⟩
          · simp only [measureProcess, toProcess]
            rw [dif_pos (Memℓp.all _)]
          intro v _ t w ht ht0 _ hw _
          have h0 : Tendsto (fun n => w n 0) atTop (𝓝 (v 0)) := ((hcont 0).tendsto v).comp hw
          have h1 : Tendsto (fun n => w n 1) atTop (𝓝 (v 1)) := ((hcont 1).tendsto v).comp hw
          have hT : ∀ n, (counterexampleFunctional (measureProcess counterexampleClass counterexampleLaw + t n • w n) - counterexampleFunctional (measureProcess counterexampleClass counterexampleLaw)) / t n = w n 0 + (if w n 0 = 0 then t n * (w n 1)^2 else 0) := by
            intro n
            have := ht n
            simp only [counterexampleFunctional, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, hm.1, hm.2, smul_eq_mul]
            by_cases h : w n 0 = 0
            · simp [h]; field_simp
            · simp [h, this]
          simp_rw [hT]
          have h2 : Tendsto (fun n => if w n 0 = 0 then t n * (w n 1)^2 else 0) atTop (𝓝 0) := by
            refine squeeze_zero_norm (a := fun n => |t n| * (w n 1)^2) ?_ ?_
            · intro n
              split_ifs
              · simp [abs_mul]
              · simp; positivity
            · simpa using (ht0.abs).mul (h1.pow 2)
          simpa [counterexampleDerivative] using h0.add h2
        have pInf : IsInfluence counterexampleClass counterexampleLaw counterexampleDerivative
                (counterexampleClass 0) := by
          clear * - pint
          have h : ∀ Q : Measure (Fin 3), ∀ i, measureProcess counterexampleClass Q i = ∫ z, counterexampleClass i z ∂Q := by
            intro Q i
            simp only [measureProcess, toProcess]
            rw [dif_pos (Memℓp.all _)]
          have h0 : ∫ z, counterexampleClass 0 z ∂counterexampleLaw = 0 := by
            rw [pint]; norm_num [counterexampleClass]
          haveI : IsProbabilityMeasure counterexampleLaw := by unfold counterexampleLaw; infer_instance
          refine ⟨measurable_of_finite _, Integrable.of_finite, h0, fun Q hQ _ _ => ⟨Integrable.of_finite, ?_⟩⟩
          simp only [counterexampleDerivative, lp.coeFn_sub, Pi.sub_apply, h, h0, sub_zero]
        have pVar : 0 < variance (counterexampleClass 0) counterexampleLaw := by
          clear * - pint
          have h0 : ∫ z, counterexampleClass 0 z ∂counterexampleLaw = 0 := by
            rw [pint]; norm_num [counterexampleClass]
          rw [variance_eq_integral (measurable_of_finite _).aemeasurable, h0, pint]
          norm_num [counterexampleClass]
        have pGauss : ENNReal.ofReal (1 - Real.exp (-(1 : ℝ) / 2)) <
                (gaussianReal 0 1) {x : ℝ | x ^ 2 ≤ 1} := by
          clear * - μ
          have hs : {x : ℝ | x ^ 2 ≤ 1} = Set.Icc (-1) 1 := by
            ext x
            exact (sq_le_one_iff_abs_le_one x).trans abs_le
          rw [hs, gaussianReal_apply_eq_integral _ one_ne_zero]
          set c := (√(2 * Real.pi))⁻¹ * Real.exp (-1/2) with hc
          have hpi := Real.pi_pos
          have hpi' := Real.pi_lt_d2
          have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          have e0 : 0 < Real.exp (-1/2 : ℝ) := Real.exp_pos _
          have e1 : Real.exp (-1/2 : ℝ) * Real.exp (1/2) = 1 := by rw [← Real.exp_add]; norm_num
          have e2 : Real.exp (1/2 : ℝ) * Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have e3 : Real.exp (1/2 : ℝ) < 1.7 := by
            refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
            rw [sq, e2]
            exact hexp.trans (by norm_num)
          have s1 : √(2 * Real.pi) < 2.6 := by
            rw [Real.sqrt_lt' (by norm_num)]
            linarith only [hpi']
          have s0 : 0 < √(2 * Real.pi) := by positivity
          have s2 : 0.35 < (√(2 * Real.pi))⁻¹ := by
            rw [lt_inv_comm₀ (by norm_num) s0]; refine s1.trans (by norm_num)
          have hlow : 2 * c ≤ ∫ x in Set.Icc (-1:ℝ) 1, gaussianPDFReal 0 1 x := by
            have : ∫ x in Set.Icc (-1:ℝ) 1, c = 2 * c := by
              simp; ring_nf; simp
            rw [← this]
            refine setIntegral_mono_on (by simp) (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc ?_
            intro x hx
            simp only [gaussianPDFReal, hc]
            simp only [NNReal.coe_one, mul_one, sub_zero]
            gcongr
            have hx2 : x^2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx)
            linarith only [hx2]
          have hlt : 1 - Real.exp (-(1 : ℝ) / 2) < 2 * c := by
            have k1 := mul_lt_mul_of_pos_left e3 e0
            have k2 := mul_lt_mul_of_pos_right s2 e0
            rw [hc]; linarith only [k1, k2, e1]
          rw [ENNReal.ofReal_lt_ofReal_iff]
          · exact hlt.trans_le hlow
          · have : 0 < c := by positivity
            linarith only [this, hlow]
        have pPolar : ∀ r : ℝ, 0 < r → (stdGaussian ℂ) {z : ℂ | Complex.normSq z ≤ r} = ENNReal.ofReal (1 - Real.exp (-r / 2)) := by
          clear * - μ
          intro r hr
          rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI,
            Measure.map_apply (by fun_prop) (measurableSet_le Complex.continuous_normSq.measurable measurable_const)]
          have hset : (fun x : Fin 2 → ℝ => ∑ i, x i • Complex.orthonormalBasisOneI i) ⁻¹' {z : ℂ | Complex.normSq z ≤ r} = MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ r} := by
            ext x
            simp [Fin.sum_univ_two, Complex.normSq_apply, MeasurableEquiv.finTwoArrow, sq]
          have hmset : MeasurableSet {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ r} := measurableSet_le (by fun_prop) (by fun_prop)
          rw [hset, (measurePreserving_finTwoArrow (gaussianReal 0 1)).measure_preimage hmset.nullMeasurableSet]
          rw [gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), withDensity_apply _ hmset, ← lintegral_indicator hmset]
          rw [← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm]
          have hpos := Real.pi_pos
          have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • (Set.indicator {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ r} (fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) (polarCoord.symm p)) = Set.indicator (Set.Ioc 0 (√r)) (fun x => ENNReal.ofReal ((2 * Real.pi)⁻¹ * (x * Real.exp (- x^2 / 2)))) p.1 := by
            rintro ⟨x, θ⟩ hp
            simp only [polarCoord_target, Set.mem_prod, Set.mem_Ioi] at hp
            have hx : 0 < x := hp.1
            have hiff : (x * Real.cos θ)^2 + (x * Real.sin θ)^2 ≤ r ↔ x ≤ √r := by
              rw [Real.le_sqrt hx.le hr.le]
              have := Real.sin_sq_add_cos_sq θ
              have e : (x * Real.cos θ)^2 + (x * Real.sin θ)^2 = x^2 := by
                linear_combination x^2 * this
              rw [e]
            simp only [polarCoord_symm_apply, Set.indicator, Set.mem_setOf_eq, hiff, Set.mem_Ioc, hx, true_and]
            split_ifs
            · rw [smul_eq_mul]
              simp only [gaussianPDF, gaussianPDFReal]
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hx.le]
              congr 1
              simp only [NNReal.coe_one, mul_one, sub_zero]
              have hs : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
              have he : Real.exp (- x^2/2) = Real.exp (-(x * Real.cos θ) ^ 2 / 2) * Real.exp (-(x * Real.sin θ) ^ 2 / 2) := by
                rw [← Real.exp_add]; congr 1
                have := Real.sin_sq_add_cos_sq θ
                linear_combination (x^2/2) * this
              rw [he, ← hs]; ring
            · simp
          rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet key]
          rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
          have hmeas : Measurable (Set.indicator (Set.Ioc 0 (√r)) (fun x : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * (x * Real.exp (- x^2 / 2))))) := by
            refine Measurable.indicator ?_ measurableSet_Ioc
            fun_prop
          rw [lintegral_prod _ (by fun_prop)]
          simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
          rw [lintegral_mul_const _ hmeas, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
          rw [Set.inter_eq_left.2 (fun x hx => hx.1)]
          rw [← ofReal_integral_eq_lintegral_ofReal, ← ENNReal.ofReal_mul]
          rotate_left
          · refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
            have := hx.1
            positivity
          · refine (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
          · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
            have := hx.1
            simp only [Pi.zero_apply]
            positivity
          congr 1
          rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg r)]
          have hF : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(2 * Real.pi)⁻¹ * Real.exp (- x^2/2)) ((2 * Real.pi)⁻¹ * (x * Real.exp (- x^2 / 2))) x := by
            intro x
            have h1 : HasDerivAt (fun x : ℝ => -x^2/2) (-x) x := by
              have h := (hasDerivAt_pow 2 x).neg.div_const 2
              have e : -(((2:ℕ):ℝ) * x ^ (2 - 1)) / 2 = -x := by norm_num; ring
              rw [e] at h
              exact h
            have h2 := (h1.exp).const_mul (-(2 * Real.pi)⁻¹)
            have e : -(2 * Real.pi)⁻¹ * (Real.exp (-x^2/2) * -x) = (2 * Real.pi)⁻¹ * (x * Real.exp (- x^2 / 2)) := by ring
            rw [e] at h2
            exact h2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
          rw [Real.sq_sqrt hr.le]
          simp
          field_simp
          ring
        have pEvent : ∀ (n : ℕ) (x : Fin n → Fin 3), 0 < n → ∀ N : Fin 3 → ℝ, (∀ j, N j = ∑ i, if x i = j then (1:ℝ) else 0) →
             measureProcess counterexampleClass counterexampleLaw 0 = 0 → measureProcess counterexampleClass counterexampleLaw 1 = 2/3 →
             (counterexampleFunctional (measureProcess counterexampleClass counterexampleLaw) ∈
                  functionalImage counterexampleClass counterexampleFunctional counterexampleGenerator 1 x ↔
               ((∀ j, 0 < N j) ∧ ∑ j, ((n:ℝ) / 3 - N j)^2 / N j ≤ 1)) := by
          clear * - μ
          intro n x hn N hN hm0 hm1
          have hn' : (0:ℝ) < n := by exact_mod_cast hn
          have hT0 : counterexampleFunctional (measureProcess counterexampleClass counterexampleLaw) = 0 := by
            simp [counterexampleFunctional, hm0, hm1]
          have hdiv : ∀ p : Fin n → ℝ, p ∈ GenEmpLik.Coverage.divergenceBall counterexampleGenerator 1 n ↔ (0 ≤ p ∧ ∑ i, p i = 1 ∧ ∑ i, (n * p i - 1)^2 ≤ 1) := by
            intro p
            simp only [GenEmpLik.Coverage.divergenceBall, PhiDivRobust.Counterpart.probUncertaintySet, Set.mem_setOf_eq]
            refine and_congr_right fun _ => and_congr_right fun _ => ?_
            have : PhiDivRobust.Counterpart.phiDiv counterexampleGenerator p (fun _ => (1:ℝ)/n) = ((1 / n * ∑ i, (n * p i - 1)^2 : ℝ) : EReal) := by
              simp only [PhiDivRobust.Counterpart.phiDiv, counterexampleGenerator]
              have hcs : ∀ g : Fin n → ℝ, ((∑ i, g i : ℝ) : EReal) = ∑ i, (g i : EReal) := by
                intro g
                exact map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) g Finset.univ
              rw [Finset.mul_sum, hcs]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← EReal.coe_mul]
              congr 2
              field_simp
            rw [this, EReal.coe_le_coe_iff, div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right hn']
          have hwp : ∀ p : Fin n → ℝ, ∀ k, weightedProcess counterexampleClass x p k = ∑ i, p i * counterexampleClass k (x i) := by
            intro p k
            simp only [weightedProcess, toProcess]
            rw [dif_pos (Memℓp.all _)]
          -- fibre weights
          have hcl : ∀ p : Fin n → ℝ, (∑ i, p i = ∑ j : Fin 3, ∑ i, if x i = j then p i else 0) := by
            intro p
            rw [Finset.sum_comm]
            simp
          have hfib : ∀ p : Fin n → ℝ, ∑ i, p i = 1 → (counterexampleFunctional (weightedProcess counterexampleClass x p) = 0 ↔ ∀ j : Fin 3, (∑ i, if x i = j then p i else 0) = 1/3) := by
            intro p hp
            rw [hcl, Fin.sum_univ_three] at hp
            set a := fun j : Fin 3 => ∑ i, if x i = j then p i else 0 with ha
            have e0 : weightedProcess counterexampleClass x p 0 = a 2 - a 0 := by
              rw [hwp, ha]; simp only; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              generalize x i = y
              fin_cases y <;> norm_num [counterexampleClass] <;> simp
            have e1 : weightedProcess counterexampleClass x p 1 = a 2 + a 0 := by
              rw [hwp, ha]; simp only; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              generalize x i = y
              fin_cases y <;> norm_num [counterexampleClass] <;> simp
            change a 0 + a 1 + a 2 = 1 at hp
            simp only [counterexampleFunctional, e0, e1]
            constructor
            · intro h
              split_ifs at h with h2
              · have h3 : a 2 + a 0 - 2/3 = 0 := by simpa using h
                intro j
                change a j = 1/3
                fin_cases j
                · change a 0 = 1/3; linarith only [h2, h3, hp]
                · change a 1 = 1/3; linarith only [h2, h3, hp]
                · change a 2 = 1/3; linarith only [h2, h3, hp]
              · exact absurd h h2
            · intro h
              have h0 : a 0 = 1/3 := h 0
              have h2 : a 2 = 1/3 := h 2
              rw [h0, h2]; norm_num
          rw [hT0, functionalImage]
          simp only [Set.mem_image]
          have hNsum : N 0 + N 1 + N 2 = n := by
            have := hcl (fun _ => 1)
            simp only [← hN] at this
            rw [Fin.sum_univ_three] at this
            rw [← this]; simp
          have hNnn : ∀ j, 0 ≤ N j := by
            intro j; rw [hN]; exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          constructor
          · rintro ⟨p, hpB, hpT⟩
            obtain ⟨hp0, hp1, hpd⟩ := (hdiv p).1 hpB
            have hw := (hfib p hp1).1 hpT
            have hpos : ∀ j, 0 < N j := by
              intro j
              rcases (hNnn j).lt_or_eq with h | h
              · exact h
              · exfalso
                have h3 := hw j
                have hz : ∀ i ∈ Finset.univ, (if x i = j then (1:ℝ) else 0) = 0 := by
                  refine (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).1 ?_
                  rw [← hN, ← h]
                have : (∑ i, if x i = j then p i else 0) = 0 := by
                  refine Finset.sum_eq_zero fun i hi => ?_
                  have := hz i hi
                  by_cases hx : x i = j
                  · simp [hx] at this
                  · simp [hx]
                rw [this] at h3; norm_num at h3
            refine ⟨hpos, le_trans ?_ hpd⟩
            rw [hcl (fun i => (n * p i - 1)^2)]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [div_le_iff₀ (hpos j)]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => if x i = j then (n * p i - 1) else 0) (fun i => if x i = j then (1:ℝ) else 0)
            have s1 : (∑ i, (if x i = j then (n * p i - 1) else 0) * (if x i = j then (1:ℝ) else 0)) = n / 3 - N j := by
              have : (n:ℝ)/3 = n * ∑ i, if x i = j then p i else 0 := by rw [hw]; ring
              rw [this, hN, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
            have s2 : (∑ i, (if x i = j then (n * p i - 1) else 0)^2) = ∑ i, (if x i = j then (n * p i - 1)^2 else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
            have s3 : (∑ i, (if x i = j then (1:ℝ) else 0)^2) = N j := by
              rw [hN]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
            rw [s1, s2, s3] at hcs
            exact hcs
          · rintro ⟨hpos, hq⟩
            refine ⟨fun i => 1 / (3 * N (x i)), ?_, ?_⟩
            rotate_left
            · rw [hfib]
              · intro j
                have : ∀ i, (if x i = j then 1 / (3 * N (x i)) else 0) = (1 / (3 * N j)) * (if x i = j then (1:ℝ) else 0) := by
                  intro i; split_ifs with h
                  · rw [h]; ring
                  · ring
                simp_rw [this]
                rw [← Finset.mul_sum, ← hN]
                have := (hpos j).ne'
                field_simp
              · rw [hcl]
                have : ∀ j, (∑ i, if x i = j then 1 / (3 * N (x i)) else 0) = 1/3 := by
                  intro j
                  have : ∀ i, (if x i = j then 1 / (3 * N (x i)) else 0) = (1 / (3 * N j)) * (if x i = j then (1:ℝ) else 0) := by
                    intro i; split_ifs with h
                    · rw [h]; ring
                    · ring
                  simp_rw [this]
                  rw [← Finset.mul_sum, ← hN]
                  have := (hpos j).ne'
                  field_simp
                simp_rw [this]; norm_num
            · rw [hdiv]
              refine ⟨fun i => ?_, ?_, ?_⟩
              · have := hpos (x i)
                simp only [Pi.zero_apply]
                positivity
              · rw [hcl]
                have : ∀ j, (∑ i, if x i = j then 1 / (3 * N (x i)) else 0) = 1/3 := by
                  intro j
                  have : ∀ i, (if x i = j then 1 / (3 * N (x i)) else 0) = (1 / (3 * N j)) * (if x i = j then (1:ℝ) else 0) := by
                    intro i; split_ifs with h
                    · rw [h]; ring
                    · ring
                  simp_rw [this]
                  rw [← Finset.mul_sum, ← hN]
                  have := (hpos j).ne'
                  field_simp
                simp_rw [this]; norm_num
              · rw [hcl (fun i => (n * (1 / (3 * N (x i))) - 1)^2)]
                refine le_trans (le_of_eq ?_) hq
                refine Finset.sum_congr rfl fun j _ => ?_
                have : ∀ i, (if x i = j then (n * (1 / (3 * N (x i))) - 1)^2 else 0) = ((n * (1 / (3 * N j)) - 1)^2) * (if x i = j then (1:ℝ) else 0) := by
                  intro i; split_ifs with h
                  · rw [h]; ring
                  · ring
                simp_rw [this]
                rw [← Finset.mul_sum, ← hN]
                have := (hpos j).ne'
                field_simp
        have pSand : ∀ (m : ℝ) (d : Fin 3 → ℝ), 3 < m → d 0 + d 1 + d 2 = 0 →
             (((∀ j, 0 < m^2/3 + m * d j) ∧ ∑ j, (m^2/3 - (m^2/3 + m * d j))^2 / (m^2/3 + m * d j) ≤ 1) → 3 * (d 0^2 + d 1^2 + d 2^2) ≤ 1 + 3/m) ∧
             (3 * (d 0^2 + d 1^2 + d 2^2) ≤ 1 - 3/m → ((∀ j, 0 < m^2/3 + m * d j) ∧ ∑ j, (m^2/3 - (m^2/3 + m * d j))^2 / (m^2/3 + m * d j) ≤ 1)) := by
          clear * - μ
          intro m d hm hd
          have hm0 : 0 < m := by linarith only [hm]
          have hfac : ∀ j, m^2/3 + m * d j = m^2 * (1/3 + d j / m) := by intro j; field_simp
          have hterm : ∀ j, (m^2/3 - (m^2/3 + m * d j))^2 / (m^2/3 + m * d j) = d j^2 / (1/3 + d j/m) := by
            intro j
            rw [hfac j]
            rw [show (m^2/3 - m^2 * (1/3 + d j/m))^2 = m^2 * d j^2 by field_simp; ring]
            rw [mul_div_mul_left _ _ (by positivity)]
          simp_rw [hterm]
          have hposiff : ∀ j, (0 < m^2/3 + m * d j ↔ 0 < 1/3 + d j/m) := by
            intro j; rw [hfac j]; exact mul_pos_iff_of_pos_left (by positivity)
          simp_rw [hposiff]
          have hsum : d 0 / m + d 1 / m + d 2 / m = 0 := by rw [← add_div, ← add_div, hd]; simp
          constructor
          · rintro ⟨hp, hq⟩
            have hp0 := hp 0
            have hp1 := hp 1
            have hp2 := hp 2
            rw [Fin.sum_univ_three] at hq
            have hle1 : ∀ j, 1/3 + d j / m ≤ 1 := by
              intro j; fin_cases j
              · change 1/3 + d 0 / m ≤ 1; linarith only [hp1, hp2, hsum]
              · change 1/3 + d 1 / m ≤ 1; linarith only [hp0, hp2, hsum]
              · change 1/3 + d 2 / m ≤ 1; linarith only [hp1, hp0, hsum]
            have hsq : ∀ j, d j^2 ≤ d j^2 / (1/3 + d j/m) := by
              intro j; rw [le_div_iff₀ (hp j)]; exact mul_le_of_le_one_right (sq_nonneg _) (hle1 j)
            have hge : ∀ j, 0 ≤ d j^2 / (1/3 + d j/m) := fun j => div_nonneg (sq_nonneg _) (hp j).le
            have hdj : ∀ j, d j ^2 ≤ 1 := by
              intro j; fin_cases j
              · change d 0^2 ≤ 1; linarith only [hq, hsq 0, hge 1, hge 2]
              · change d 1^2 ≤ 1; linarith only [hq, hsq 1, hge 0, hge 2]
              · change d 2^2 ≤ 1; linarith only [hq, hsq 2, hge 1, hge 0]
            have hd1 : ∀ j, d j ≤ 1 := fun j => (abs_le.1 ((sq_le_one_iff_abs_le_one (d j)).1 (hdj j))).2
            have hden : ∀ j, d j^2 / (1/3 + 1/m) ≤ d j^2 / (1/3 + d j/m) := by
              intro j
              have := hp j
              have := hd1 j
              gcongr
            have h := add_le_add (add_le_add (hden 0) (hden 1)) (hden 2)
            have h2 := h.trans hq
            rw [← add_div, ← add_div, div_le_one (by positivity)] at h2
            rw [show 3 / m = 3 * (1/m) by ring]
            linarith only [h2]
          · intro h
            have h3m : 0 < 3 / m := by positivity
            have hdj : ∀ j, d j ^2 ≤ 1 := by
              intro j; fin_cases j
              · change d 0^2 ≤ 1; linarith only [h, h3m, sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
              · change d 1^2 ≤ 1; linarith only [h, h3m, sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
              · change d 2^2 ≤ 1; linarith only [h, h3m, sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
            have hd1 : ∀ j, -1 ≤ d j := fun j => (abs_le.1 ((sq_le_one_iff_abs_le_one (d j)).1 (hdj j))).1
            have hinv : 1/m < 1/3 := by gcongr
            have hlow : ∀ j, 1/3 - 1/m ≤ 1/3 + d j/m := by
              intro j
              have : -(1/m) ≤ d j / m := by rw [← neg_div]; gcongr; exact hd1 j
              linarith only [this]
            refine ⟨fun j => by linarith only [hlow j, hinv], ?_⟩
            rw [Fin.sum_univ_three]
            have hpos : 0 < 1/3 - 1/m := sub_pos.2 hinv
            have hden : ∀ j, d j^2 / (1/3 + d j/m) ≤ d j^2 / (1/3 - 1/m) := by
              intro j
              have := hlow j
              gcongr
            refine (add_le_add (add_le_add (hden 0) (hden 1)) (hden 2)).trans ?_
            rw [← add_div, ← add_div, div_le_one hpos]
            rw [show 3 / m = 3 * (1/m) by ring] at h
            linarith only [h]
        have pCLT : ∀ G : Fin 3 → ℂ, (∀ z, G z = ⟨√(3/2) * counterexampleClass 0 z, √(9/2) * (counterexampleClass 1 z - 2/3)⟩) →
              ∀ W : ℕ → Ω → ℂ, (∀ n ω, W n ω = ((√n)⁻¹ : ℝ) • ∑ k ∈ Finset.range n, G (ξ k ω)) →
               (∀ n, Measurable (W n)) ∧
               (∀ φ : BoundedContinuousFunction ℂ ℝ, Tendsto (fun n => ∫ ω, φ (W n ω) ∂μ) atTop (𝓝 (∫ z, φ z ∂(stdGaussian ℂ)))) ∧
               (∀ r : ℝ, 0 < r → Tendsto (fun n => μ {ω | Complex.normSq (W n ω) ≤ r}) atTop (𝓝 (ENNReal.ofReal (1 - Real.exp (-r / 2))))) := by
          clear * - hξmeas hξindep hξlaw pint pPolar
          intro G hG W hW
          have hGm : Measurable G := measurable_of_finite _
          have hWm : ∀ n, Measurable (W n) := by
            intro n
            have : W n = fun ω => ((√n)⁻¹ : ℝ) • ∑ k ∈ Finset.range n, G (ξ k ω) := by ext1 ω; exact hW n ω
            rw [this]
            have hs : Measurable (fun ω => ∑ k ∈ Finset.range n, G (ξ k ω)) := Finset.measurable_sum _ fun k _ => hGm.comp (hξmeas k)
            have hcs : Measurable (fun z : ℂ => ((√n)⁻¹ : ℝ) • z) := (continuous_const_smul _).measurable
            exact hcs.comp hs
          have hprob : ∀ n, IsProbabilityMeasure (μ.map (W n)) := fun n => Measure.isProbabilityMeasure_map (hWm n).aemeasurable
          let P : ℕ → ProbabilityMeasure ℂ := fun n => ⟨μ.map (W n), hprob n⟩
          let P0 : ProbabilityMeasure ℂ := ⟨stdGaussian ℂ, inferInstance⟩
          have hlim : Tendsto P atTop (𝓝 P0) := by
            refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
            set g : Fin 3 → ℝ := fun z => inner ℝ (G z) t with hg
            have hgm : Measurable g := measurable_of_finite _
            let X : ℕ → Ω → ℝ := fun k ω => g (ξ k ω)
            have hXm : ∀ k, Measurable (X k) := fun k => hgm.comp (hξmeas k)
            have hind : iIndepFun X μ := hξindep.comp (fun _ => g) (fun _ => hgm)
            have hid : ∀ i, IdentDistrib (X i) (X 0) μ μ := by
              intro i
              have : IdentDistrib (ξ i) (ξ 0) μ μ := ⟨(hξmeas i).aemeasurable, (hξmeas 0).aemeasurable, by rw [hξlaw, hξlaw]⟩
              exact this.comp hgm
            have hint : ∀ f : Fin 3 → ℝ, ∫ ω, f (ξ 0 ω) ∂μ = (f 0 + f 1 + f 2) / 3 := by
              intro f
              rw [← pint, ← hξlaw 0, integral_map (hξmeas 0).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
            have s1 : √(3/2 : ℝ) * √(3/2) = 3/2 := Real.mul_self_sqrt (by norm_num)
            have s2 : √(9/2 : ℝ) * √(9/2) = 9/2 := Real.mul_self_sqrt (by norm_num)
            have hgv : ∀ z, g z = √(3/2) * counterexampleClass 0 z * t.re + √(9/2) * (counterexampleClass 1 z - 2/3) * t.im := by
              intro z
              simp only [hg, Complex.inner, hG]
              simp [Complex.mul_re]
              ring
            obtain ⟨a, ha⟩ : ∃ a, a = √(3/2 : ℝ) := ⟨_, rfl⟩
            obtain ⟨b, hb⟩ : ∃ b, b = √(9/2 : ℝ) := ⟨_, rfl⟩
            rw [← ha] at s1
            rw [← hb] at s2
            simp only [← ha, ← hb] at hgv
            have hmean : ∫ ω, X 0 ω ∂μ = 0 := by
              change ∫ ω, g (ξ 0 ω) ∂μ = 0
              rw [hint, hgv, hgv, hgv]
              norm_num [counterexampleClass]
              ring
            have hvar : variance (X 0) μ = ‖t‖^2 := by
              rw [variance_eq_integral (hXm 0).aemeasurable, hmean]
              have : ∀ ω, (X 0 ω - 0)^2 = (fun z => (g z)^2) (ξ 0 ω) := by intro ω; simp [X]
              rw [integral_congr_ae (ae_of_all _ this)]
              rw [hint (fun z => (g z)^2)]
              rw [hgv, hgv, hgv, Complex.sq_norm, Complex.normSq_apply]
              norm_num [counterexampleClass]
              linear_combination (2/3) * t.re^2 * s1 + (2/9) * t.im^2 * s2
            have hLp : MemLp (X 0) 2 μ := by
              refine MemLp.of_bound (hXm 0).aestronglyMeasurable (|g 0| + |g 1| + |g 2|) (ae_of_all _ fun ω => ?_)
              change ‖g (ξ 0 ω)‖ ≤ _
              generalize ξ 0 ω = y
              rw [Real.norm_eq_abs]
              have a0 := abs_nonneg (g 0)
              have a1 := abs_nonneg (g 1)
              have a2 := abs_nonneg (g 2)
              fin_cases y
              · change |g 0| ≤ _; linarith
              · change |g 1| ≤ _; linarith
              · change |g 2| ≤ _; linarith
            have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (variance (X 0) μ).toNNReal) (gaussianReal 0 (variance (X 0) μ).toNNReal) := HasLaw.id
            have hc := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY hLp hind hid).tendsto
            have hc1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hc 1
            simp only [ProbabilityMeasure.coe_mk, Measure.map_id, hmean, mul_zero, sub_zero] at hc1
            rw [charFun_gaussianReal] at hc1
            change Tendsto (fun n => charFun (μ.map (W n)) t) atTop (𝓝 (charFun (stdGaussian ℂ) t))
            rw [charFun_stdGaussian]
            convert! hc1 using 1
            · ext1 n
              rw [charFun_apply, charFun_apply, integral_map (hWm n).aemeasurable (by fun_prop), integral_map ?_ (by fun_prop)]
              · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
                simp only
                congr 3
                rw [hW, real_inner_smul_left, sum_inner]
                simp [X, hg]
              · exact ((Finset.measurable_sum _ fun k _ => hXm k).const_mul _).aemeasurable
            · congr 2
              rw [hvar, Real.coe_toNNReal _ (by positivity)]
              push_cast
              ring_nf
          refine ⟨hWm, fun φ => ?_, fun r hr => ?_⟩
          · have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) φ
            refine h.congr fun n => ?_
            change ∫ x, φ x ∂(μ.map (W n)) = _
            rw [integral_map (hWm n).aemeasurable φ.continuous.aestronglyMeasurable]
          · have hms : ∀ s : ℝ, MeasurableSet {z : ℂ | Complex.normSq z ≤ s} := fun s => measurableSet_le Complex.continuous_normSq.measurable measurable_const
            have hnull : (stdGaussian ℂ) {z : ℂ | Complex.normSq z = r} = 0 := by
              have hle : ∀ s : ℝ, 0 < s → s < r → (stdGaussian ℂ) {z : ℂ | Complex.normSq z = r} + ENNReal.ofReal (1 - Real.exp (-s / 2)) ≤ ENNReal.ofReal (1 - Real.exp (-r / 2)) := by
                intro s hs hsr
                rw [← pPolar s hs, ← pPolar r hr, ← measure_union _ (hms s)]
                · refine measure_mono ?_
                  rintro z (hz | hz)
                  · exact le_of_eq hz
                  · exact le_trans hz hsr.le
                · rw [Set.disjoint_left]
                  intro z hz hz2
                  have h1 : Complex.normSq z = r := hz
                  have h2 : Complex.normSq z ≤ s := hz2
                  linarith
              have hcont : Continuous (fun s : ℝ => (stdGaussian ℂ) {z : ℂ | Complex.normSq z = r} + ENNReal.ofReal (1 - Real.exp (-s / 2))) := by
                refine continuous_const.add (ENNReal.continuous_ofReal.comp (by fun_prop))
              have ht : Tendsto (fun s : ℝ => (stdGaussian ℂ) {z : ℂ | Complex.normSq z = r} + ENNReal.ofReal (1 - Real.exp (-s / 2))) (𝓝[<] r) (𝓝 ((stdGaussian ℂ) {z : ℂ | Complex.normSq z = r} + ENNReal.ofReal (1 - Real.exp (-r / 2)))) :=
                (hcont.tendsto r).mono_left nhdsWithin_le_nhds
              have hfin := le_of_tendsto ht (by
                filter_upwards [Ioo_mem_nhdsLT hr] with s hs
                exact hle s hs.1 hs.2)
              by_contra hne
              exact absurd hfin (not_le.2 (by
                rw [add_comm]
                exact ENNReal.lt_add_right ENNReal.ofReal_ne_top hne))
            have hfr : (P0 : Measure ℂ) (frontier {z : ℂ | Complex.normSq z ≤ r}) = 0 := by
              refine measure_mono_null ?_ hnull
              exact frontier_le_subset_eq Complex.continuous_normSq continuous_const
            have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfr
            rw [← pPolar r hr]
            refine h.congr fun n => ?_
            change (μ.map (W n)) {z : ℂ | Complex.normSq z ≤ r} = _
            rw [Measure.map_apply (hWm n) (hms r)]
            rfl
        obtain ⟨G, hG⟩ : ∃ G : Fin 3 → ℂ, ∀ z, G z = ⟨√(3/2) * counterexampleClass 0 z, √(9/2) * (counterexampleClass 1 z - 2/3)⟩ := ⟨_, fun z => rfl⟩
        obtain ⟨W, hW⟩ : ∃ W : ℕ → Ω → ℂ, ∀ n ω, W n ω = ((√n)⁻¹ : ℝ) • ∑ k ∈ Finset.range n, G (ξ k ω) := ⟨_, fun n ω => rfl⟩
        obtain ⟨hWm, hWφ, hWr⟩ := pCLT G hG W hW
        have pDonsker : (∃ Γ : Measure (ProcessSpace (Fin 2)),
                IsDonskerWith μ counterexampleLaw ξ counterexampleClass Γ ∧
                Γ (signedDomain counterexampleClass)ᶜ = 0) := by
          clear * - pint hsig hG hW hWm hWφ
          have i1 : BorelSpace (ProcessSpace (Fin 2)) := processBorelSpace _
          have i2 : OpensMeasurableSpace (ProcessSpace (Fin 2)) := i1.opensMeasurable
          have i3 : T2Space (ProcessSpace (Fin 2)) := by
            refine ⟨fun x y h => ?_⟩
            have h2 : 0 < dist x y := dist_pos.2 h
            refine ⟨Metric.ball x (dist x y /2), Metric.ball y (dist x y /2), Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos h2), Metric.mem_ball_self (half_pos h2), ?_⟩
            exact Metric.ball_disjoint_ball (by rw [add_halves])
          have hlawp : IsProbabilityMeasure counterexampleLaw := by unfold counterexampleLaw; infer_instance
          have hcont : ∀ i, Continuous (fun v : ProcessSpace (Fin 2) => v i) := fun i => 
            (lp.evalCLM ℝ (fun _ : Fin 2 => ℝ) ⊤ i).continuous
          have s1 : √(2/3 : ℝ) * √(3/2) = 1 := by
            rw [← Real.sqrt_mul (by norm_num)]; norm_num
          have s2 : √(2/9 : ℝ) * √(9/2) = 1 := by
            rw [← Real.sqrt_mul (by norm_num)]; norm_num
          have s3 : √(2/3 : ℝ) * √(2/3) = 2/3 := Real.mul_self_sqrt (by norm_num)
          have s4 : √(2/9 : ℝ) * √(2/9) = 2/9 := Real.mul_self_sqrt (by norm_num)
          obtain ⟨L, hL0, hL1⟩ : ∃ L : ℂ →L[ℝ] ProcessSpace (Fin 2), (∀ z, L z 0 = √(2/3) * z.re) ∧ (∀ z, L z 1 = √(2/9) * z.im) := by
            obtain ⟨e0, h00, h01⟩ : ∃ e : ProcessSpace (Fin 2), e 0 = √(2/3) ∧ e 1 = 0 :=
              ⟨⟨fun i => if i = 0 then √(2/3) else 0, (show Memℓp _ ⊤ from Memℓp.all _)⟩, rfl, rfl⟩
            obtain ⟨e1, h10, h11⟩ : ∃ e : ProcessSpace (Fin 2), e 0 = 0 ∧ e 1 = √(2/9) :=
              ⟨⟨fun i => if i = 0 then 0 else √(2/9), (show Memℓp _ ⊤ from Memℓp.all _)⟩, rfl, rfl⟩
            let L0 : ℂ →L[ℝ] ProcessSpace (Fin 2) := Complex.reCLM.smulRight e0
            let L1 : ℂ →L[ℝ] ProcessSpace (Fin 2) := Complex.imCLM.smulRight e1
            refine ⟨L0 + L1, fun z => ?_, fun z => ?_⟩
            · change z.re * e0 0 + z.im * e1 0 = _
              rw [h00, h10]; ring
            · change z.re * e0 1 + z.im * e1 1 = _
              rw [h01, h11]; ring
          have hLm : Measurable L := L.continuous.measurable
          have hprob : IsProbabilityMeasure ((stdGaussian ℂ).map L) := Measure.isProbabilityMeasure_map hLm.aemeasurable
          -- the empirical process
          have hemp : ∀ n ω, 0 < n → ∀ i, (empiricalProcess counterexampleLaw ξ counterexampleClass n ω) i = Real.sqrt (n : ℝ) *
              (VarianceRegularization.Expansion.empMean (fun j : Fin n => counterexampleClass i (ξ j ω)) -
                ∫ z, counterexampleClass i z ∂counterexampleLaw) := by
            intro n ω hn i
            simp only [empiricalProcess, weightedProcess, measureProcess, toProcess]
            rw [dif_pos (Memℓp.all _), dif_pos (Memℓp.all _)]
            simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, VarianceRegularization.Expansion.empMean, Finset.mul_sum, one_div]
          have hempL : ∀ n ω, empiricalProcess counterexampleLaw ξ counterexampleClass n ω = L (W n ω) := by
            intro n ω
            rcases Nat.eq_zero_or_pos n with h0 | hn
            · subst h0
              rw [hW]
              have h1 : empiricalProcess counterexampleLaw ξ counterexampleClass 0 ω = 0 := by
                unfold empiricalProcess
                rw [Nat.cast_zero, Real.sqrt_zero]
                exact zero_smul ℝ _
              rw [h1, Finset.range_zero, Finset.sum_empty, smul_zero]
              exact (L.map_zero).symm
            · have hn' : (0:ℝ) < n := by exact_mod_cast hn
              have hs : √(n:ℝ) * √n = n := Real.mul_self_sqrt hn'.le
              have hs0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn'
              have hsinv : √(n:ℝ) * (n:ℝ)⁻¹ = (√n)⁻¹ := by
                rw [← hs]; field_simp
                rw [Real.sqrt_sq hs0.le]
              have hsn : (√(n:ℝ))⁻¹ * n = √n := by
                nth_rewrite 2 [← hs]; field_simp
              ext i
              rw [hemp n ω hn, pint]
              simp only [VarianceRegularization.Expansion.empMean]
              have hsumre : (∑ k ∈ Finset.range n, G (ξ k ω)).re = √(3/2) * ∑ k ∈ Finset.range n, counterexampleClass 0 (ξ k ω) := by
                rw [Complex.re_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by rw [hG]
              have hsumim : (∑ k ∈ Finset.range n, G (ξ k ω)).im = √(9/2) * (∑ k ∈ Finset.range n, counterexampleClass 1 (ξ k ω) - n * (2/3)) := by
                rw [Complex.im_sum, mul_sub, Finset.mul_sum]
                have : √(9/2) * ((n:ℝ) * (2/3)) = ∑ k ∈ Finset.range n, √(9/2) * (2/3) := by simp; ring
                rw [this, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun k _ => by rw [hG]; ring
              have hfr : ∀ i, ∑ j : Fin n, counterexampleClass i (ξ j ω) = ∑ k ∈ Finset.range n, counterexampleClass i (ξ k ω) := fun i => 
                Fin.sum_univ_eq_sum_range (fun k => counterexampleClass i (ξ k ω)) n
              rw [hfr]
              fin_cases i
              · change _ = L (W n ω) 0
                rw [hL0, hW, Complex.smul_re, hsumre, smul_eq_mul]
                have e : (counterexampleClass 0 0 + counterexampleClass 0 1 + counterexampleClass 0 2) / 3 = 0 := by norm_num [counterexampleClass]
                change √(n:ℝ) * ((n:ℝ)⁻¹ * (∑ k ∈ Finset.range n, counterexampleClass 0 (ξ k ω)) - (counterexampleClass 0 0 + counterexampleClass 0 1 + counterexampleClass 0 2) / 3) = _
                rw [e, sub_zero, ← mul_assoc, hsinv]
                generalize (∑ k ∈ Finset.range n, counterexampleClass 0 (ξ k ω)) = S
                linear_combination (-(√(n:ℝ))⁻¹ * S) * s1
              · change _ = L (W n ω) 1
                rw [hL1, hW, Complex.smul_im, hsumim, smul_eq_mul]
                have e : (counterexampleClass 1 0 + counterexampleClass 1 1 + counterexampleClass 1 2) / 3 = 2/3 := by norm_num [counterexampleClass]
                change √(n:ℝ) * ((n:ℝ)⁻¹ * (∑ k ∈ Finset.range n, counterexampleClass 1 (ξ k ω)) - (counterexampleClass 1 0 + counterexampleClass 1 1 + counterexampleClass 1 2) / 3) = _
                rw [e, mul_sub, ← mul_assoc, hsinv]
                generalize (∑ k ∈ Finset.range n, counterexampleClass 1 (ξ k ω)) = S
                linear_combination (-(√(n:ℝ))⁻¹ * (S - n * (2/3))) * s2 + (2/3) * hsn
          -- moments of the gaussian
          have hre : (stdGaussian ℂ).map (fun z : ℂ => (z.re, z.im)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
            rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI,
              Measure.map_map (by fun_prop) (by fun_prop), ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq]
            congr 1
            ext x <;> simp [Fin.sum_univ_two, MeasurableEquiv.finTwoArrow]
          have hmi : Measurable (fun z : ℂ => (z.re, z.im)) := by fun_prop
          have hid2 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := IsGaussian.integrable_id
          have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
          have hsq : ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
            have h := variance_id_gaussianReal (μ := 0) (v := 1)
            rw [variance_eq_integral (by fun_prop)] at h
            simp only [id, integral_id_gaussianReal, sub_zero] at h
            simpa [sq] using h
          have hmean : ∀ i, ∫ v, v i ∂((stdGaussian ℂ).map L) = 0 := by
            intro i
            rw [integral_map hLm.aemeasurable (hcont i).aestronglyMeasurable]
            have h0 : ∫ z : ℂ, z.re ∂(stdGaussian ℂ) = 0 := integral_strongDual_stdGaussian Complex.reCLM
            have h1 : ∫ z : ℂ, z.im ∂(stdGaussian ℂ) = 0 := integral_strongDual_stdGaussian Complex.imCLM
            fin_cases i
            · change ∫ z : ℂ, L z 0 ∂(stdGaussian ℂ) = 0
              simp only [hL0]
              rw [integral_const_mul, h0, mul_zero]
            · change ∫ z : ℂ, L z 1 ∂(stdGaussian ℂ) = 0
              simp only [hL1]
              rw [integral_const_mul, h1, mul_zero]
          have hint : ∀ i j, ∫ v, v i * v j ∂((stdGaussian ℂ).map L) = (∫ z, counterexampleClass i z * counterexampleClass j z ∂counterexampleLaw) - (∫ z, counterexampleClass i z ∂counterexampleLaw) * (∫ z, counterexampleClass j z ∂counterexampleLaw) := by
            intro i j
            rw [integral_map (f := fun v : ProcessSpace (Fin 2) => v i * v j) hLm.aemeasurable (((hcont i).mul (hcont j)).aestronglyMeasurable)]
            rw [pint, pint, pint]
            have g0 : ∫ z : ℂ, z.re * z.re ∂(stdGaussian ℂ) = 1 := by
              have : ∫ p : ℝ × ℝ, p.1 * p.1 ∂((stdGaussian ℂ).map (fun z : ℂ => (z.re, z.im))) = ∫ z : ℂ, z.re * z.re ∂(stdGaussian ℂ) :=
                integral_map hmi.aemeasurable (by fun_prop)
              rw [← this, hre]
              have := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun x => x * x) (fun _ => (1:ℝ))
              simpa [hsq] using this
            have g1 : ∫ z : ℂ, z.im * z.im ∂(stdGaussian ℂ) = 1 := by
              have : ∫ p : ℝ × ℝ, p.2 * p.2 ∂((stdGaussian ℂ).map (fun z : ℂ => (z.re, z.im))) = ∫ z : ℂ, z.im * z.im ∂(stdGaussian ℂ) :=
                integral_map hmi.aemeasurable (by fun_prop)
              rw [← this, hre]
              have := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun _ => (1:ℝ)) (fun x => x * x)
              simpa [hsq] using this
            have g2 : ∫ z : ℂ, z.re * z.im ∂(stdGaussian ℂ) = 0 := by
              have : ∫ p : ℝ × ℝ, p.1 * p.2 ∂((stdGaussian ℂ).map (fun z : ℂ => (z.re, z.im))) = ∫ z : ℂ, z.re * z.im ∂(stdGaussian ℂ) :=
                integral_map hmi.aemeasurable (by fun_prop)
              rw [← this, hre]
              have := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun x => x) (fun x => x)
              simpa using this
            fin_cases i <;> fin_cases j
            · change ∫ z : ℂ, L z 0 * L z 0 ∂(stdGaussian ℂ) = _
              simp only [hL0, hL1]
              have : ∀ z : ℂ, (√(2/3) * z.re) * (√(2/3) * z.re) = (2/3) * (z.re * z.re) := by
                intro z; linear_combination (z.re * z.re) * s3
              simp_rw [this]
              rw [integral_const_mul, g0]
              norm_num [counterexampleClass]
            · change ∫ z : ℂ, L z 0 * L z 1 ∂(stdGaussian ℂ) = _
              simp only [hL0, hL1]
              have : ∀ z : ℂ, (√(2/3) * z.re) * (√(2/9) * z.im) = (√(2/3) * √(2/9)) * (z.re * z.im) := by
                intro z; ring
              simp_rw [this]
              rw [integral_const_mul, g2]
              norm_num [counterexampleClass]
            · change ∫ z : ℂ, L z 1 * L z 0 ∂(stdGaussian ℂ) = _
              simp only [hL0, hL1]
              have : ∀ z : ℂ, (√(2/9) * z.im) * (√(2/3) * z.re) = (√(2/3) * √(2/9)) * (z.re * z.im) := by
                intro z; ring
              simp_rw [this]
              rw [integral_const_mul, g2]
              norm_num [counterexampleClass]
            · change ∫ z : ℂ, L z 1 * L z 1 ∂(stdGaussian ℂ) = _
              simp only [hL0, hL1]
              have : ∀ z : ℂ, (√(2/9) * z.im) * (√(2/9) * z.im) = (2/9) * (z.im * z.im) := by
                intro z; linear_combination (z.im * z.im) * s4
              simp_rw [this]
              rw [integral_const_mul, g1]
              norm_num [counterexampleClass]
          refine ⟨(stdGaussian ℂ).map L, ⟨fun i => ⟨measurable_of_finite _, Integrable.of_finite⟩, Memℓp.all _, ae_of_all _ fun ω n hn i => hemp n ω hn i, hprob, ?_, ?_, hmean, ?_, ?_⟩, ?_⟩
          · intro ε hε
            have hmt := isTightMeasureSet_singleton (μ := stdGaussian ℂ)
            rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hmt
            obtain ⟨K, hK, hle⟩ := hmt (ENNReal.ofReal (ε/2)) (ENNReal.ofReal_pos.2 (half_pos hε))
            have hLK : IsCompact (L '' K) := hK.image L.continuous
            refine ⟨L '' K, hLK, ?_⟩
            have hms : MeasurableSet (L '' K)ᶜ := hLK.measurableSet.compl
            rw [Measure.map_apply hLm hms]
            refine lt_of_le_of_lt (measure_mono ?_) (lt_of_le_of_lt (hle _ rfl) ?_)
            · intro z hz hzK
              exact hz ⟨z, hzK, rfl⟩
            · exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)
          · refine ⟨fun I => ⟨?_⟩⟩
            rw [Measure.map_map _ hLm]
            · let T : ℂ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i => (lp.evalCLM ℝ (fun _ : Fin 2 => ℝ) ⊤ i.1).comp L
              change IsGaussian ((stdGaussian ℂ).map T)
              infer_instance
            · exact measurable_pi_lambda _ fun i => (hcont i).measurable
          · intro i j
            rw [covariance, hmean, hmean]
            simp only [sub_zero]
            exact hint i j
          · intro φ hφ
            let ψ : BoundedContinuousFunction ℂ ℝ := φ.compContinuous ⟨L, L.continuous⟩
            have hψ : ∀ z, ψ z = φ (L z) := fun z => rfl
            have hout : ∀ Z : Ω → ENNReal, Measurable Z → PlugInRisk.outerExp μ Z = ∫⁻ ω, Z ω ∂μ := by
              intro Z hZ
              unfold PlugInRisk.outerExp
              refine le_antisymm (iInf_le_of_le Z (iInf_le_of_le hZ (iInf_le_of_le le_rfl le_rfl))) ?_
              refine le_iInf fun Y => le_iInf fun _ => le_iInf fun h => lintegral_mono h
            have hmZ : ∀ n, Measurable (fun ω => ENNReal.ofReal (ψ (W n ω))) := fun n =>
              (ψ.continuous.measurable.comp (hWm n)).ennreal_ofReal
            have e1 : ∀ n, PlugInRisk.outerExp μ (fun ω => ENNReal.ofReal (φ (empiricalProcess counterexampleLaw ξ counterexampleClass n ω))) = ENNReal.ofReal (∫ ω, ψ (W n ω) ∂μ) := by
              intro n
              simp_rw [hempL]
              change PlugInRisk.outerExp μ (fun ω => ENNReal.ofReal (ψ (W n ω))) = _
              rw [hout _ (hmZ n), ofReal_integral_eq_lintegral_ofReal]
              · refine Integrable.of_bound (ψ.continuous.measurable.comp (hWm n)).aestronglyMeasurable ‖ψ‖ (ae_of_all _ fun ω => ψ.norm_coe_le_norm _)
              · exact ae_of_all _ fun ω => hφ _
            have e2 : ∫⁻ v, ENNReal.ofReal (φ v) ∂((stdGaussian ℂ).map L) = ENNReal.ofReal (∫ z, ψ z ∂(stdGaussian ℂ)) := by
              rw [lintegral_map φ.continuous.measurable.ennreal_ofReal hLm]
              change ∫⁻ z, ENNReal.ofReal (ψ z) ∂(stdGaussian ℂ) = _
              rw [ofReal_integral_eq_lintegral_ofReal]
              · exact ψ.integrable _
              · exact ae_of_all _ fun ω => hφ _
            simp_rw [e1]
            rw [e2]
            exact (ENNReal.continuous_ofReal.tendsto _).comp (hWφ ψ)
          · rw [hsig]; simp
        have pFinal : Tendsto (fun n : ℕ => μ {ω |
                counterexampleFunctional (measureProcess counterexampleClass counterexampleLaw) ∈
                  functionalImage counterexampleClass counterexampleFunctional counterexampleGenerator 1
                    (fun i : Fin n => ξ i ω)}) atTop
                (𝓝 (ENNReal.ofReal (1 - Real.exp (-(1 : ℝ) / 2)))) := by
          clear * - hG hW hWr hm pEvent pSand
          have s1 : √(3/2 : ℝ) * √(3/2) = 3/2 := Real.mul_self_sqrt (by norm_num)
          have s2 : √(9/2 : ℝ) * √(9/2) = 9/2 := Real.mul_self_sqrt (by norm_num)
          have key : ∀ n : ℕ, 9 < n → ∀ ω, 
              ((counterexampleFunctional (measureProcess counterexampleClass counterexampleLaw) ∈
                functionalImage counterexampleClass counterexampleFunctional counterexampleGenerator 1
                  (fun i : Fin n => ξ i ω)) → Complex.normSq (W n ω) ≤ 1 + 3 / √n) ∧ 
              (Complex.normSq (W n ω) ≤ 1 - 3 / √n → (counterexampleFunctional (measureProcess counterexampleClass counterexampleLaw) ∈
                functionalImage counterexampleClass counterexampleFunctional counterexampleGenerator 1
                  (fun i : Fin n => ξ i ω))) := by
            intro n hn ω
            have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hs : √(n:ℝ) * √n = n := Real.mul_self_sqrt hn'.le
            have hm3 : 3 < √(n:ℝ) := by
              rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast hn
            have hs0 : 0 < √(n:ℝ) := by linarith only [hm3]
            obtain ⟨N, hN⟩ : ∃ N : Fin 3 → ℝ, ∀ j, N j = ∑ i : Fin n, if ξ i ω = j then (1:ℝ) else 0 := ⟨_, fun j => rfl⟩
            have hNsum : N 0 + N 1 + N 2 = n := by
              rw [hN, hN, hN, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              have : ∀ i : Fin n, ((((if ξ i ω = 0 then (1:ℝ) else 0) + if ξ i ω = 1 then (1:ℝ) else 0)) + if ξ i ω = 2 then (1:ℝ) else 0) = 1 := by
                intro i
                generalize ξ i ω = y
                fin_cases y <;> simp
              rw [Finset.sum_congr rfl fun i _ => this i]
              simp
            have hsum : ∀ h : Fin 3 → ℝ, ∑ k ∈ Finset.range n, h (ξ k ω) = h 0 * N 0 + h 1 * N 1 + h 2 * N 2 := by
              intro h
              rw [← Fin.sum_univ_eq_sum_range (fun k => h (ξ k ω)) n, hN, hN, hN, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              generalize ξ i ω = y
              fin_cases y <;> simp
            obtain ⟨d, hd⟩ : ∃ d : Fin 3 → ℝ, ∀ j, d j = (√n)⁻¹ * (N j - n / 3) := ⟨_, fun j => rfl⟩
            have hNd : ∀ j, √(n:ℝ)^2/3 + √n * d j = N j := by
              intro j; rw [hd, ← mul_assoc, mul_inv_cancel₀ hs0.ne', sq, hs]; ring
            have hdsum : d 0 + d 1 + d 2 = 0 := by
              rw [hd, hd, hd, ← mul_add, ← mul_add]
              have : N 0 - n/3 + (N 1 - n/3) + (N 2 - n/3) = 0 := by linarith only [hNsum]
              rw [this, mul_zero]
            have hre : (W n ω).re = √(3/2) * (d 2 - d 0) := by
              rw [hW, Complex.smul_re, Complex.re_sum, hsum (fun z => (G z).re)]
              simp only [hG, hd]
              norm_num [counterexampleClass]
              ring
            have him : (W n ω).im = √(9/2) * (d 2 + d 0) := by
              rw [hW, Complex.smul_im, Complex.im_sum, hsum (fun z => (G z).im)]
              simp only [hG, hd]
              have : N 1 = n - N 0 - N 2 := by linarith only [hNsum]
              rw [this, smul_eq_mul]
              generalize √(9/2 : ℝ) = b
              norm_num [counterexampleClass]
              ring
            have hnorm : Complex.normSq (W n ω) = 3 * (d 0^2 + d 1^2 + d 2^2) := by
              rw [Complex.normSq_apply, hre, him]
              have : d 1 = - d 0 - d 2 := by linarith only [hdsum]
              rw [this]
              linear_combination (d 2 - d 0)^2 * s1 + (d 2 + d 0)^2 * s2
            have hev := pEvent n (fun i : Fin n => ξ i ω) (by omega) N hN hm.1 hm.2
            have hsa := pSand (√n) d hm3 hdsum
            simp only [hNd] at hsa
            have hn3 : √(n:ℝ)^2/3 = n/3 := by rw [sq, hs]
            simp only [hn3, ← hnorm] at hsa
            rw [hev]
            exact hsa
          have hF : Continuous (fun r : ℝ => ENNReal.ofReal (1 - Real.exp (-r / 2))) :=
            ENNReal.continuous_ofReal.comp (by fun_prop)
          have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 3 / √(n:ℝ) < ε := by
            intro ε hε
            have : Tendsto (fun n : ℕ => 3 / √(n:ℝ)) atTop (𝓝 0) :=
              Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) 3
            exact this.eventually_lt_const hε
          rw [tendsto_order]
          constructor
          · intro a ha
            have h1 : ∀ᶠ r : ℝ in 𝓝[<] 1, a < ENNReal.ofReal (1 - Real.exp (-r / 2)) :=
              ((hF.tendsto 1).mono_left nhdsWithin_le_nhds).eventually_const_lt ha
            obtain ⟨r, hra, hr0, hr1⟩ := (h1.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
            filter_upwards [(hWr r hr0).eventually_const_lt hra, hsmall (1 - r) (by linarith), eventually_gt_atTop 9] with n h2 h3 h4
            refine h2.trans_le (measure_mono fun ω hω => ?_)
            have hω' : Complex.normSq (W n ω) ≤ r := hω
            exact (key n h4 ω).2 (by linarith only [hω', h3])
          · intro a ha
            have h1 : ∀ᶠ r : ℝ in 𝓝[>] 1, ENNReal.ofReal (1 - Real.exp (-r / 2)) < a :=
              ((hF.tendsto 1).mono_left nhdsWithin_le_nhds).eventually_lt_const ha
            obtain ⟨r, hra, hr1⟩ := (h1.and self_mem_nhdsWithin).exists
            have hr1' : 1 < r := hr1
            filter_upwards [(hWr r (by linarith)).eventually_lt_const hra, hsmall (r - 1) (by linarith), eventually_gt_atTop 9] with n h2 h3 h4
            refine lt_of_le_of_lt (measure_mono fun ω hω => ?_) h2
            have := (key n h4 ω).1 hω
            change Complex.normSq (W n ω) ≤ r
            linarith only [this, h3]
        exact ⟨pA, pDonsker, ⟨measurable_const, by simp, pbd⟩, pHad, pInf, pVar, pFinal, pGauss⟩
