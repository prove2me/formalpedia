-- Prove2me | solution 1 for GenEmpLik.Coverage.Supplement.theorem_4_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:29.051205+00:00
-- url     : https://prove2.me/submissions/5bca8f60-efa1-45a4-864d-a4ef22c5a296

import Mathlib
import Definitions.hex_ac.hex_70.Def_GenEmpLik_Coverage_AssumptionA
import Definitions.hex_26.hex_62.Def_GenEmpLik_Coverage_AssumptionB
import Definitions.hex_f8.hex_8a.Def_GenEmpLik_Coverage_optimalValue
import Definitions.hex_a4.hex_b6.Def_GenEmpLik_Coverage_confidenceSet
import Definitions.hex_16.hex_3e.Def_GenEmpLik_Consistency_argminSet
import Definitions.hex_f9.hex_16.Def_GenEmpLik_Coverage_Supplement_AssumptionC
import Definitions.hex_76.hex_5c.Def_GenEmpLik_Coverage_Supplement_coverageCounterexample
import Definitions.hex_63.hex_43.Def_GenEmpLik_Coverage_Supplement_theorem4Counterexample

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

open GenEmpLik
open GenEmpLik.Coverage
open GenEmpLik.Coverage.Supplement

/-- Counterexample to Theorem 4 as printed, p. 9. For ℓ(x; ξ) = x² + xξ on X = [-1, 1]
with iid Rademacher data, f(t) = (t - 1)² and ρ = 1, every hypothesis of Theorem 4 holds
and the population solution set is the singleton {0}. The upper bound u_n is the supremum
of T_opt over the empirical divergence ball, and the probability that it covers the
population optimal value tends to P(χ²₁ ≤ 1), while the probability that the lower bound l_n
(the infimum) covers it tends to 1. Both differ from the printed singleton value
1 - P(χ²₁ ≥ 1)/2, which lies strictly between them. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → Fin 2)
    (hξmeas : ∀ i, Measurable (ξ i)) (hξindep : iIndepFun ξ μ)
    (hξlaw : ∀ i, μ.map (ξ i) = rademacherLaw) :
    GenEmpLik.Coverage.AssumptionA counterexampleGenerator ∧
    GenEmpLik.Coverage.AssumptionB symmetricUnitInterval degenerateLoss (fun _ => 3) ∧
    AssumptionC symmetricUnitInterval degenerateLoss rademacherLaw ∧
    (∀ x, Measurable (degenerateLoss x)) ∧
    Integrable (fun _ : Fin 2 => (3 : ℝ) ^ 2) rademacherLaw ∧
    (∃ x0 ∈ symmetricUnitInterval,
      Integrable (fun z => degenerateLoss x0 z ^ 2) rademacherLaw) ∧
    GenEmpLik.Consistency.argminSet symmetricUnitInterval
      (fun x => ∫ z, degenerateLoss x z ∂rademacherLaw) = {0} ∧
    variance (degenerateLoss 0) rademacherLaw = 0 ∧
    Tendsto (fun n : ℕ => μ {ω |
      GenEmpLik.Coverage.optimalValue symmetricUnitInterval degenerateLoss rademacherLaw ≤
        sSup (GenEmpLik.Coverage.confidenceSet symmetricUnitInterval degenerateLoss
          counterexampleGenerator 1 (fun i : Fin n => ξ i ω))}) atTop
      (𝓝 (gaussianReal 0 1 {x : ℝ | x ^ 2 ≤ 1})) ∧
    Tendsto (fun n : ℕ => μ {ω |
      sInf (GenEmpLik.Coverage.confidenceSet symmetricUnitInterval degenerateLoss
          counterexampleGenerator 1 (fun i : Fin n => ξ i ω)) ≤
        GenEmpLik.Coverage.optimalValue symmetricUnitInterval degenerateLoss rademacherLaw})
      atTop (𝓝 1) ∧
    gaussianReal 0 1 {x : ℝ | x ^ 2 ≤ 1} <
      1 - (1 / 2 : ℝ≥0∞) * gaussianReal 0 1 {x : ℝ | 1 ≤ x ^ 2} ∧
    1 - (1 / 2 : ℝ≥0∞) * gaussianReal 0 1 {x : ℝ | 1 ≤ x ^ 2} < 1 := by
      haveI hPR : IsProbabilityMeasure rademacherLaw := by unfold rademacherLaw; infer_instance
      have hAA : GenEmpLik.Coverage.AssumptionA counterexampleGenerator := by
        have hfun : (fun t : ℝ => (counterexampleGenerator t).toReal) = fun t => (t - 1) ^ 2 := by
          funext t; simp only [counterexampleGenerator, EReal.toReal_coe]
        have hderiv : deriv (fun t : ℝ => (t - 1) ^ 2) = fun t => 2 * (t - 1) := by
          funext t; simp
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, 1/2, 2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
        · intro t; simp only [counterexampleGenerator]; exact EReal.coe_ne_bot _
        · intro t _; simp only [counterexampleGenerator]; exact EReal.coe_ne_top _
        · simp [counterexampleGenerator]
        · intro t u θ ht hu hθ0 hθ1
          simp only [counterexampleGenerator]
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
          nlinarith [sq_nonneg (t - u), mul_nonneg hθ0 (sub_nonneg.2 hθ1)]
        · exact (continuous_coe_real_ereal.comp (by fun_prop : Continuous fun t : ℝ => (t - 1) ^ 2)).lowerSemicontinuous.lowerSemicontinuousOn _
        · rw [hfun]; fun_prop
        · rw [hfun, hderiv]; norm_num
        · rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, hderiv]
          simp
      have hBB : GenEmpLik.Coverage.AssumptionB symmetricUnitInterval degenerateLoss (fun _ => 3) ∧
        AssumptionC symmetricUnitInterval degenerateLoss rademacherLaw ∧
        (∀ x, Measurable (degenerateLoss x)) ∧
        Integrable (fun _ : Fin 2 => (3 : ℝ) ^ 2) rademacherLaw ∧
        (∃ x0 ∈ symmetricUnitInterval,
          Integrable (fun z => degenerateLoss x0 z ^ 2) rademacherLaw) ∧
        GenEmpLik.Consistency.argminSet symmetricUnitInterval
          (fun x => ∫ z, degenerateLoss x z ∂rademacherLaw) = {0} ∧
        variance (degenerateLoss 0) rademacherLaw = 0 ∧
        GenEmpLik.Coverage.optimalValue symmetricUnitInterval degenerateLoss rademacherLaw = 0 := by
        haveI : IsProbabilityMeasure rademacherLaw := by unfold rademacherLaw; infer_instance
        have hint : ∀ x, ∫ z, degenerateLoss x z ∂rademacherLaw = x 0 ^ 2 := by
          intro x
          rw [rademacherLaw, PMF.integral_eq_sum]
          simp [Fin.sum_univ_two, degenerateLoss, rademacherValue, PMF.uniformOfFintype_apply]
          ring
        have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := by
          intro x
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]
        have hcpt : IsCompact symmetricUnitInterval := by
          apply Metric.isCompact_of_isClosed_isBounded
          · exact isClosed_le (continuous_abs.comp (by fun_prop)) continuous_const
          · rw [Metric.isBounded_iff_subset_closedBall 0]
            refine ⟨1, fun x hx => ?_⟩
            simp only [Metric.mem_closedBall, dist_zero_right]
            rw [hnorm]
            exact hx
        have hclosed : IsClosed symmetricUnitInterval := hcpt.isClosed
        have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ symmetricUnitInterval := by
          simp [symmetricUnitInterval]
        have hrv : ∀ z : Fin 2, |rademacherValue z| ≤ 1 := by
          intro z; fin_cases z <;> norm_num [rademacherValue]
        have hcont : ∀ z, Continuous (fun x => degenerateLoss x z) := by
          intro z; unfold degenerateLoss; fun_prop
        refine ⟨⟨hcpt, measurable_const, fun _ => by norm_num, ?_⟩, ⟨?_, Or.inl hcpt⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro z x hx y hy
          have hx' : |x 0| ≤ 1 := hx
          have hy' : |y 0| ≤ 1 := hy
          have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
            rw [hnorm]; simp
          have e : degenerateLoss x z - degenerateLoss y z = (x 0 - y 0) * (x 0 + y 0 + rademacherValue z) := by
            unfold degenerateLoss; ring
          rw [e, abs_mul]
          have h3 : |x 0 + y 0 + rademacherValue z| ≤ 3 := by
            have := hrv z
            calc |x 0 + y 0 + rademacherValue z| ≤ |x 0| + |y 0| + |rademacherValue z| := by
                  have := abs_add_le (x 0 + y 0) (rademacherValue z)
                  have := abs_add_le (x 0) (y 0)
                  linarith
              _ ≤ 3 := by linarith
          calc |x 0 - y 0| * |x 0 + y 0 + rademacherValue z| ≤ ‖x - y‖ * 3 :=
                mul_le_mul hxy h3 (abs_nonneg _) (norm_nonneg _)
            _ = 3 * ‖x - y‖ := by ring
        · refine Filter.Eventually.of_forall (fun z => ⟨⟨fun x => ?_, 0, ?_⟩, ?_⟩)
          · unfold extendedLoss; split_ifs <;> simp
          · simp [extendedLoss, h0mem]
          · intro x y hy
            unfold extendedLoss at hy ⊢
            by_cases hx : x ∈ symmetricUnitInterval
            · rw [if_pos hx] at hy
              have hc : ContinuousAt (fun x => ((degenerateLoss x z : ℝ) : EReal)) x :=
                (continuous_coe_real_ereal.comp (hcont z)).continuousAt
              filter_upwards [hc.eventually (lt_mem_nhds hy)] with w hw
              split_ifs
              · exact hw
              · exact lt_of_lt_of_le hy le_top
            · filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with w hw
              rw [if_neg hw]
              rw [if_neg hx] at hy
              exact hy
        · intro x; exact measurable_of_finite _
        · exact integrable_const _
        · exact ⟨0, h0mem, Integrable.of_finite⟩
        · ext x
          simp only [GenEmpLik.Consistency.argminSet, hint,  Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, h⟩
            have := h 0 h0mem
            simp at this
            ext i
            fin_cases i
            simpa using this
          · rintro rfl
            exact ⟨h0mem, fun y _ => by simp; positivity⟩
        · have : degenerateLoss 0 = fun _ => 0 := by
            funext z; simp [degenerateLoss]
          rw [this]; exact variance_zero _
        · unfold GenEmpLik.Coverage.optimalValue
          apply IsLeast.csInf_eq
          refine ⟨⟨0, h0mem, by simp [hint]⟩, ?_⟩
          rintro _ ⟨y, _, rfl⟩
          simp only [hint]; positivity
      have hGG : gaussianReal 0 1 {x : ℝ | x ^ 2 < 1} = gaussianReal 0 1 {x : ℝ | x ^ 2 ≤ 1} ∧ (gaussianReal 0 1 {x : ℝ | x ^ 2 ≤ 1} < 1 - (1 / 2 : ℝ≥0∞) * gaussianReal 0 1 {x : ℝ | 1 ≤ x ^ 2} ∧ 1 - (1 / 2 : ℝ≥0∞) * gaussianReal 0 1 {x : ℝ | 1 ≤ x ^ 2} < 1) := by
        have hac := gaussianReal_absolutelyContinuous (0 : ℝ) (v := 1) one_ne_zero
        have hac' := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero
        have h0 : gaussianReal 0 1 {x : ℝ | x ^ 2 = 1} = 0 := by
          apply hac
          apply measure_mono_null (t := ({-1, 1} : Set ℝ))
          · intro x hx
            simp only [Set.mem_setOf_eq] at hx
            have : (x - 1) * (x + 1) = 0 := by ring_nf; linarith
            rcases mul_eq_zero.1 this with h | h
            · right; show x = 1; linarith
            · left; show x = -1; linarith
          · exact (Set.toFinite _).measure_zero _
        have hpos : gaussianReal 0 1 {x : ℝ | 1 < x ^ 2} ≠ 0 := by
          intro h
          have : volume {x : ℝ | 1 < x ^ 2} = 0 := hac' h
          have h2 : volume (Set.Ioi (1:ℝ)) = 0 := by
            apply measure_mono_null _ this
            intro x hx
            simp only [Set.mem_Ioi] at hx
            simp only [Set.mem_setOf_eq]; nlinarith
          simp at h2
        have hm1 : MeasurableSet {x : ℝ | x ^ 2 ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
        have hlt : gaussianReal 0 1 {x : ℝ | x ^ 2 < 1} = gaussianReal 0 1 {x : ℝ | x ^ 2 ≤ 1} := by
          refine le_antisymm (measure_mono (fun x (hx : x ^ 2 < 1) => show x ^ 2 ≤ 1 from le_of_lt hx)) ?_
          calc gaussianReal 0 1 {x : ℝ | x ^ 2 ≤ 1}
              ≤ gaussianReal 0 1 ({x : ℝ | x ^ 2 < 1} ∪ {x : ℝ | x ^ 2 = 1}) :=
                measure_mono (fun x hx => by
                  simp only [Set.mem_union, Set.mem_setOf_eq] at hx ⊢
                  exact lt_or_eq_of_le hx)
            _ ≤ _ := measure_union_le _ _
            _ = _ := by rw [h0, add_zero]
        have hge : gaussianReal 0 1 {x : ℝ | 1 ≤ x ^ 2} = gaussianReal 0 1 {x : ℝ | 1 < x ^ 2} := by
          refine le_antisymm ?_ (measure_mono (fun x (hx : 1 < x ^ 2) => show 1 ≤ x ^ 2 from le_of_lt hx))
          calc gaussianReal 0 1 {x : ℝ | 1 ≤ x ^ 2}
              ≤ gaussianReal 0 1 ({x : ℝ | 1 < x ^ 2} ∪ {x : ℝ | x ^ 2 = 1}) :=
                measure_mono (fun x hx => by
                  simp only [Set.mem_union, Set.mem_setOf_eq] at hx ⊢
                  rcases lt_or_eq_of_le hx with h | h
                  · exact Or.inl h
                  · exact Or.inr h.symm)
            _ ≤ _ := measure_union_le _ _
            _ = _ := by rw [h0, add_zero]
        have hcompl : {x : ℝ | 1 < x ^ 2} = {x : ℝ | x ^ 2 ≤ 1}ᶜ := by
          ext x; simp
        have hsum : gaussianReal 0 1 {x : ℝ | 1 < x ^ 2} = 1 - gaussianReal 0 1 {x : ℝ | x ^ 2 ≤ 1} := by
          rw [hcompl, prob_compl_eq_one_sub hm1]
        set a := gaussianReal 0 1 {x : ℝ | x ^ 2 ≤ 1} with ha
        have ha1 : a < 1 := by
          rw [hsum] at hpos
          exact lt_of_le_of_ne prob_le_one (fun h => hpos (by rw [h, tsub_self]))
        refine ⟨hlt, ?_⟩
        rw [hge, hsum]
        have hat : a ≠ ⊤ := ne_top_of_lt ha1
        lift a to NNReal using hat with t
        have ht : t < 1 := by exact_mod_cast ha1
        have e1 : (1 : ℝ≥0∞) - (t : ℝ≥0∞) = ((1 - t : NNReal) : ℝ≥0∞) := by simp
        have e2 : (1 / 2 : ℝ≥0∞) = ((1/2 : NNReal) : ℝ≥0∞) := by simp
        rw [e1, e2, ← ENNReal.coe_mul, ← ENNReal.coe_one, ← ENNReal.coe_sub]
        constructor
        · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
          rw [NNReal.coe_sub, NNReal.coe_mul, NNReal.coe_sub ht.le]
          · push_cast; have : (t:ℝ) < 1 := by exact_mod_cast ht
            linarith
          · rw [← NNReal.coe_le_coe]; rw [NNReal.coe_mul, NNReal.coe_sub ht.le]; push_cast
            have : (0:ℝ) ≤ t := t.2
            nlinarith
        · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
          rw [NNReal.coe_sub, NNReal.coe_mul, NNReal.coe_sub ht.le]
          · push_cast; have : (t:ℝ) < 1 := by exact_mod_cast ht
            linarith
          · rw [← NNReal.coe_le_coe]; rw [NNReal.coe_mul, NNReal.coe_sub ht.le]; push_cast
            have : (0:ℝ) ≤ t := t.2
            nlinarith
      have hCLT : Tendsto (fun n : ℕ => μ {ω | (∑ i ∈ Finset.range n, rademacherValue (ξ i ω)) ^ 2 < (n : ℝ)}) atTop
          (𝓝 (gaussianReal 0 1 {x : ℝ | x ^ 2 < 1})) := by
        haveI : IsProbabilityMeasure rademacherLaw := by unfold rademacherLaw; infer_instance
        have hRs : ∀ j : Fin 2, rademacherLaw.real {j} = 1 / 2 := by
          intro j
          rw [measureReal_def, rademacherLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            PMF.uniformOfFintype_apply]
          simp
        have hR0 : (∫ j, rademacherValue j ∂rademacherLaw) = 0 := by
          rw [integral_fintype Integrable.of_finite]
          simp only [hRs, Fin.sum_univ_two, rademacherValue, smul_eq_mul]
          norm_num
        have hR1 : (∫ j, rademacherValue j ^ 2 ∂rademacherLaw) = 1 := by
          rw [integral_fintype Integrable.of_finite]
          simp only [hRs, Fin.sum_univ_two, rademacherValue, smul_eq_mul]
          norm_num
        set X : ℕ → Ω → ℝ := fun k ω => rademacherValue (ξ k ω) with hX
        have hXm : ∀ k, Measurable (X k) := fun k => (measurable_of_finite rademacherValue).comp (hξmeas k)
        have hindep : iIndepFun X μ := hξindep.comp (fun _ => rademacherValue) (fun _ => measurable_of_finite _)
        have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := by
          intro i
          refine ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, ?_⟩
          show μ.map (rademacherValue ∘ ξ i) = μ.map (rademacherValue ∘ ξ 0)
          rw [← Measure.map_map (measurable_of_finite _) (hξmeas i),
            ← Measure.map_map (measurable_of_finite _) (hξmeas 0), hξlaw, hξlaw]
        have h0 : μ[X 0] = 0 := by
          show ∫ ω, rademacherValue (ξ 0 ω) ∂μ = 0
          rw [← integral_map (hξmeas 0).aemeasurable (measurable_of_finite _).aestronglyMeasurable, hξlaw]
          exact hR0
        have h1 : μ[X 0 ^ 2] = 1 := by
          show ∫ ω, rademacherValue (ξ 0 ω) ^ 2 ∂μ = 1
          rw [← integral_map (hξmeas 0).aemeasurable (f := fun j => rademacherValue j ^ 2)
            (measurable_of_finite _).aestronglyMeasurable, hξlaw]
          exact hR1
        have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
        have hclt := tendstoInDistribution_inv_sqrt_mul_sum hY h0 h1 hindep hident
        have hfr : gaussianReal 0 1 (frontier {x : ℝ | x ^ 2 < 1}) = 0 := by
          have : frontier {x : ℝ | x ^ 2 < 1} ⊆ {-1, 1} := by
            have h : {x : ℝ | x ^ 2 < 1} = Set.Ioo (-1) 1 := by
              ext x; simp [sq_lt_one_iff_abs_lt_one, abs_lt]
            rw [h, frontier_Ioo (by norm_num)]
          refine measure_mono_null this ?_
          exact gaussianReal_absolutelyContinuous 0 one_ne_zero ((Set.toFinite _).measure_zero _)
        have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto
          (E := {x : ℝ | x ^ 2 < 1}) (by simpa using hfr)
        simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at key
        refine (tendsto_congr' ?_).mp key
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n)
          (measurableSet_lt (by fun_prop) measurable_const)]
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_setOf_eq, hX]
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [mul_pow, inv_pow, Real.sq_sqrt hnpos.le, inv_mul_lt_iff₀ hnpos, mul_one]
      have hball : ∀ (n : ℕ), 1 ≤ n → ∀ (p : Fin n → ℝ),
          p ∈ GenEmpLik.Coverage.divergenceBall counterexampleGenerator 1 n ↔
            0 ≤ p ∧ ∑ i, p i = 1 ∧ ∑ i, ((n:ℝ) * p i - 1) ^ 2 ≤ 1 := by
        intro n hn p
        have hn' : (0:ℝ) < n := by exact_mod_cast hn
        have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ),
            ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
        simp only [GenEmpLik.Coverage.divergenceBall, PhiDivRobust.Counterpart.probUncertaintySet,
          PhiDivRobust.Counterpart.phiDiv, counterexampleGenerator, Set.mem_setOf_eq]
        have : ∑ i, (((1:ℝ) / n : ℝ) : EReal) * (((p i / (1 / n) - 1) ^ 2 : ℝ) : EReal)
            = ((∑ i, (1 / n) * (p i / (1 / n) - 1) ^ 2 : ℝ) : EReal) := by
          rw [hsum]; simp only [EReal.coe_mul]
        rw [this, EReal.coe_le_coe_iff]
        have h2 : ∑ i, (1 / (n:ℝ)) * (p i / (1 / n) - 1) ^ 2 = (∑ i, ((n:ℝ) * p i - 1) ^ 2) / (n:ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
          field_simp
        rw [h2, div_le_div_iff_of_pos_right hn']
      have hval : ∀ (n : ℕ) (z : Fin n → Fin 2) (p : Fin n → ℝ), ∑ i, p i = 1 →
          |∑ i, p i * rademacherValue (z i)| ≤ 2 →
          GenEmpLik.Coverage.empiricalOptimalValue symmetricUnitInterval degenerateLoss z p
            = -(∑ i, p i * rademacherValue (z i)) ^ 2 / 4 := by
        intro n z p hp hm
        set m := ∑ i, p i * rademacherValue (z i) with hmdef
        have hfun : ∀ x : EuclideanSpace ℝ (Fin 1),
            ∑ i, p i * degenerateLoss x (z i) = x 0 ^ 2 + x 0 * m := by
          intro x
          simp only [degenerateLoss, mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp, hmdef, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun i _ => ?_
            ring
        unfold GenEmpLik.Coverage.empiricalOptimalValue
        apply IsLeast.csInf_eq
        constructor
        · refine ⟨EuclideanSpace.single 0 (-m / 2), ?_, ?_⟩
          · simp only [symmetricUnitInterval, Set.mem_setOf_eq, EuclideanSpace.single_apply, if_true]

            rw [abs_le] at hm ⊢; constructor <;> linarith
          · simp only
            rw [hfun]
            simp only [EuclideanSpace.single_apply, if_true]
            ring
        · rintro _ ⟨x, hx, rfl⟩
          simp only
          rw [hfun]
          nlinarith [sq_nonneg (x 0 + m / 2)]
      have hkey : ∀ n : ℕ, 1 ≤ n → ∀ z : Fin n → Fin 2,
          (0 ≤ sSup (GenEmpLik.Coverage.confidenceSet symmetricUnitInterval degenerateLoss
              counterexampleGenerator 1 z) ↔ (∑ i, rademacherValue (z i)) ^ 2 < n) ∧
          sInf (GenEmpLik.Coverage.confidenceSet symmetricUnitInterval degenerateLoss
              counterexampleGenerator 1 z) ≤ 0 := by
        intro n hn z
        have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
        have hnpos : (0:ℝ) < n := by linarith
        obtain ⟨s, hsdef⟩ : ∃ s : Fin n → ℝ, s = fun i => rademacherValue (z i) := ⟨_, rfl⟩
        have hs : ∀ i, s i = 1 ∨ s i = -1 := by
          intro i
          rw [hsdef]; dsimp only
          rcases Fin.exists_fin_two.mp ⟨z i, rfl⟩ with h | h <;> rw [h] <;> norm_num [rademacherValue]
        have hs2 : ∀ i, s i ^ 2 = 1 := by
          intro i; rcases hs i with h | h <;> rw [h] <;> norm_num
        obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ i, s i := ⟨_, rfl⟩
        have hSS : ∑ i, s i ^ 2 = n := by simp [hs2]
        have hrs : (fun i => rademacherValue (z i)) = s := hsdef.symm
        have hrs' : ∑ i, rademacherValue (z i) = S := by rw [hSdef, hsdef]
        rw [hrs']
        obtain ⟨C, hC⟩ : ∃ C, C = GenEmpLik.Coverage.confidenceSet symmetricUnitInterval degenerateLoss
                counterexampleGenerator 1 z := ⟨_, rfl⟩
        rw [← hC]
        have hmem : ∀ v ∈ C, ∃ p : Fin n → ℝ, (0 ≤ p ∧ ∑ i, p i = 1 ∧ ∑ i, ((n:ℝ) * p i - 1) ^ 2 ≤ 1)
            ∧ v = -(∑ i, p i * s i) ^ 2 / 4 := by
          intro v hv
          rw [hC] at hv
          obtain ⟨p, hp, rfl⟩ := hv
          rw [hball n hn] at hp
          refine ⟨p, hp, ?_⟩
          have hps : ∑ i, p i * rademacherValue (z i) = ∑ i, p i * s i := by rw [hsdef]
          rw [← hps]
          apply hval n z p hp.2.1
          rw [hps]
          have hb : ∀ i, -p i ≤ p i * s i ∧ p i * s i ≤ p i := by
            intro i
            have := hp.1 i
            simp only [Pi.zero_apply] at this
            rcases hs i with h | h <;> rw [h] <;> constructor <;> linarith
          have h1 : ∑ i, -p i ≤ ∑ i, p i * s i := Finset.sum_le_sum fun i _ => (hb i).1
          have h2 : ∑ i, p i * s i ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => (hb i).2
          rw [Finset.sum_neg_distrib, hp.2.1] at h1
          rw [hp.2.1] at h2
          rw [abs_le]; constructor <;> linarith
        have hle : ∀ v ∈ C, v ≤ 0 := by
          intro v hv
          obtain ⟨p, -, rfl⟩ := hmem v hv
          nlinarith [sq_nonneg (∑ i, p i * s i)]
        have hne : C.Nonempty := by
          rw [hC]
          refine ⟨_, fun _ => 1 / n, ?_, rfl⟩
          rw [hball n hn]
          refine ⟨fun i => by simp only [Pi.zero_apply]; positivity, ?_, ?_⟩
          · simp; field_simp
          · have h1 : (n:ℝ) * (1 / n) = 1 := by field_simp
            simp only [h1, sub_self]; simp
        refine ⟨?_, Real.sInf_nonpos hle⟩
        obtain ⟨a, hadef⟩ : ∃ a : Fin n → ℝ, a = fun i => s i - S / n := ⟨_, rfl⟩
        have hA : ∑ i, a i = 0 := by
          simp only [hadef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          rw [← hSdef]
          field_simp; ring
        have hAS : ∑ i, a i * s i = n - S ^ 2 / n := by
          simp only [hadef, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, div_mul_eq_mul_div]
          simp only [pow_two] at hSS
          rw [hSS, ← Finset.sum_div, ← Finset.mul_sum, ← hSdef]; ring
        have hAA : ∑ i, a i ^ 2 = n - S ^ 2 / n := by
          have : ∀ i, a i ^ 2 = a i * s i - (S / n) * a i := by intro i; simp only [hadef]; ring
          simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hAS]; ring
        constructor
        · intro h0
          by_contra hlt
          push_neg at hlt
          -- every element ≤ -δ
          have hS2 : (1:ℝ) ≤ S ^ 2 := le_trans hnR hlt
          have hbound : ∀ v ∈ C, v ≤ -(1 / (16 * S ^ 2 * n ^ 2)) := by
            intro v hv
            obtain ⟨p, ⟨hp0, hp1, hpd⟩, rfl⟩ := hmem v hv
            set d : Fin n → ℝ := fun i => (n:ℝ) * p i - 1 with hddef
            have hd0 : ∑ i, d i = 0 := by
              simp only [hddef, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            set T := ∑ i, d i * s i with hTdef
            have hnm : (n:ℝ) * ∑ i, p i * s i = S + T := by
              have : ∀ i, (n:ℝ) * (p i * s i) = s i + d i * s i := by intro i; simp only [hddef]; ring
              rw [Finset.mul_sum, hTdef, hSdef, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => this i
            have hTa : T = ∑ i, d i * a i := by
              have : ∀ i, d i * a i = d i * s i - (S / n) * d i := by intro i; simp only [hadef]; ring
              simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hd0]; ring
            have hCS : T ^ 2 ≤ (∑ i, d i ^ 2) * ∑ i, a i ^ 2 := by
              rw [hTa]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
            have hAApos : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
            have hpd' : ∑ i, d i ^ 2 ≤ 1 := hpd
            have hT2 : T ^ 2 ≤ n - S ^ 2 / n := by
              rw [← hAA]
              calc T ^ 2 ≤ (∑ i, d i ^ 2) * ∑ i, a i ^ 2 := hCS
                _ ≤ 1 * ∑ i, a i ^ 2 := mul_le_mul_of_nonneg_right hpd' hAApos
                _ = ∑ i, a i ^ 2 := one_mul _
            have hSn : 1 ≤ S ^ 2 / n := by rw [le_div_iff₀ hnpos]; linarith
            have hT3 : T ^ 2 ≤ S ^ 2 - 1 := by linarith
            obtain ⟨m, hmdef⟩ : ∃ m, m = ∑ i, p i * s i := ⟨_, rfl⟩
            rw [← hmdef] at hnm ⊢
            have h1 : 1 ≤ ((n:ℝ) * m) * (S - T) := by
              rw [hnm]
              have e : (S + T) * (S - T) = S ^ 2 - T ^ 2 := by ring
              linarith
            have h2 : 1 ≤ ((n:ℝ) * m) ^ 2 * (S - T) ^ 2 := by
              have : ((n:ℝ) * m) ^ 2 * (S - T) ^ 2 = (((n:ℝ) * m) * (S - T)) ^ 2 := by ring
              rw [this]; exact one_le_pow₀ h1
            have h3 : (S - T) ^ 2 ≤ 4 * S ^ 2 := by
              linarith [sq_nonneg (S + T), show (S - T) ^ 2 = 2 * S ^ 2 + 2 * T ^ 2 - (S + T) ^ 2 by ring]
            have h4 : 1 ≤ 4 * S ^ 2 * n ^ 2 * m ^ 2 := by
              have := mul_le_mul_of_nonneg_left h3 (sq_nonneg ((n:ℝ) * m))
              have e : ((n:ℝ) * m) ^ 2 * (4 * S ^ 2) = 4 * S ^ 2 * n ^ 2 * m ^ 2 := by ring
              linarith
            have hpos : 0 < 16 * S ^ 2 * n ^ 2 := by positivity
            have : 1 / (16 * S ^ 2 * n ^ 2) * 4 ≤ m ^ 2 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
              linarith [show m ^ 2 * (16 * S ^ 2 * n ^ 2) = 4 * (4 * S ^ 2 * n ^ 2 * m ^ 2) by ring]
            linarith
          have := csSup_le hne hbound
          have hpos : 0 < 1 / (16 * S ^ 2 * (n:ℝ) ^ 2) := by positivity
          linarith
        · intro hlt
          -- integrality: S^2 (n+1) ≤ n^2
          have hint : S ^ 2 * (n + 1) ≤ (n:ℝ) ^ 2 := by
            obtain ⟨K, hK⟩ : ∃ K : ℤ, S = K := by
              refine ⟨∑ i, (2 * ((z i : ℕ) : ℤ) - 1), ?_⟩
              rw [hSdef, hsdef]; simp only [rademacherValue]; push_cast; rfl
            rw [hK] at hlt ⊢
            have : K ^ 2 < (n:ℤ) := by exact_mod_cast hlt
            have : K ^ 2 ≤ (n:ℤ) - 1 := by omega
            have : ((K:ℝ)) ^ 2 ≤ (n:ℝ) - 1 := by exact_mod_cast this
            have h5 := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ n + 1)
            have e : ((n:ℝ) - 1) * (n + 1) = n ^ 2 - 1 := by ring
            linarith
          have hnn : (n:ℝ) ≤ n ^ 2 := by
            have := mul_le_mul_of_nonneg_left hnR hnpos.le
            linarith [show (n:ℝ) * n = n ^ 2 by ring]
          have hden : 0 < (n:ℝ) ^ 2 - S ^ 2 := by linarith
          obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = -(n:ℝ) * S / ((n:ℝ) ^ 2 - S ^ 2) := ⟨_, rfl⟩
          obtain ⟨p, hpdef⟩ : ∃ p : Fin n → ℝ, p = fun i => (1 + c * a i) / n := ⟨_, rfl⟩
          have hp1 : ∑ i, p i = 1 := by
            simp only [hpdef, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hA,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp; ring
          have hnp : ∀ i, (n:ℝ) * p i - 1 = c * a i := by
            intro i; simp only [hpdef]; field_simp; ring
          have hpd : ∑ i, ((n:ℝ) * p i - 1) ^ 2 ≤ 1 := by
            simp only [hnp, mul_pow, ← Finset.mul_sum, hAA, hcdef]
            rw [div_pow]
            have e : (-(n:ℝ) * S) ^ 2 / ((n:ℝ) ^ 2 - S ^ 2) ^ 2 * ((n:ℝ) - S ^ 2 / n)
                = n * S ^ 2 / ((n:ℝ) ^ 2 - S ^ 2) := by
              field_simp
            rw [e, div_le_one hden]
            linarith [hint, show S ^ 2 * (n + 1) = n * S ^ 2 + S ^ 2 by ring]
          have hp0 : 0 ≤ p := by
            intro i
            have hsingle : ((n:ℝ) * p i - 1) ^ 2 ≤ ∑ j, ((n:ℝ) * p j - 1) ^ 2 :=
              Finset.single_le_sum (f := fun j => ((n:ℝ) * p j - 1) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            have hx := (sq_le_one_iff_abs_le_one _).mp (hsingle.trans hpd)
            have : 0 ≤ (n:ℝ) * p i := by linarith [(abs_le.mp hx).1]
            exact (mul_nonneg_iff_of_pos_left hnpos).mp this
          have hm0 : ∑ i, p i * s i = 0 := by
            have : ∀ i, p i * s i = (s i + c * (a i * s i)) / n := by
              intro i; simp only [hpdef]; ring
            have hc : c * ((n:ℝ) - S ^ 2 / n) = -S := by
              rw [hcdef]; field_simp [hden.ne']
            rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_div, Finset.sum_add_distrib,
              ← Finset.mul_sum, hAS, ← hSdef, hc]
            ring
          have h0C : (0:ℝ) ∈ C := by
            rw [hC]
            refine ⟨p, (hball n hn p).2 ⟨hp0, hp1, hpd⟩, ?_⟩
            have hm0' : ∑ i, p i * rademacherValue (z i) = 0 := by rw [← hm0, hsdef]
            rw [hval n z p hp1 (by rw [hm0']; norm_num), hm0']; ring
          exact le_csSup ⟨0, hle⟩ h0C
      have hinf : ∀ (n : ℕ) (z : Fin n → Fin 2), sInf (GenEmpLik.Coverage.confidenceSet
          symmetricUnitInterval degenerateLoss counterexampleGenerator 1 z) ≤ 0 := by
        intro n z
        apply Real.sInf_nonpos
        rintro _ ⟨p, -, rfl⟩
        apply Real.sInf_nonpos'
        exact ⟨0, ⟨0, by simp [symmetricUnitInterval], by simp [degenerateLoss]⟩, le_rfl⟩
      obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hopt⟩ := hBB
      refine ⟨hAA, hB1, hB2, hB3, hB4, hB5, hB6, hB7, ?_, ?_, hGG.2.1, hGG.2.2⟩
      · rw [← hGG.1]
        refine (tendsto_congr' ?_).mp hCLT
        filter_upwards [eventually_ge_atTop 1] with n hn
        congr 1
        ext ω
        simp only [Set.mem_setOf_eq, hopt]
        rw [(hkey n hn _).1, Fin.sum_univ_eq_sum_range (fun i => rademacherValue (ξ i ω)) n]
      · have hone : ∀ n : ℕ, μ {ω | sInf (GenEmpLik.Coverage.confidenceSet symmetricUnitInterval
            degenerateLoss counterexampleGenerator 1 (fun i : Fin n => ξ i ω)) ≤
              GenEmpLik.Coverage.optimalValue symmetricUnitInterval degenerateLoss rademacherLaw} = 1 := by
          intro n
          have hset : {ω | sInf (GenEmpLik.Coverage.confidenceSet symmetricUnitInterval
            degenerateLoss counterexampleGenerator 1 (fun i : Fin n => ξ i ω)) ≤
              GenEmpLik.Coverage.optimalValue symmetricUnitInterval degenerateLoss rademacherLaw} = Set.univ := by
            ext ω
            simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, hopt]
            exact hinf n _
          rw [hset, measure_univ]
        simp only [hone]
        exact tendsto_const_nhds
