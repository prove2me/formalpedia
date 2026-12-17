-- Prove2me | solution 1 for PrivPrivSPA.frontier_value_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:59:13.130769+00:00
-- url     : https://prove2.me/submissions/52f9369f-f60a-4bf5-9ec6-c6f303efbd4b

import Theorems.hex_84.hex_f5.Thm_PrivPrivSPA_modifiedPrior_eq_max_law
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}
private lemma perm_prior (P : SymPrior N) (e : Equiv.Perm (Fin N)) :
    P.law.map (fun v => v ∘ e) = P.law := by
  classical
  have hm : Measurable (fun v : Fin N → ℝ => v ∘ e) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  unfold SymPrior.law
  rw [PMF.toMeasure_map _ _ hm]
  congr 1
  ext v
  rw [PMF.map_apply, tsum_eq_single (v ∘ e.symm)]
  · simp only [Function.comp_def,Equiv.symm_apply_apply,if_true]
    exact P.symm e.symm v
  · intro w hw
    rw [if_neg]
    intro hc
    apply hw
    subst v
    ext i
    simp
private lemma weight_perm (e : Equiv.Perm (Fin N)) (v : Fin N → ℝ) (i : Fin N) :
    tieWeight i (v ∘ e) = tieWeight (e i) v := by
  classical
  have hm : maxv (v ∘ e) = maxv v := e.iSup_comp
  have hc : numMax (v ∘ e) = numMax v := by
    unfold numMax
    apply Finset.card_bij (fun j _ => e j)
    · simp [hm]
    · intro _ _ _ _ h
      exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply _⟩
      simpa [hm] using hj
  simp [tieWeight,hm,hc]

private lemma weight_meas (i : Fin N) : Measurable (tieWeight i) := by
  classical
  have hm : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  have he (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) hm
  have hc : Measurable (fun v : Fin N → ℝ => (numMax v : ℝ≥0∞)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (he j) measurable_const measurable_const
  exact hc.inv.ite (he i) measurable_const

private lemma weight_total [Nonempty (Fin N)] (v : Fin N → ℝ) : ∑ i, tieWeight i v = 1 := by
  classical
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := v)
  have hn : numMax v ≠ 0 := (Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩).ne'
  simp only [tieWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)

private lemma weight_mass (P : SymPrior N) (i : Fin N) :
    ∫⁻ v, tieWeight i v ∂P.law = (N : ℝ≥0∞)⁻¹ := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  let : IsProbabilityMeasure P.law := by unfold SymPrior.law; infer_instance
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt i.pos)
  have he (j : Fin N) : ∫⁻ v, tieWeight j v ∂P.law = ∫⁻ v, tieWeight i v ∂P.law := by
    let e := Equiv.swap i j
    have h := lintegral_map (weight_meas i) (measurable_pi_lambda _ (fun k : Fin N => measurable_pi_apply (e k)))
      (μ := P.law)
    rw [show (fun (a : Fin N → ℝ) k => a (e k)) = (fun a => a ∘ e) from rfl, perm_prior] at h
    change _ = ∫⁻ v, tieWeight i (v ∘ e) ∂P.law at h
    simpa only [weight_perm, e, Equiv.swap_apply_left] using h.symm
  have hsum : (N : ℝ≥0∞) * (∫⁻ v, tieWeight i v ∂P.law) = 1 := by
    calc
      _ = ∑ j : Fin N, ∫⁻ v, tieWeight j v ∂P.law := by simp [he]
      _ = ∫⁻ v, ∑ j, tieWeight j v ∂P.law := (lintegral_finsetSum _ fun j _ => weight_meas j).symm
      _ = _ := by simp [weight_total]
  calc
    _ = (N : ℝ≥0∞)⁻¹ * (N * ∫⁻ v, tieWeight i v ∂P.law) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hn (by simp),one_mul]
    _ = _ := by rw [hsum,mul_one]


private lemma tie_prob (P : SymPrior N) (i : Fin N) : IsProbabilityMeasure (tieWeightedLaw P i) := by
  constructor
  simp [tieWeightedLaw,Measure.smul_apply,withDensity_apply,weight_mass,ENNReal.mul_inv_cancel,
    show (N:ℝ≥0∞) ≠ 0 by exact_mod_cast (Nat.ne_of_gt i.pos)]
private lemma tie_ae (P : SymPrior N) (i : Fin N) :
    ∀ᵐ v ∂tieWeightedLaw P i, v i = maxv v ∧ v ∈ P.pmf.support := by
  classical
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (weight_meas i)).mpr
  have h : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  filter_upwards [h] with v hv hn
  exact ⟨by by_contra h; simp [tieWeight,h] at hn,hv⟩

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.CommonOrSinglePositive)
    (hnc : ¬ ∀ v ∈ P.pmf.support, ∀ i j, v i = v j) :
    ∃ (q c d : ℝ) (C : Measure (Fin N → ℝ)) (D : Fin N → Measure (Fin N → ℝ)),
      IsProbabilityMeasure C ∧ (∀ i, IsProbabilityMeasure (D i)) ∧
      0 ≤ q ∧ q < 1 ∧ 0 ≤ c ∧ c ≤ P.vbar ∧ 0 < d ∧ d ≤ P.vbar ∧
      P.welMax = q*c+(1-q)*d ∧
      (∀ i, tieWeightedLaw P i = ENNReal.ofReal q • C + ENNReal.ofReal (1-q) • D i) ∧
      (∀ᵐ v ∂C, (∀ i j, v i = v j) ∧ ∀ i, v i ∈ Set.Icc 0 P.vbar) ∧
      (∀ i, ∫ v, v i ∂C = c) ∧
      (∀ i, ∀ᵐ v ∂D i, (0 < v i ∧ v i ≤ P.vbar) ∧ ∀ j ≠ i, v j = 0) ∧
      (∀ i, ∫ v, v i ∂D i = d) := by
  classical
  let k : Fin N := ⟨0,by omega⟩
  let : Nonempty (Fin N) := ⟨k⟩
  let : IsProbabilityMeasure P.law := by dsimp [SymPrior.law]; infer_instance
  let T := {v : Fin N → ℝ | ∀ i j, v i = v j}
  have hT : MeasurableSet T := by
    simp only [T,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  have tval {v : Fin N → ℝ} (hv : v ∈ T) (i : Fin N) : v i = maxv v := by
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := v)
    exact (hv i j).trans hj
  have hWt {v : Fin N → ℝ} (hv : v ∈ T) (i : Fin N) : tieWeight i v = (N:ℝ≥0∞)⁻¹ := by
    simp [tieWeight,tval hv,numMax]
  have hn : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let M := P.law.restrict T
  have hM (i : Fin N) : (tieWeightedLaw P i).restrict T = M := by
    ext A hA
    rw [Measure.restrict_apply hA,show M A = P.law (A ∩ T) from Measure.restrict_apply hA]
    simp only [tieWeightedLaw,weight_mass,inv_inv,Measure.smul_apply,withDensity_apply _ (hA.inter hT)]
    have hl : ∫⁻ v in A ∩ T, tieWeight i v ∂P.law = ∫⁻ _ in A ∩ T, (N:ℝ≥0∞)⁻¹ ∂P.law :=
      setLIntegral_congr_fun (hA.inter hT) fun v hv => hWt hv.2 i
    rw [hl,lintegral_const,Measure.restrict_apply_univ,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hn (by simp),one_mul]
  let Q := P.law T
  have hQfin : Q ≠ ∞ := measure_ne_top _ _
  have hQlt : Q < 1 := by
    have hnon : P.law Tᶜ ≠ 0 := by
      push Not at hnc
      obtain ⟨v,hv,i,j,hij⟩ := hnc
      intro hz
      have H := measure_mono_null (Set.singleton_subset_iff.mpr (show v ∈ Tᶜ from fun h => hij (h i j))) hz
      exact hv ((P.pmf.toMeasure_apply_singleton v (measurableSet_singleton v)).symm.trans H)
    refine lt_of_le_of_ne (prob_le_one) (fun he => hnon ?_)
    rw [prob_compl_eq_one_sub hT,show P.law T = 1 from he,tsub_self]
  let q := Q.toReal
  have hq : ENNReal.ofReal q = Q := ENNReal.ofReal_toReal hQfin
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q < 1 := by
    change Q.toReal < 1
    simpa using (ENNReal.toReal_lt_toReal hQfin ENNReal.one_ne_top).mpr hQlt
  let A := ENNReal.ofReal (1-q)
  have hA : A ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq1)).ne'
  have hAQ : A = 1-Q := by simp [A,ENNReal.ofReal_sub 1 hq0,hq]
  let M' (i : Fin N) := (tieWeightedLaw P i).restrict Tᶜ
  have hmass (i : Fin N) : M' i Set.univ = A := by
    let : IsProbabilityMeasure (tieWeightedLaw P i) := tie_prob P i
    have he := congrArg (fun z : Measure (Fin N → ℝ) => z Set.univ) (hM i)
    simp only [Measure.restrict_apply_univ,M] at he
    simp [M',prob_compl_eq_one_sub hT,he,hAQ,Q]
  let C : Measure (Fin N → ℝ) := if Q=0 then Measure.dirac 0 else Q⁻¹ • M
  let D (i : Fin N) := A⁻¹ • M' i
  have hcprob : IsProbabilityMeasure C := by
    by_cases h : Q=0
    · simp [C,h]; infer_instance
    · constructor
      simp [C,h,Measure.smul_apply,M,Q,ENNReal.inv_mul_cancel h hQfin]
  have hdprob (i : Fin N) : IsProbabilityMeasure (D i) := by
    constructor
    simp [D,Measure.smul_apply,hmass,ENNReal.inv_mul_cancel hA (ENNReal.ofReal_ne_top)]
  have hMC : Q • C = M := by
    by_cases h : Q=0
    · have he : M = 0 := Measure.measure_univ_eq_zero.mp (by simpa [M] using h)
      simp [h,he]
    · simp [C,h,smul_smul,ENNReal.mul_inv_cancel h hQfin]
  have hMD (i : Fin N) : A • D i = M' i := by simp [D,smul_smul,ENNReal.mul_inv_cancel hA ENNReal.ofReal_ne_top]
  have hsplit (i : Fin N) : tieWeightedLaw P i = ENNReal.ofReal q • C + A • D i := by
    rw [hq,hMC,hMD,← hM i,Measure.restrict_add_restrict_compl hT]
  have hbs : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  have hcAE : ∀ᵐ v ∂C, (∀ i j, v i = v j) ∧ ∀ i, v i ∈ Set.Icc 0 P.vbar := by
    by_cases h : Q=0
    · simp [C,h,Set.mem_Icc,(P.V_subset P.vbar_isGreatest.1).1]
    · rw [show C = Q⁻¹ • M by simp [C,h]]
      apply Measure.ae_smul_measure
      filter_upwards [ae_restrict_mem hT,ae_restrict_of_ae hbs] with v ht hv
      exact ⟨ht,fun i => ⟨(P.V_subset (P.support_subset _ hv i)).1,P.vbar_isGreatest.2 (P.support_subset _ hv i)⟩⟩
  have hdAE (i : Fin N) : ∀ᵐ v ∂D i, (0 < v i ∧ v i ≤ P.vbar) ∧ ∀ j ≠ i, v j = 0 := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem hT.compl,ae_restrict_of_ae (tie_ae P i)] with v ht hv
    obtain ⟨j,hpos,hzero⟩ := (hP v hv.2).resolve_left ht
    have he : i=j := by
      by_contra hn
      have hl := le_ciSup (Finite.bddAbove_range v) j
      change v j ≤ maxv v at hl
      rw [← hv.1,hzero i hn] at hl
      linarith
    subst j
    exact ⟨⟨hpos,P.vbar_isGreatest.2 (P.support_subset _ hv.2 i)⟩,hzero⟩
  let c := ∫ v, v k ∂C
  let d := ∫ v, v k ∂D k
  have hcInt (i : Fin N) : Integrable (fun v : Fin N → ℝ => v i) C := (integrable_const P.vbar).mono'
    (measurable_pi_apply i).aestronglyMeasurable (hcAE.mono fun _ h => (Real.norm_of_nonneg (h.2 i).1).trans_le (h.2 i).2)
  have hdInt (i : Fin N) : Integrable (fun v : Fin N → ℝ => v i) (D i) := (integrable_const P.vbar).mono'
    (measurable_pi_apply i).aestronglyMeasurable ((hdAE i).mono fun _ h => (Real.norm_of_nonneg h.1.1.le).trans_le h.1.2)
  have hcEq (i : Fin N) : ∫ v, v i ∂C = c := integral_congr_ae (hcAE.mono fun _ h => h.1 i k)
  have hμ (i : Fin N) : ∫ v, v i ∂tieWeightedLaw P i = P.welMax := by
    have hg : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
    have he := modifiedPrior_eq_max_law hN P i
    unfold modifiedPrior at he
    calc
      _ = ∫ x, id x ∂(tieWeightedLaw P i).map (Function.eval i) := (integral_map (μ := tieWeightedLaw P i) (φ := fun v => v i) (f := id) (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = P.welMax := by rw [he, integral_map hg.aemeasurable measurable_id.aestronglyMeasurable]; rfl
  have hcalc (i : Fin N) : q*c+(1-q)*(∫ v, v i ∂D i) = P.welMax := by
    rw [← hμ i,hsplit i,integral_add_measure ((hcInt i).smul_measure ENNReal.ofReal_ne_top)
      ((hdInt i).smul_measure ENNReal.ofReal_ne_top)]
    simp [integral_smul_measure,A,ENNReal.toReal_ofReal hq0,ENNReal.toReal_ofReal (sub_nonneg.mpr hq1.le),hcEq]
  have hdEq (i : Fin N) : ∫ v, v i ∂D i = d :=
    (mul_left_cancel₀ (sub_ne_zero.mpr hq1.ne') (add_left_cancel ((hcalc i).trans (hcalc k).symm)))
  refine ⟨q,c,d,C,D,hcprob,hdprob,hq0,hq1,integral_nonneg_of_ae (hcAE.mono fun _ h => (h.2 k).1),?_,?_,?_,
    (hcalc k).symm,hsplit,hcAE,hcEq,hdAE,hdEq⟩
  · simpa [c] using integral_mono_ae (hcInt k) (integrable_const P.vbar) (hcAE.mono fun _ h => (h.2 k).2)
  · apply lt_of_le_of_ne (integral_nonneg_of_ae ((hdAE k).mono fun _ h => h.1.1.le))
    intro h
    have hz := (integral_eq_zero_iff_of_nonneg_ae ((hdAE k).mono fun _ H => H.1.1.le) (hdInt k)).mp h.symm
    obtain ⟨v,hv,he⟩ := ((hdAE k).and hz).exists
    exact hv.1.1.ne' he
  · simpa [d] using integral_mono_ae (hdInt k) (integrable_const P.vbar) ((hdAE k).mono fun _ h => h.1.2)
