-- Prove2me | solution 1 for UnstructuredDemand.S.stable_of_charFun
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:37:31.126818+00:00
-- url     : https://prove2.me/submissions/9e14c986-2cbe-44c9-b99f-a5f398886fcf

import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.S
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
/-- Points of continuity of a monotone function are dense. -/
lemma exists_cont_Ioo {f : ℝ → ℝ≥0∞} (hf : Monotone f) {a b : ℝ} (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ ContinuousAt f x := by
  by_contra hcon
  push Not at hcon
  have hsub : Set.Ioo a b ⊆ {x | ¬ ContinuousAt f x} := fun x hx => hcon x hx.1 hx.2
  have hc : (Set.Ioo a b).Countable := hf.countable_not_continuousAt.mono hsub
  have := hc.measure_zero (MeasureTheory.volume)
  rw [Real.volume_Ioo] at this
  simp at this; linarith
lemma measure_eq_zero_of_cont (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → ℝ)
    (hZ : Measurable Z) (z : ℝ) (hc : ContinuousAt (fun y : ℝ ↦ μ {ω | Z ω ≤ y}) z) :
    μ {ω | Z ω = z} = 0 := by
  have ht : Tendsto (fun k : ℕ => μ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)}) atTop
      (𝓝 (μ {ω | Z ω ≤ z})) := by
    have h1 : Tendsto (fun k : ℕ => z - 1 / ((k : ℝ) + 1)) atTop (𝓝 z) := by
      have := (tendsto_const_nhds (x := z)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    exact hc.tendsto.comp h1
  have hle : ∀ k : ℕ, μ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)} + μ {ω | Z ω = z} ≤ μ {ω | Z ω ≤ z} := by
    intro k
    rw [← measure_union]
    · apply measure_mono
      rintro ω (h | h)
      · simp only [Set.mem_ofPred_eq] at h ⊢
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · simp only [Set.mem_ofPred_eq] at h ⊢; exact h.le
    · rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · exact hZ (measurableSet_singleton z)
  have hlim : μ {ω | Z ω ≤ z} + μ {ω | Z ω = z} ≤ μ {ω | Z ω ≤ z} :=
    le_of_tendsto' (ht.add_const _) hle
  have hfin : μ {ω | Z ω ≤ z} ≠ ∞ := measure_ne_top _ _
  by_contra hne
  have : μ {ω | Z ω ≤ z} < μ {ω | Z ω ≤ z} + μ {ω | Z ω = z} :=
    ENNReal.lt_add_right hfin hne
  exact absurd hlim (not_le.2 this)
/-- Core of Slutsky, with the stable convergence hypothesis unfolded. -/
lemma slutsky_core (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hZ : Measurable Z)
    (hXY : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ {w | η ≤ |Y n w - X n w|}) atTop (𝓝 0))
    (A : Set Ω) (hA : MeasurableSet A)
    (hconv : ∀ z : ℝ, ContinuousAt (fun y : ℝ ↦ μ {ω | Z ω ≤ y}) z →
        Tendsto (fun n ↦ μ (A ∩ {ω | X n ω ≤ z})) atTop (𝓝 (μ (A ∩ {ω | Z ω ≤ z}))))
    (z : ℝ) (hz : ContinuousAt (fun y : ℝ ↦ μ {ω | Z ω ≤ y}) z) :
    Tendsto (fun n ↦ μ (A ∩ {ω | Y n ω ≤ z})) atTop (𝓝 (μ (A ∩ {ω | Z ω ≤ z}))) := by
  set F : ℝ → ℝ≥0∞ := fun y => μ {ω | Z ω ≤ y} with hF
  have hFm : Monotone F := fun a b hab => measure_mono fun ω (h : Z ω ≤ a) => le_trans h hab
  have hmeas : ∀ y, MeasurableSet (A ∩ {ω | Z ω ≤ y}) := fun y => hA.inter (hZ measurableSet_Iic)
  set L := μ (A ∩ {ω | Z ω ≤ z})
  have hLfin : L ≠ ∞ := measure_ne_top _ _
  rw [tendsto_order]
  constructor
  ·
    intro a ha
    have hnull : μ {ω | Z ω = z} = 0 := measure_eq_zero_of_cont μ Z hZ z hz
    have hlt : Tendsto (fun k : ℕ => μ (A ∩ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)})) atTop
        (𝓝 (μ (⋃ k : ℕ, A ∩ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)}))) := by
      apply tendsto_measure_iUnion_atTop
      intro i j hij ω hω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
      refine ⟨hω.1, ?_⟩
      have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hij 1
      linarith [hω.2]
    have hU : μ (⋃ k : ℕ, A ∩ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)}) = L := by
      apply le_antisymm
      · apply measure_mono
        intro ω hω
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith [hk.2]
      · calc L ≤ μ ((⋃ k : ℕ, A ∩ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)}) ∪ {ω | Z ω = z}) := by
              apply measure_mono
              intro ω hω
              rcases eq_or_lt_of_le (show Z ω ≤ z from hω.2) with h | h
              · exact Or.inr h
              · left
                obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
                exact Set.mem_iUnion.2 ⟨k, hω.1, by
                  show Z ω ≤ z - 1 / ((k : ℝ) + 1); linarith⟩
          _ ≤ _ + μ {ω | Z ω = z} := measure_union_le _ _
          _ = _ := by rw [hnull, add_zero]
    rw [hU] at hlt
    obtain ⟨k, hk⟩ := (hlt.eventually (lt_mem_nhds ha)).exists
    have hkpos : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨z1, hz1a, hz1b, hz1c⟩ := exists_cont_Ioo hFm (show z - 1 / ((k : ℝ) + 1) < z by linarith)
    have hm1 : a < μ (A ∩ {ω | Z ω ≤ z1}) := by
      refine lt_of_lt_of_le hk (measure_mono (μ := μ) ?_)
      intro ω hω
      exact ⟨hω.1, show Z ω ≤ z1 from le_trans (show Z ω ≤ _ from hω.2) hz1a.le⟩
    obtain ⟨c, hac, hcm⟩ := exists_between hm1
    have h1 := (hconv z1 hz1c).eventually (lt_mem_nhds hcm)
    have hca : (0 : ℝ≥0∞) < c - a := tsub_pos_of_lt hac
    have h2 := (hXY (z - z1) (sub_pos.2 hz1b)).eventually (gt_mem_nhds hca)
    filter_upwards [h1, h2] with n hn1 hn2
    by_contra hcon
    push Not at hcon
    have hsub : A ∩ {ω | X n ω ≤ z1} ⊆ (A ∩ {ω | Y n ω ≤ z}) ∪ {w | z - z1 ≤ |Y n w - X n w|} := by
      intro ω hω
      by_cases h : Y n ω ≤ z
      · exact Or.inl ⟨hω.1, h⟩
      · right
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω h ⊢
        rw [abs_of_pos (by linarith [hω.2])]
        linarith [hω.2]
    have := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
    have : c < a + (c - a) := lt_of_lt_of_le hn1 (this.trans (add_le_add hcon hn2.le))
    rw [add_tsub_cancel_of_le hac.le] at this
    exact lt_irrefl _ this
  ·
    intro b hb
    have hdec : Tendsto (fun k : ℕ => μ (A ∩ {ω | Z ω ≤ z + 1 / ((k : ℝ) + 1)})) atTop
        (𝓝 (μ (⋂ k : ℕ, A ∩ {ω | Z ω ≤ z + 1 / ((k : ℝ) + 1)}))) := by
      apply tendsto_measure_iInter_atTop
      · exact fun k => (hmeas _).nullMeasurableSet
      · intro i j hij ω hω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
        refine ⟨hω.1, ?_⟩
        have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hij 1
        linarith [hω.2]
      · exact ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ k : ℕ, A ∩ {ω | Z ω ≤ z + 1 / ((k : ℝ) + 1)}) = A ∩ {ω | Z ω ≤ z} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨(h 0).1, ?_⟩
        by_contra hc
        push Not at hc
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
        linarith [(h k).2]
      · rintro ⟨h1, h2⟩ k
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨h1, by linarith⟩
    rw [hI] at hdec
    obtain ⟨k, hk⟩ := (hdec.eventually (gt_mem_nhds hb)).exists
    have hkpos : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨z2, hz2a, hz2b, hz2c⟩ := exists_cont_Ioo hFm (show z < z + 1 / ((k : ℝ) + 1) by linarith)
    have hm2 : μ (A ∩ {ω | Z ω ≤ z2}) < b := by
      refine lt_of_le_of_lt (measure_mono (μ := μ) ?_) hk
      intro ω hω
      exact ⟨hω.1, show Z ω ≤ _ from le_trans (show Z ω ≤ z2 from hω.2) hz2b.le⟩
    obtain ⟨c, hmc, hcb⟩ := exists_between hm2
    have h1 := (hconv z2 hz2c).eventually (gt_mem_nhds hmc)
    have hbc : (0 : ℝ≥0∞) < b - c := tsub_pos_of_lt hcb
    have h2 := (hXY (z2 - z) (sub_pos.2 hz2a)).eventually (gt_mem_nhds hbc)
    filter_upwards [h1, h2] with n hn1 hn2
    have hsub : A ∩ {ω | Y n ω ≤ z} ⊆ (A ∩ {ω | X n ω ≤ z2}) ∪ {w | z2 - z ≤ |Y n w - X n w|} := by
      intro ω hω
      by_cases h : X n ω ≤ z2
      · exact Or.inl ⟨hω.1, h⟩
      · right
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω h ⊢
        rw [abs_of_neg (by linarith [hω.2])]
        linarith [hω.2]
    calc μ (A ∩ {ω | Y n ω ≤ z}) ≤ _ := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
      _ < c + (b - c) := ENNReal.add_lt_add hn1 hn2
      _ = b := add_tsub_cancel_of_le hcb.le
lemma littleO_one_iff (μ : Measure Ω) (R : ℕ → Ω → ℝ)
    (h : StochLittleO μ R (fun _ => 1)) :
    ∀ η : ℝ, 0 < η → Tendsto (fun n => μ {w | η ≤ |R n w|}) atTop (𝓝 0) := by
  intro η hη
  have := (tendstoInMeasure_iff_dist.1 h) η hη
  simpa [Real.dist_eq] using this
/-- (S3) Slutsky for eventwise stable convergence with outer-probability remainders. -/
theorem stable_slutsky (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hXY : StochLittleO μ (fun n w => Y n w - X n w) (fun _ => 1))
    (ℳ : MeasurableSpace Ω) (h : StableInDistribution_v2 μ ℳ X Z) :
    StableInDistribution_v2 μ ℳ Y Z := by
  obtain ⟨hℳ, hZ, hconv⟩ := h
  refine ⟨hℳ, hZ, fun z hz A hA => ?_⟩
  exact slutsky_core (mΩ := mΩ) μ X Y Z hZ (littleO_one_iff (mΩ := mΩ) μ _ hXY) A (hℳ A hA)
    (fun z' hz' => hconv z' hz' A hA) z hz
end UnstructuredDemand.S
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.S
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
lemma norm_cexp_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x
lemma gauss_cexp (s : ℝ) :
    ∫ g, Complex.exp (((s * g : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
      ((Real.exp (-(s ^ 2) / 2) : ℝ) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) s
  rw [charFun_apply_real] at h
  convert h using 1
  · congr 1; funext g; push_cast; ring_nf
  · rw [Complex.ofReal_exp]; congr 1; push_cast; ring
/-- The mixed Gaussian characteristic function under independence. -/
lemma mixed_cexp (ν : Measure Ω) [IsProbabilityMeasure ν] (G : Ω → ℝ) (hG : Measurable G)
    (hGlaw : ν.map G = gaussianReal 0 1) (v : Ω → ℝ) (hv : Measurable v)
    (hv0 : ∀ w, 0 ≤ v w) (hind : IndepFun v G ν) (t : ℝ) :
    ∫ w, Complex.exp (((t * (Real.sqrt (v w) * G w) : ℝ) : ℂ) * Complex.I) ∂ν =
      ∫ w, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂ν := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hv.aemeasurable hG.aemeasurable).1 hind
  set F : ℝ × ℝ → ℂ := fun p => Complex.exp (((t * (Real.sqrt p.1 * p.2) : ℝ) : ℂ) * Complex.I)
    with hFdef
  have hF : Continuous F := by
    simp only [hFdef]; fun_prop
  have hFint : Integrable F ((ν.map v).prod (gaussianReal 0 1)) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      simp only [hFdef, norm_cexp_I, le_refl])
  have hH : Continuous (fun a : ℝ => ((Real.exp (-((t * Real.sqrt a) ^ 2) / 2) : ℝ) : ℂ)) := by
    fun_prop
  calc ∫ w, Complex.exp (((t * (Real.sqrt (v w) * G w) : ℝ) : ℂ) * Complex.I) ∂ν
      = ∫ p, F p ∂(ν.map (fun w => (v w, G w))) := by
        rw [integral_map (hv.prodMk hG).aemeasurable hF.aestronglyMeasurable]
    _ = ∫ p, F p ∂((ν.map v).prod (gaussianReal 0 1)) := by rw [hprod, hGlaw]
    _ = ∫ a, ∫ g, F (a, g) ∂(gaussianReal 0 1) ∂(ν.map v) := integral_prod F hFint
    _ = ∫ a, ((Real.exp (-((t * Real.sqrt a) ^ 2) / 2) : ℝ) : ℂ) ∂(ν.map v) := by
        congr 1; funext a
        rw [← gauss_cexp (t * Real.sqrt a)]
        congr 1; funext g
        simp only [hFdef]; congr 2; push_cast; ring
    _ = ∫ w, ((Real.exp (-((t * Real.sqrt (v w)) ^ 2) / 2) : ℝ) : ℂ) ∂ν := by
        rw [integral_map hv.aemeasurable hH.aestronglyMeasurable]
    _ = ∫ w, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂ν := by
        congr 1; funext w
        rw [mul_pow, Real.sq_sqrt (hv0 w), mul_comm (t ^ 2)]
/-- Law of `G` and independence under the conditional measure on an `ℳ`-event. -/
lemma cond_facts (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (hA0 : μ A ≠ 0) (G : Ω → ℝ) (hG : Measurable G) (hGlaw : μ.map G = gaussianReal 0 1)
    (v : Ω → ℝ) (hv : Measurable v)
    (hind : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
      μ ((A ∩ v ⁻¹' s) ∩ G ⁻¹' t) = μ (A ∩ v ⁻¹' s) * μ (G ⁻¹' t)) :
    (μ[|A]).map G = gaussianReal 0 1 ∧ IndepFun v G (μ[|A]) := by
  have hAtop : μ A ≠ ∞ := measure_ne_top _ _
  have hG' : ∀ t : Set ℝ, MeasurableSet t → μ[G ⁻¹' t | A] = μ (G ⁻¹' t) := by
    intro t ht
    rw [cond_apply hA]
    have := hind Set.univ t MeasurableSet.univ ht
    simp only [Set.preimage_univ, Set.inter_univ] at this
    rw [this, ← mul_assoc, ENNReal.inv_mul_cancel hA0 hAtop, one_mul]
  constructor
  · ext B hB
    rw [Measure.map_apply hG hB, hG' B hB, ← Measure.map_apply hG hB, hGlaw]
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [hG' t ht, cond_apply hA, cond_apply hA, ← Set.inter_assoc, hind s t hs ht, mul_assoc]
lemma setIntegral_eq_smul_cond (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω)
    (hA0 : μ A ≠ 0) (f : Ω → ℂ) :
    ∫ w in A, f w ∂μ = (μ A).toReal • ∫ w, f w ∂(μ[|A]) := by
  have hAtop : μ A ≠ ∞ := measure_ne_top _ _
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_smul, ENNReal.toReal_inv,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hA0, hAtop⟩), one_smul]
/-- The mixed-Gaussian identity on one event. -/
lemma mixed_on (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (G : Ω → ℝ) (hG : Measurable G) (hGlaw : μ.map G = gaussianReal 0 1)
    (v : Ω → ℝ) (hv : Measurable v) (hv0 : ∀ w, 0 ≤ v w)
    (hind : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
      μ ((A ∩ v ⁻¹' s) ∩ G ⁻¹' t) = μ (A ∩ v ⁻¹' s) * μ (G ⁻¹' t)) (t : ℝ) :
    ∫ w in A, Complex.exp (((t * (Real.sqrt (v w) * G w) : ℝ) : ℂ) * Complex.I) ∂μ =
      ∫ w in A, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ := by
  by_cases hA0 : μ A = 0
  · rw [Measure.restrict_eq_zero.2 hA0]; simp
  haveI := cond_isProbabilityMeasure (μ := μ) hA0
  obtain ⟨hlaw, hi⟩ := cond_facts μ A hA hA0 G hG hGlaw v hv hind
  rw [setIntegral_eq_smul_cond μ A hA0, setIntegral_eq_smul_cond μ A hA0,
    mixed_cexp (μ[|A]) G hG hlaw v hv hv0 hi t]
/-- Eventwise convergence on one event. -/
lemma conv_on (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (G : Ω → ℝ) (hG : Measurable G) (hGlaw : μ.map G = gaussianReal 0 1)
    (v : Ω → ℝ) (hv : Measurable v) (hv0 : ∀ w, 0 ≤ v w)
    (hind : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
      μ ((A ∩ v ⁻¹' s) ∩ G ⁻¹' t) = μ (A ∩ v ⁻¹' s) * μ (G ⁻¹' t))
    (X : ℕ → Ω → ℝ) (hX : ∀ n, AEMeasurable (X n) μ)
    (hcf : ∀ t : ℝ,
      Tendsto (fun n => ∫ w in A, Complex.exp (((t * X n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
        (𝓝 (∫ w in A, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ)))
    (z : ℝ)
    (hz : ContinuousAt (fun y : ℝ ↦ μ {ω | Real.sqrt (v ω) * G ω ≤ y}) z) :
    Tendsto (fun n ↦ μ (A ∩ {ω | X n ω ≤ z})) atTop
      (𝓝 (μ (A ∩ {ω | Real.sqrt (v ω) * G ω ≤ z}))) := by
  set Z : Ω → ℝ := fun ω => Real.sqrt (v ω) * G ω with hZdef
  have hZ : Measurable Z := (hv.sqrt).mul hG
  by_cases hA0 : μ A = 0
  · have h0 : ∀ S : Set Ω, μ (A ∩ S) = 0 := fun S => measure_mono_null Set.inter_subset_left hA0
    simp only [h0]; exact tendsto_const_nhds
  have hAtop : μ A ≠ ∞ := measure_ne_top _ _
  set ν := μ[|A] with hν
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure (μ := μ) hA0
  obtain ⟨hlaw, hi⟩ := cond_facts μ A hA hA0 G hG hGlaw v hv hind
  have hXν : ∀ n, AEMeasurable (X n) ν := fun n => (hX n).mono_ac cond_absolutelyContinuous
  let Pn : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨ν.map (X n), Measure.isProbabilityMeasure_map (hXν n)⟩
  let P : ProbabilityMeasure ℝ := ⟨ν.map Z, Measure.isProbabilityMeasure_map hZ.aemeasurable⟩
  have hcfn : ∀ n t, charFun (Pn n : Measure ℝ) t =
      ((μ A)⁻¹).toReal • ∫ w in A, Complex.exp (((t * X n w : ℝ) : ℂ) * Complex.I) ∂μ := by
    intro n t
    rw [setIntegral_eq_smul_cond μ A hA0, smul_smul, ENNReal.toReal_inv,
      inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hA0, hAtop⟩), one_smul]
    show charFun (ν.map (X n)) t = _
    rw [charFun_apply_real, integral_map (hXν n) (by fun_prop)]
    congr 1; funext w; push_cast; ring_nf
  have hcf0 : ∀ t, charFun (P : Measure ℝ) t =
      ((μ A)⁻¹).toReal • ∫ w in A, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ := by
    intro t
    rw [setIntegral_eq_smul_cond μ A hA0, smul_smul, ENNReal.toReal_inv,
      inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hA0, hAtop⟩), one_smul]
    show charFun (ν.map Z) t = _
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop),
      ← mixed_cexp ν G hG hlaw v hv hv0 hi t]
    congr 1; funext w; simp only [hZdef]; push_cast; ring_nf
  have hweak : Tendsto Pn atTop (𝓝 P) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    rw [hcf0 t]
    simp_rw [hcfn _ t]
    exact (hcf t).const_smul _
  have hnull : (P : Measure ℝ) (frontier (Set.Iic z)) = 0 := by
    rw [frontier_Iic]
    show ν.map Z {z} = 0
    rw [Measure.map_apply hZ (measurableSet_singleton z)]
    apply cond_absolutelyContinuous
    exact measure_eq_zero_of_cont μ Z hZ z hz
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hnull
  have hrw : ∀ S : Set Ω, μ (A ∩ S) = μ A * ν S := by
    intro S
    rw [hν, cond_apply hA, ← mul_assoc, ENNReal.mul_inv_cancel hA0 hAtop, one_mul]
  simp_rw [hrw]
  have hPn : ∀ n, (Pn n : Measure ℝ) (Set.Iic z) = ν {ω | X n ω ≤ z} := by
    intro n
    show ν.map (X n) (Set.Iic z) = _
    rw [Measure.map_apply_of_aemeasurable (hXν n) measurableSet_Iic]; rfl
  have hP : (P : Measure ℝ) (Set.Iic z) = ν {ω | Z ω ≤ z} := by
    show ν.map Z (Set.Iic z) = _
    rw [Measure.map_apply hZ measurableSet_Iic]; rfl
  simp_rw [hPn, hP] at hport
  exact ENNReal.Tendsto.const_mul hport (Or.inr hAtop)
lemma mixed_cos_sin (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (G : Ω → ℝ) (hG : Measurable G) (hGlaw : μ.map G = gaussianReal 0 1)
    (v : Ω → ℝ) (hv : Measurable v) (hv0 : ∀ w, 0 ≤ v w)
    (hind : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
      μ ((A ∩ v ⁻¹' s) ∩ G ⁻¹' t) = μ (A ∩ v ⁻¹' s) * μ (G ⁻¹' t)) (t : ℝ) :
    (∫ ω in A, Real.cos (t * (Real.sqrt (v ω) * G ω)) ∂μ) =
          ∫ ω in A, Real.exp (-(v ω * t ^ 2) / 2) ∂μ ∧
      (∫ ω in A, Real.sin (t * (Real.sqrt (v ω) * G ω)) ∂μ) = 0 := by
  have hm := mixed_on μ A hA G hG hGlaw v hv hv0 hind t
  have hint : Integrable (fun w => Complex.exp (((t * (Real.sqrt (v w) * G w) : ℝ) : ℂ) *
      Complex.I)) (μ.restrict A) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w => by rw [norm_cexp_I])
  have hre : ∫ x in A, (Complex.exp (((t * (Real.sqrt (v x) * G x) : ℝ) : ℂ) * Complex.I)).re ∂μ
      = (∫ x in A, Complex.exp (((t * (Real.sqrt (v x) * G x) : ℝ) : ℂ) * Complex.I) ∂μ).re :=
    integral_re hint
  have him : ∫ x in A, (Complex.exp (((t * (Real.sqrt (v x) * G x) : ℝ) : ℂ) * Complex.I)).im ∂μ
      = (∫ x in A, Complex.exp (((t * (Real.sqrt (v x) * G x) : ℝ) : ℂ) * Complex.I) ∂μ).im :=
    integral_im hint
  rw [integral_complex_ofReal] at hm
  constructor
  · have h1 := congrArg Complex.re hm
    rw [← hre, Complex.ofReal_re] at h1
    simp only [Complex.exp_ofReal_mul_I_re] at h1; exact h1
  · have h1 := congrArg Complex.im hm
    rw [← him, Complex.ofReal_im] at h1
    simp only [Complex.exp_ofReal_mul_I_im] at h1; exact h1
/-- (S2) Conditional characteristic functions on every `ℳ`-event determine `ℳ`-stable
convergence to the mixed Gaussian `√v G`, `G ⊥ ℳ` standard normal. -/
theorem stable_of_charFun (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (hG : Measurable G) (hGlaw : μ.map G = gaussianReal 0 1)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, AEMeasurable (X n) μ)
    (ℳ : MeasurableSpace Ω) (hℳ : ℳ ≤ mΩ)
    (hGind : Indep ℳ (MeasurableSpace.comap G inferInstance) μ)
    (v : Ω → ℝ) (hv : Measurable[ℳ] v) (hv0 : ∀ w, 0 ≤ v w)
    (hcf : ∀ A : Set Ω, MeasurableSet[ℳ] A → ∀ t : ℝ,
      Tendsto (fun n => ∫ w in A, Complex.exp (((t * X n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
        (𝓝 (∫ w in A, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ))) :
    StableInDistribution_v2 μ ℳ X (fun w => Real.sqrt (v w) * G w) ∧
      IsZeroMeanMixedGaussian_v2 μ ℳ (fun w => Real.sqrt (v w) * G w) v := by
  have hv' : @Measurable Ω ℝ mΩ _ v := hv.mono hℳ le_rfl
  have hZ : @Measurable Ω ℝ mΩ _ (fun w => Real.sqrt (v w) * G w) := (hv'.sqrt).mul hG
  have hI := (Indep_iff ℳ _ μ).1 hGind
  have hind : ∀ A : Set Ω, MeasurableSet[ℳ] A → ∀ s t : Set ℝ,
      MeasurableSet s → MeasurableSet t →
      μ ((A ∩ v ⁻¹' s) ∩ G ⁻¹' t) = μ (A ∩ v ⁻¹' s) * μ (G ⁻¹' t) := by
    intro A hA s t hs ht
    exact hI _ _ (hA.inter (hv hs)) ⟨t, ht, rfl⟩
  refine ⟨⟨hℳ, hZ, fun z hz A hA => ?_⟩, ⟨hℳ, hZ, hv, ae_of_all _ hv0, fun A hA t => ?_⟩⟩
  · exact conv_on (mΩ := mΩ) μ A (hℳ A hA) G hG hGlaw v hv' hv0 (hind A hA) X hX (hcf A hA) z hz
  · exact mixed_cos_sin (mΩ := mΩ) μ A (hℳ A hA) G hG hGlaw v hv' hv0 (hind A hA) t
end UnstructuredDemand.S

open UnstructuredDemand


open MeasureTheory ProbabilityTheory Filter Topology


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (hG : Measurable G) (hGlaw : μ.map G = gaussianReal 0 1)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, AEMeasurable (X n) μ)
    (ℳ : MeasurableSpace Ω) (hℳ : ℳ ≤ mΩ)
    (hGind : Indep ℳ (MeasurableSpace.comap G inferInstance) μ)
    (v : Ω → ℝ) (hv : Measurable[ℳ] v) (hv0 : ∀ w, 0 ≤ v w)
    (hcf : ∀ A : Set Ω, MeasurableSet[ℳ] A → ∀ t : ℝ,
      Tendsto (fun n => ∫ w in A, Complex.exp (((t * X n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
        (𝓝 (∫ w in A, ((Real.exp (-(v w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ))) :
    StableInDistribution_v2 μ ℳ X (fun w => Real.sqrt (v w) * G w) ∧
      IsZeroMeanMixedGaussian_v2 μ ℳ (fun w => Real.sqrt (v w) * G w) v := by
  exact UnstructuredDemand.S.stable_of_charFun (mΩ := mΩ) μ G hG hGlaw X hX ℳ hℳ hGind v hv hv0 hcf


