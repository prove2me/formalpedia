-- Prove2me | solution 1 for PrivBayesTest.theorem_1_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:03:40.778543+00:00
-- url     : https://prove2.me/submissions/2203cbed-6d46-49a5-913d-eccba5970f52
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_74.hex_2e.Def_PrivBayesTest_lapLaw
import Definitions.hex_84.hex_1a.Def_PrivBayesTest_outLaw
import Definitions.hex_51.hex_45.Def_PrivBayesTest_privChernoff
import Definitions.hex_68.hex_dc.Def_PrivBayesTest_klTvValue
import Theorems.hex_db.hex_e3.Thm_PrivLearn_Parity_theorem_2_3
import Theorems.hex_0a.hex_2a.Thm_PrivBayesTest_corollary_2_7
import Definitions.hex_4f.hex_1e.Def_PrivBayesTest_clipLLR
import Theorems.hex_f3.hex_bc.Thm_PrivBayesTest_lemma_2_1
import Theorems.hex_36.hex_43.Thm_PrivBayesTest_corollary_C_2
import Theorems.hex_f9.hex_cc.Thm_PrivBayesTest_proposition_2_5

section
open MeasureTheory ProbabilityTheory

namespace PrivBayesTest.Dev.Lap

lemma laplace_integral {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, Real.exp (-|x| / s) / (2 * s) = 1 := by
  rw [integral_div]
  have h1 : (fun x : ℝ => Real.exp (-|x| / s)) = fun x => (fun y : ℝ => Real.exp (-(1 / s) * y)) |x| := by
    ext x; congr 1; field_simp
  rw [h1, integral_comp_abs (f := fun y : ℝ => Real.exp (-(1 / s) * y))]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / s) * x) = s := by
    have hneg : -(1 / s) < 0 := by
      have : 0 < 1 / s := by positivity
      linarith
    rw [integral_exp_mul_Ioi hneg 0]
    field_simp
    simp
  rw [h2]
  field_simp

lemma laplace_isProb {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (PrivLearn.Generic.laplace s) := by
  refine ⟨?_⟩
  have hint : Integrable (fun x : ℝ => Real.exp (-|x| / s) / (2 * s)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [laplace_integral hs]; exact one_ne_zero
  unfold PrivLearn.Generic.laplace
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => by positivity),
    laplace_integral hs]
  simp


/-- translation kernel: a ↦ a + Lap(s) -/
noncomputable def transKer (s : ℝ) (hs : 0 < s) : Kernel ℝ ℝ :=
  haveI := laplace_isProb hs
  Kernel.map ((Kernel.deterministic (id : ℝ → ℝ) measurable_id) ×ₖ
    (Kernel.const ℝ (PrivLearn.Generic.laplace s))) (fun p : ℝ × ℝ => p.1 + p.2)

lemma transKer_apply (s : ℝ) (hs : 0 < s) (a : ℝ) :
    transKer s hs a = (PrivLearn.Generic.laplace s).map (fun η => a + η) := by
  haveI := laplace_isProb hs
  unfold transKer
  rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add (measurable_prodMk_left)]
  rfl

instance transKer_markov (s : ℝ) (hs : 0 < s) : IsMarkovKernel (transKer s hs) := by
  haveI := laplace_isProb hs
  unfold transKer
  exact Kernel.IsMarkovKernel.map _ measurable_add

/-- the Laplace mechanism kernel -/
noncomputable def lapKer {X : Type*} [MeasurableSpace X] {n : ℕ} (ℓbar : X → ℝ)
    (hℓ : Measurable ℓbar) (s : ℝ) (hs : 0 < s) : Kernel (Fin n → X) ℝ :=
  Kernel.comap (transKer s hs) (fun x : Fin n → X => ∑ i, ℓbar (x i))
    (Finset.measurable_sum _ fun i _ => hℓ.comp (measurable_pi_apply i))

instance lapKer_markov {X : Type*} [MeasurableSpace X] {n : ℕ} (ℓbar : X → ℝ)
    (hℓ : Measurable ℓbar) (s : ℝ) (hs : 0 < s) : IsMarkovKernel (lapKer (n := n) ℓbar hℓ s hs) := by
  unfold lapKer; infer_instance

lemma lapKer_apply {X : Type*} [MeasurableSpace X] {n : ℕ} (ℓbar : X → ℝ)
    (hℓ : Measurable ℓbar) (s : ℝ) (hs : 0 < s) (x : Fin n → X) :
    lapKer ℓbar hℓ s hs x = (PrivLearn.Generic.laplace s).map (fun η => (∑ i, ℓbar (x i)) + η) := by
  unfold lapKer
  rw [Kernel.comap_apply, transKer_apply]

lemma lapKer_outLaw {X : Type*} [MeasurableSpace X] {n : ℕ} (ℓbar : X → ℝ)
    (hℓ : Measurable ℓbar) (s : ℝ) (hs : 0 < s) (P : Measure X) [IsProbabilityMeasure P] :
    outLaw (lapKer (n := n) ℓbar hℓ s hs) P = lapLaw ℓbar s n P := by
  haveI := laplace_isProb hs
  have hsum : Measurable (fun x : Fin n → X => ∑ i, ℓbar (x i)) :=
    Finset.measurable_sum _ fun i _ => hℓ.comp (measurable_pi_apply i)
  have hF : Measurable (fun p : (Fin n → X) × ℝ => (∑ i, ℓbar (p.1 i)) + p.2) :=
    (hsum.comp measurable_fst).add measurable_snd
  ext S hS
  unfold outLaw lapLaw
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), Measure.map_apply hF hS,
    Measure.prod_apply (hF hS)]
  refine lintegral_congr fun x => ?_
  rw [lapKer_apply, Measure.map_apply (measurable_const_add _) hS]
  rfl


lemma alphaTilde_bounds {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < alphaTilde α ∧ alphaTilde α < 1 := by
  obtain ⟨h0, h1⟩ := hα
  unfold alphaTilde
  constructor
  · exact lt_min h0 (by linarith)
  · exact lt_of_le_of_lt (min_le_left _ _) h1

lemma lapKer_isDP {X : Type*} [MeasurableSpace X] {n : ℕ} (ε : ℝ) (hε : 0 < ε) (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ℓbar : X → ℝ) (hℓ : Measurable ℓbar) (c1 c2 : ℝ)
    (hb : ∀ x, c1 ≤ ℓbar x ∧ ℓbar x ≤ c2) (hw : c2 - c1 ≤ ε / (1 - alphaTilde α)) :
    PrivLearn.Generic.IsDP (fun z => (lapKer (n := n) ℓbar hℓ (1 / (1 - alphaTilde α))
      (by have := alphaTilde_bounds hα; apply div_pos one_pos; linarith)) z) ε := by
  obtain ⟨h0, h1⟩ := alphaTilde_bounds hα
  have hpos : 0 < 1 - alphaTilde α := by linarith
  have hΔ : 0 < ε / (1 - alphaTilde α) := div_pos hε hpos
  have key := PrivLearn.Parity.theorem_2_3 (n := n) (fun z : Fin n → X => ∑ i, ℓbar (z i))
    (ε / (1 - alphaTilde α)) ε hΔ hε (by
      intro z z' ⟨i, hi, hj⟩
      have : ∑ j, ℓbar (z j) - ∑ j, ℓbar (z' j) = ℓbar (z i) - ℓbar (z' i) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · intro j _ hji; rw [hj j hji]; ring
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [this, abs_le]
      have := hb (z i); have := hb (z' i)
      constructor <;> linarith)
  have hs : ε / (1 - alphaTilde α) / ε = 1 / (1 - alphaTilde α) := by
    field_simp
  rw [hs] at key
  convert key using 2
  ext z : 1
  rw [lapKer_apply]

lemma key_lower {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ℓbar : X → ℝ) (hℓ : Measurable ℓbar) (c1 c2 : ℝ) (hb : ∀ x, c1 ≤ ℓbar x ∧ ℓbar x ≤ c2)
    (hw : c2 - c1 ≤ ε / (1 - alphaTilde α))
    (hbal : ∫ x, Real.exp ((α - 1) * ℓbar x) ∂P = ∫ x, Real.exp (α * ℓbar x) ∂Q)
    (n : ℕ) (hn : 1 ≤ n) :
    (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ((((n : ℝ) - 1) * -Real.log (∫ x, Real.exp (α * ℓbar x) ∂Q) - Real.log n : ℝ) : EReal)
      ≤ chernoffSeq ε P Q n := by
  obtain ⟨h0, h1⟩ := alphaTilde_bounds hα
  have hs : 0 < 1 / (1 - alphaTilde α) := div_pos one_pos (by linarith)
  have hdp := lapKer_isDP (n := n) ε hε α hα ℓbar hℓ c1 c2 hb hw
  have hc := corollary_2_7 P Q α hα ℓbar hℓ
    ⟨max |c1| |c2|, fun x => by
      rw [abs_le]
      have := hb x
      constructor
      · have := neg_abs_le c1; have := le_max_left |c1| |c2|; linarith
      · have := le_abs_self c2; have := le_max_right |c1| |c2|; linarith⟩ hbal n hn
  unfold chernoffSeq
  refine le_trans ?_ (le_iSup_of_le ℝ (le_iSup_of_le inferInstance
    (le_iSup_of_le (lapKer (n := n) ℓbar hℓ (1 / (1 - alphaTilde α)) hs)
    (le_iSup_of_le inferInstance (le_iSup_of_le hdp le_rfl)))))
  rw [lapKer_outLaw, lapKer_outLaw]
  exact mul_le_mul_of_nonneg_left hc (EReal.coe_nonneg.2 (by positivity))

end PrivBayesTest.Dev.Lap
end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace PrivBayesTest.Dev.T13

lemma realLower_tendsto (V : ℝ) :
    Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ((((n : ℝ) - 1) * V - Real.log n : ℝ) : EReal)) atTop (𝓝 (V : EReal)) := by
  have key : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * (((n : ℝ) - 1) * V - Real.log n))) atTop (𝓝 V) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => V - V * (n : ℝ)⁻¹ - Real.log n / n) atTop (𝓝 (V - V * 0 - 0)) :=
      (tendsto_const_nhds.sub (h1.const_mul V)).sub h2
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have := EReal.tendsto_coe.2 key
  refine this.congr ?_
  intro n
  push_cast
  rfl

/-- finishing: from a real value V with klTvValue = V and the lower bound. -/
lemma finish {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (V : ℝ)
    (hV : klTvValue ε P Q = (V : EReal))
    (hlow : ∀ n : ℕ, 1 ≤ n → (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ((((n : ℝ) - 1) * V - Real.log n : ℝ) : EReal) ≤ chernoffSeq ε P Q n) :
    privChernoff ε P Q = klTvValue ε P Q ∧
      Tendsto (chernoffSeq ε P Q) atTop (𝓝 (klTvValue ε P Q)) := by
  have hup : ∀ n : ℕ, 1 ≤ n → chernoffSeq ε P Q n ≤ klTvValue ε P Q := by
    intro n hn
    obtain ⟨h1, -⟩ := lemma_2_1 ε hε P Q
    unfold chernoffSeq
    refine iSup_le fun Y => iSup_le fun _ => iSup_le fun κ => iSup_le fun hm => iSup_le fun hd => ?_
    exact h1 Y n hn κ hm hd
  have hT : Tendsto (chernoffSeq ε P Q) atTop (𝓝 (klTvValue ε P Q)) := by
    rw [hV]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (realLower_tendsto V) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn using hlow n hn
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hV ▸ hup n hn)
  exact ⟨by unfold privChernoff; exact hT.limUnder_eq, hT⟩


/-- the case P = Q -/
lemma case_eq {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P : Measure X)
    [IsProbabilityMeasure P] :
    privChernoff ε P P = klTvValue ε P P ∧
      Tendsto (chernoffSeq ε P P) atTop (𝓝 (klTvValue ε P P)) := by
  have hv : klTvValue ε P P = ((0 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun α hα => ?_
      have : klTvInf ε P P α ≤ 0 := by
        refine le_trans (iInf₂_le (⟨P, inferInstance⟩ : ProbabilityMeasure X) ⟨P, inferInstance⟩) ?_
        unfold klTvObj
        have htv : FoundationsRL.DECLower.tvDist P P = 0 := by
          unfold FoundationsRL.DECLower.tvDist
          simp
        simp [htv]
      have h0 : ((0 : ℝ) : EReal) = ((0 : ENNReal) : EReal) := by simp
      rw [h0]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.2 this
    · refine le_iSup₂_of_le (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ?_
      simpa using EReal.coe_ennreal_nonneg (klTvInf ε P P (1 / 2))
  refine finish ε hε P P 0 hv ?_
  intro n hn
  have := Lap.key_lower ε hε P P (1 / 2) ⟨by norm_num, by norm_num⟩ (fun _ => (0 : ℝ))
    measurable_const 0 0 (fun _ => ⟨le_rfl, le_rfl⟩) (by
      have := Lap.alphaTilde_bounds (α := 1 / 2) ⟨by norm_num, by norm_num⟩
      have : 0 < 1 - alphaTilde (1 / 2) := by linarith
      simp only [sub_self]; positivity) (by simp) n hn
  simpa using this


lemma integrable_exp_bdd {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (g : X → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    Integrable (fun x => Real.exp (g x)) P := by
  refine Integrable.mono' (integrable_const (Real.exp M)) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (le_trans (le_abs_self _) (hM x))

lemma lintegral_exp_eq {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (g : X → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂P = ENNReal.ofReal (∫ x, Real.exp (g x) ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_bdd P g hg M hM)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]

/-- from a balanced bounded ℓbar -/
lemma from_balanced {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ℓ : X → ℝ) (hℓ : Measurable ℓ) (c1 c2 : ℝ) (hb : ∀ x, c1 ≤ ℓ x ∧ ℓ x ≤ c2)
    (hw : c2 - c1 ≤ ε / (1 - alphaTilde α))
    (hval : klTvValue ε P Q = ((klTvInf ε P Q α : ENNReal) : EReal))
    (h2 : ((klTvInf ε P Q α : ENNReal) : EReal) =
      -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * ℓ x)) ∂P))
    (h3 : ((klTvInf ε P Q α : ENNReal) : EReal) =
      -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (α * ℓ x)) ∂Q)) :
    privChernoff ε P Q = klTvValue ε P Q ∧
      Tendsto (chernoffSeq ε P Q) atTop (𝓝 (klTvValue ε P Q)) := by
  obtain ⟨h0, h1⟩ := hα
  set M := max |c1| |c2| with hMdef
  have hM : ∀ x, |ℓ x| ≤ M := fun x => by
    rw [abs_le]
    have := hb x
    constructor
    · have := neg_abs_le c1; have := le_max_left |c1| |c2|; linarith
    · have := le_abs_self c2; have := le_max_right |c1| |c2|; linarith
  have hM1 : ∀ x, |(α - 1) * ℓ x| ≤ M := fun x => by
    rw [abs_mul]
    have : |α - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |α - 1| * |ℓ x| ≤ 1 * |ℓ x| := by gcongr
      _ ≤ M := by simpa using hM x
  have hM2 : ∀ x, |α * ℓ x| ≤ M := fun x => by
    rw [abs_mul, abs_of_pos h0]
    calc α * |ℓ x| ≤ 1 * |ℓ x| := by gcongr
      _ ≤ M := by simpa using hM x
  have hm1 : Measurable (fun x => (α - 1) * ℓ x) := measurable_const.mul hℓ
  have hm2 : Measurable (fun x => α * ℓ x) := measurable_const.mul hℓ
  rw [lintegral_exp_eq P _ hm1 M hM1] at h2
  rw [lintegral_exp_eq Q _ hm2 M hM2] at h3
  have ha : 0 < ∫ x, Real.exp ((α - 1) * ℓ x) ∂P :=
    integral_exp_pos (integrable_exp_bdd P _ hm1 M hM1)
  have hb' : 0 < ∫ x, Real.exp (α * ℓ x) ∂Q :=
    integral_exp_pos (integrable_exp_bdd Q _ hm2 M hM2)
  rw [ENNReal.log_ofReal_of_pos ha] at h2
  rw [ENNReal.log_ofReal_of_pos hb'] at h3
  have hlog : Real.log (∫ x, Real.exp ((α - 1) * ℓ x) ∂P) = Real.log (∫ x, Real.exp (α * ℓ x) ∂Q) := by
    have := h2.symm.trans h3
    have h := neg_injective this
    exact_mod_cast h
  have hbal : ∫ x, Real.exp ((α - 1) * ℓ x) ∂P = ∫ x, Real.exp (α * ℓ x) ∂Q :=
    Real.log_injOn_pos ha hb' hlog
  have hV : klTvValue ε P Q = ((-Real.log (∫ x, Real.exp (α * ℓ x) ∂Q) : ℝ) : EReal) := by
    rw [hval, h3]; push_cast; rfl
  refine finish ε hε P Q _ hV ?_
  intro n hn
  exact Lap.key_lower ε hε P Q α ⟨h0, h1⟩ ℓ hℓ c1 c2 hb hw hbal n hn


lemma clip_bounds {X : Type*} [MeasurableSpace X] (P Q : Measure X) (c1 c2 : ℝ) (h : c1 ≤ c2)
    (x : X) : c1 ≤ clipLLR P Q c1 c2 x ∧ clipLLR P Q c1 c2 x ≤ c2 := by
  unfold clipLLR
  set z := ENNReal.log (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x)
  have hm1 : (c1 : EReal) ≤ min (c2 : EReal) (max (c1 : EReal) z) :=
    le_min (EReal.coe_le_coe_iff.2 h) (le_max_left _ _)
  have hm2 : min (c2 : EReal) (max (c1 : EReal) z) ≤ (c2 : EReal) := min_le_left _ _
  have hbot : min (c2 : EReal) (max (c1 : EReal) z) ≠ ⊥ := by
    intro h'; rw [h'] at hm1; exact absurd hm1 (by simp)
  have htop : min (c2 : EReal) (max (c1 : EReal) z) ≠ ⊤ := by
    intro h'; rw [h'] at hm2; exact absurd hm2 (by simp)
  have := EReal.coe_toReal htop hbot
  constructor
  · rw [← this] at hm1; exact_mod_cast hm1
  · rw [← this] at hm2; exact_mod_cast hm2

lemma clip_measurable {X : Type*} [MeasurableSpace X] (P Q : Measure X) (c1 c2 : ℝ) :
    Measurable (clipLLR P Q c1 c2) := by
  unfold clipLLR
  have h1 : Measurable (fun x => P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x) :=
    (Measure.measurable_rnDeriv _ _).div (Measure.measurable_rnDeriv _ _)
  have h2 : Measurable (fun x => ENNReal.log (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x)) :=
    ENNReal.log_monotone.measurable.comp h1
  have h3 := (measurable_const.max h2 : Measurable fun x => max (c1 : EReal) (ENNReal.log (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x)))
  exact (measurable_const.min h3).ereal_toReal


lemma case_ne {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≠ Q) :
    privChernoff ε P Q = klTvValue ε P Q ∧
      Tendsto (chernoffSeq ε P Q) atTop (𝓝 (klTvValue ε P Q)) := by
  obtain ⟨-, -, α₀, hα₀, R₀, S₀, -, -, hmin, hsad, -⟩ := corollary_C_2 ε hε P Q hPQ
  have e1 : klTvInf ε P Q α₀ = klTvObj ε P Q α₀ R₀ S₀ :=
    le_antisymm (show klTvInf ε P Q α₀ ≤ klTvObj ε P Q α₀ R₀ S₀ by unfold klTvInf; exact (iInf_le _ R₀).trans (iInf_le _ S₀))
      (show klTvObj ε P Q α₀ R₀ S₀ ≤ klTvInf ε P Q α₀ by unfold klTvInf; exact le_iInf₂ fun R S => hmin R S)
  have hval : klTvValue ε P Q = ((klTvInf ε P Q α₀ : ENNReal) : EReal) := by
    refine le_antisymm ?_ (le_iSup₂_of_le α₀ hα₀ le_rfl)
    refine iSup₂_le fun α hα => ?_
    refine EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_
    exact (show klTvInf ε P Q α ≤ klTvObj ε P Q α R₀ S₀ by unfold klTvInf; exact (iInf_le _ R₀).trans (iInf_le _ S₀)).trans
      ((hsad α ⟨hα.1.le, hα.2.le⟩).trans e1.ge)
  obtain ⟨-, hmain⟩ := proposition_2_5 P Q α₀ hα₀
  obtain ⟨⟨φ, hφm, hφb, hφmax⟩, hφ⟩ := hmain ε hε
  obtain ⟨t, -, h2, h3⟩ := hφ φ hφm hφb hφmax
  obtain ⟨h0, h1⟩ := hα₀
  have hαα : 0 < α₀ * (1 - α₀) := mul_pos h0 (by linarith)
  have hat : 0 ≤ alphaTilde α₀ := (Lap.alphaTilde_bounds ⟨h0, h1⟩).1.le
  have hc12 : -(alphaTilde α₀ * ε / 2) / (α₀ * (1 - α₀)) - t ≤
      alphaTilde α₀ * ε / 2 / (α₀ * (1 - α₀)) - t := by
    have : 0 ≤ alphaTilde α₀ * ε / 2 / (α₀ * (1 - α₀)) := by positivity
    rw [neg_div]; linarith
  refine from_balanced ε hε P Q α₀ ⟨h0, h1⟩ _ (clip_measurable P Q _ _) _ _
    (fun x => clip_bounds P Q _ _ hc12 x) ?_ hval h2 h3
  -- width
  have hα1 : 0 < 1 - α₀ := by linarith
  have : alphaTilde α₀ * ε / 2 / (α₀ * (1 - α₀)) - t - (-(alphaTilde α₀ * ε / 2) / (α₀ * (1 - α₀)) - t)
      = ε / (1 - alphaTilde α₀) := by
    unfold alphaTilde
    rcases le_total α₀ (1 - α₀) with h | h
    · rw [min_eq_left h]
      field_simp
      ring
    · rw [min_eq_right h]
      have : 1 - (1 - α₀) = α₀ := by ring
      rw [this]
      field_simp
      ring
  exact this.le

end PrivBayesTest.Dev.T13

namespace PrivBayesTest

theorem chk_theorem_1_3 {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    privChernoff ε P Q = klTvValue ε P Q ∧
      Tendsto (chernoffSeq ε P Q) atTop (𝓝 (klTvValue ε P Q)) := by
  by_cases hPQ : P = Q
  · subst hPQ
    exact Dev.T13.case_eq ε hε P
  · exact Dev.T13.case_ne ε hε P Q hPQ

end PrivBayesTest
end

theorem solution : type_of% @PrivBayesTest.chk_theorem_1_3 := @PrivBayesTest.chk_theorem_1_3
