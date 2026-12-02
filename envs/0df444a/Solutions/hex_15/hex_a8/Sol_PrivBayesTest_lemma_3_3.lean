-- Prove2me | solution 1 for PrivBayesTest.lemma_3_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:08:15.593162+00:00
-- url     : https://prove2.me/submissions/65a717b4-80ee-45b6-9fd3-ee39c23f72ac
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
import Theorems.hex_15.hex_e5.Thm_PrivBayesTest_theorem_1_3
import Theorems.hex_36.hex_43.Thm_PrivBayesTest_corollary_C_2
import Theorems.hex_f9.hex_cc.Thm_PrivBayesTest_proposition_2_5
import Definitions.hex_be.hex_99.Def_PrivBayesTest_chernoff
import Definitions.hex_18.hex_c1.Def_PrivBayesTest_bayesRisk
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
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

end PrivBayesTest.Dev.Lap
end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace PrivBayesTest.Dev.T13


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


end PrivBayesTest.Dev.T13

namespace PrivBayesTest

end PrivBayesTest
end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace PrivBayesTest.Dev.Data

/-- data for the Laplace mechanism: balanced bounded ℓ̄ realizing the value -/
lemma balanced_data {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ℓ : X → ℝ) (hℓ : Measurable ℓ) (c1 c2 : ℝ) (hb : ∀ x, c1 ≤ ℓ x ∧ ℓ x ≤ c2)
    (hval : klTvValue ε P Q = ((klTvInf ε P Q α : ENNReal) : EReal))
    (h2 : ((klTvInf ε P Q α : ENNReal) : EReal) =
      -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ((α - 1) * ℓ x)) ∂P))
    (h3 : ((klTvInf ε P Q α : ENNReal) : EReal) =
      -ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (α * ℓ x)) ∂Q)) :
    (∫ x, Real.exp ((α - 1) * ℓ x) ∂P = ∫ x, Real.exp (α * ℓ x) ∂Q) ∧
      klTvValue ε P Q = ((-Real.log (∫ x, Real.exp (α * ℓ x) ∂Q) : ℝ) : EReal) := by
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
  rw [Dev.T13.lintegral_exp_eq P _ hm1 M hM1] at h2
  rw [Dev.T13.lintegral_exp_eq Q _ hm2 M hM2] at h3
  have ha : 0 < ∫ x, Real.exp ((α - 1) * ℓ x) ∂P :=
    integral_exp_pos (Dev.T13.integrable_exp_bdd P _ hm1 M hM1)
  have hb' : 0 < ∫ x, Real.exp (α * ℓ x) ∂Q :=
    integral_exp_pos (Dev.T13.integrable_exp_bdd Q _ hm2 M hM2)
  rw [ENNReal.log_ofReal_of_pos ha] at h2
  rw [ENNReal.log_ofReal_of_pos hb'] at h3
  have hlog : Real.log (∫ x, Real.exp ((α - 1) * ℓ x) ∂P) = Real.log (∫ x, Real.exp (α * ℓ x) ∂Q) := by
    have := h2.symm.trans h3
    have h := neg_injective this
    exact_mod_cast h
  refine ⟨Real.log_injOn_pos ha hb' hlog, ?_⟩
  rw [hval, h3]; push_cast; rfl

lemma exists_data {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1) (ℓ : X → ℝ) (_ : Measurable ℓ) (c1 c2 : ℝ),
      (∀ x, c1 ≤ ℓ x ∧ ℓ x ≤ c2) ∧ c2 - c1 ≤ ε / (1 - alphaTilde α) ∧
      (∫ x, Real.exp ((α - 1) * ℓ x) ∂P = ∫ x, Real.exp (α * ℓ x) ∂Q) ∧
      klTvValue ε P Q = ((-Real.log (∫ x, Real.exp (α * ℓ x) ∂Q) : ℝ) : EReal) := by
  by_cases hPQ : P = Q
  · subst hPQ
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
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ => 0, measurable_const, 0, 0,
      fun _ => ⟨le_rfl, le_rfl⟩, ?_, by simp, by simpa using hv⟩
    have := Dev.Lap.alphaTilde_bounds (α := 1 / 2) ⟨by norm_num, by norm_num⟩
    have : 0 < 1 - alphaTilde (1 / 2) := by linarith
    simp only [sub_self]; positivity
  · obtain ⟨-, -, α₀, hα₀, R₀, S₀, -, -, hmin, hsad, -⟩ := corollary_C_2 ε hε P Q hPQ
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
    have hat : 0 ≤ alphaTilde α₀ := (Dev.Lap.alphaTilde_bounds ⟨h0, h1⟩).1.le
    have hc12 : -(alphaTilde α₀ * ε / 2) / (α₀ * (1 - α₀)) - t ≤
        alphaTilde α₀ * ε / 2 / (α₀ * (1 - α₀)) - t := by
      have : 0 ≤ alphaTilde α₀ * ε / 2 / (α₀ * (1 - α₀)) := by positivity
      rw [neg_div]; linarith
    obtain ⟨hbal, hV⟩ := balanced_data ε hε P Q α₀ ⟨h0, h1⟩ _ (Dev.T13.clip_measurable P Q _ _) _ _
      (fun x => Dev.T13.clip_bounds P Q _ _ hc12 x) hval h2 h3
    refine ⟨α₀, ⟨h0, h1⟩, _, Dev.T13.clip_measurable P Q _ _, _, _,
      (fun x => Dev.T13.clip_bounds P Q _ _ hc12 x), ?_, hbal, hV⟩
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

end PrivBayesTest.Dev.Data
end

section
open MeasureTheory ProbabilityTheory

namespace PrivBayesTest.Dev.Bayes

lemma pw_le {a b : ENNReal} (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (h : a ≤ b) :
    a ≤ a ^ α * b ^ (1 - α) := by
  obtain ⟨h0, h1⟩ := hα
  have h1a : 0 < 1 - α := by linarith
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hat : a = ⊤
  · have hb : b = ⊤ := top_le_iff.1 (hat ▸ h)
    subst hat; subst hb
    simp [ENNReal.top_rpow_of_pos h0, ENNReal.top_rpow_of_pos h1a]
  calc a = a ^ α * a ^ (1 - α) := by
        rw [← ENNReal.rpow_add _ _ ha0 hat]; simp
    _ ≤ a ^ α * b ^ (1 - α) := by gcongr

/-- the threshold test -/
lemma exists_test {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (π₀ π₁ : ℝ) (h0 : 0 < π₀) (h1 : 0 < π₁) (hπ : π₀ + π₁ = 1) :
    ∃ T : Y → Bool, Measurable T ∧ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal π₀ * μ (T ⁻¹' {false}) + ENNReal.ofReal π₁ * ν (T ⁻¹' {true}) ≤ affinity α μ ν := by
  set ρ := μ + ν with hρ
  set p := μ.rnDeriv ρ with hp
  set q := ν.rnDeriv ρ with hq
  have hpm : Measurable p := Measure.measurable_rnDeriv _ _
  have hqm : Measurable q := Measure.measurable_rnDeriv _ _
  set A : Set Y := {x | ENNReal.ofReal π₁ * q x < ENNReal.ofReal π₀ * p x} with hA
  have hAm : MeasurableSet A := measurableSet_lt (hqm.const_mul _) (hpm.const_mul _)
  refine ⟨fun x => decide (x ∈ A), ?_, ?_⟩
  · refine measurable_to_bool ?_
    have : (fun x => decide (x ∈ A)) ⁻¹' {true} = A := by ext x; simp
    rw [this]; exact hAm
  intro α hα
  have e1 : (fun x => decide (x ∈ A)) ⁻¹' {false} = Aᶜ := by ext x; simp
  have e2 : (fun x => decide (x ∈ A)) ⁻¹' {true} = A := by ext x; simp
  rw [e1, e2]
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν |>.trans (by rw [hρ])
  have hνρ : ν ≪ ρ := by
    rw [hρ, add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right μ
  have hμA : μ Aᶜ = ∫⁻ x in Aᶜ, p x ∂ρ := (Measure.setLIntegral_rnDeriv hμρ _).symm
  have hνA : ν A = ∫⁻ x in A, q x ∂ρ := (Measure.setLIntegral_rnDeriv hνρ _).symm
  rw [hμA, hνA, ← lintegral_const_mul _ hpm, ← lintegral_const_mul _ hqm]
  have hπ0 : ENNReal.ofReal π₀ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hπ1 : ENNReal.ofReal π₁ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  have hconst : ENNReal.ofReal π₀ ^ α * ENNReal.ofReal π₁ ^ (1 - α) ≤ 1 := by
    calc ENNReal.ofReal π₀ ^ α * ENNReal.ofReal π₁ ^ (1 - α) ≤ 1 * 1 :=
          mul_le_mul' (ENNReal.rpow_le_one hπ0 hα.1.le) (ENNReal.rpow_le_one hπ1 hα1.le)
      _ = 1 := one_mul 1
  have hF : ∀ x, (ENNReal.ofReal π₀ * p x) ^ α * (ENNReal.ofReal π₁ * q x) ^ (1 - α) ≤
      p x ^ α * q x ^ (1 - α) := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα.1.le, ENNReal.mul_rpow_of_nonneg _ _ hα1.le]
    calc _ = (ENNReal.ofReal π₀ ^ α * ENNReal.ofReal π₁ ^ (1 - α)) * (p x ^ α * q x ^ (1 - α)) := by ring
      _ ≤ 1 * (p x ^ α * q x ^ (1 - α)) := by gcongr
      _ = _ := one_mul _
  have hAc : ∫⁻ x in Aᶜ, ENNReal.ofReal π₀ * p x ∂ρ ≤ ∫⁻ x in Aᶜ, p x ^ α * q x ^ (1 - α) ∂ρ := by
    refine setLIntegral_mono' hAm.compl fun x hx => ?_
    have hx' : ENNReal.ofReal π₀ * p x ≤ ENNReal.ofReal π₁ * q x := by
      simpa [hA] using hx
    exact (pw_le α hα hx').trans (hF x)
  have hAA : ∫⁻ x in A, ENNReal.ofReal π₁ * q x ∂ρ ≤ ∫⁻ x in A, p x ^ α * q x ^ (1 - α) ∂ρ := by
    refine setLIntegral_mono' hAm fun x hx => ?_
    have hx' : ENNReal.ofReal π₁ * q x ≤ ENNReal.ofReal π₀ * p x := le_of_lt hx
    have := pw_le (1 - α) ⟨hα1, by linarith [hα.1]⟩ hx'
    rw [show 1 - (1 - α) = α by ring] at this
    refine this.trans ?_
    refine le_trans ?_ (hF x)
    rw [mul_comm]
  calc _ ≤ ∫⁻ x in Aᶜ, p x ^ α * q x ^ (1 - α) ∂ρ + ∫⁻ x in A, p x ^ α * q x ^ (1 - α) ∂ρ :=
        add_le_add hAc hAA
    _ = affinity α μ ν := by
        unfold affinity
        rw [add_comm, lintegral_add_compl _ hAm]

end PrivBayesTest.Dev.Bayes
end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace PrivBayesTest

theorem chk_lemma_3_3 {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (π₀ π₁ : ℝ) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hπ : π₀ + π₁ = 1) (n : ℕ)
    (hn : 0 < n) :
    ∃ κ : Kernel (Fin n → X) Bool, IsMarkovKernel κ ∧ PrivLearn.Generic.IsDP (fun z => κ z) ε ∧
      ((((n : ℝ) - 1 : ℝ) : EReal) * privChernoff ε P Q - ((Real.log n : ℝ) : EReal)) ≤
        -ENNReal.log (bayesRisk P Q π₀ π₁ κ) := by
  obtain ⟨α, hα, ℓ, hℓ, c1, c2, hb, hw, hbal, hV⟩ := Dev.Data.exists_data ε hε P Q
  have hpc : privChernoff ε P Q = klTvValue ε P Q := (theorem_1_3 ε hε P Q).1
  obtain ⟨h0, h1⟩ := Dev.Lap.alphaTilde_bounds hα
  have hs : 0 < 1 / (1 - alphaTilde α) := div_pos one_pos (by linarith)
  set K := Dev.Lap.lapKer (n := n) ℓ hℓ (1 / (1 - alphaTilde α)) hs with hK
  have hdp := Dev.Lap.lapKer_isDP (n := n) ε hε α hα ℓ hℓ c1 c2 hb hw
  have hμP : IsProbabilityMeasure (outLaw K P) := by unfold outLaw; infer_instance
  have hμQ : IsProbabilityMeasure (outLaw K Q) := by unfold outLaw; infer_instance
  obtain ⟨T, hT, hbound⟩ := Dev.Bayes.exists_test (outLaw K P) (outLaw K Q) π₀ π₁ hπ₀ hπ₁ hπ
  haveI : IsMarkovKernel K := Dev.Lap.lapKer_markov ℓ hℓ _ hs
  refine ⟨Kernel.map K T, Kernel.IsMarkovKernel.map K hT, ?_, ?_⟩
  · intro z z' hzz S hS
    have h := hdp z z' hzz (T ⁻¹' S) (hT hS)
    simp only [Kernel.map_apply' _ hT _ hS]
    exact h
  · have hrisk : ∀ β ∈ Set.Ioo (0 : ℝ) 1, bayesRisk P Q π₀ π₁ (Kernel.map K T) ≤
        affinity β (outLaw K P) (outLaw K Q) := by
      intro β hβ
      refine le_trans (le_of_eq ?_) (hbound β hβ)
      unfold bayesRisk outLaw
      rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
        Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
        Measure.bind_apply (hT (measurableSet_singleton _)) (Kernel.aemeasurable _),
        Measure.bind_apply (hT (measurableSet_singleton _)) (Kernel.aemeasurable _)]
      simp only [Kernel.map_apply' _ hT _ (measurableSet_singleton _)]
    have hch : chernoff (outLaw K P) (outLaw K Q) ≤ -ENNReal.log (bayesRisk P Q π₀ π₁ (Kernel.map K T)) := by
      unfold chernoff
      refine iSup₂_le fun β hβ => ?_
      exact EReal.neg_le_neg_iff.2 (ENNReal.log_monotone (hrisk β hβ))
    have hc := corollary_2_7 P Q α hα ℓ hℓ ⟨max |c1| |c2|, fun x => by
      rw [abs_le]
      have := hb x
      constructor
      · have := neg_abs_le c1; have := le_max_left |c1| |c2|; linarith
      · have := le_abs_self c2; have := le_max_right |c1| |c2|; linarith⟩ hbal n hn
    rw [hK, Dev.Lap.lapKer_outLaw, Dev.Lap.lapKer_outLaw] at hch
    refine le_trans ?_ (hc.trans hch)
    rw [hpc, hV]
    push_cast
    exact le_rfl

end PrivBayesTest
end

theorem solution : type_of% @PrivBayesTest.chk_lemma_3_3 := @PrivBayesTest.chk_lemma_3_3
