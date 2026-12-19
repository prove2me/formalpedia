-- Prove2me | solution 1 for SocialLearningInefficiency.Main.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:43:38.932188+00:00
-- url     : https://prove2.me/submissions/43ef95f4-79a2-4b55-9eae-b3aa9f181d4b

import Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
import Definitions.hex_e6.hex_d8.Def_SocialLearningInefficiency_Main_BudgetExpenditure
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular
import Theorems.hex_46.hex_ea.Thm_SocialLearningInefficiency_Main_lemma_3
import Theorems.hex_ca.hex_1d.Thm_SocialLearningInefficiency_Main_lemma_5
import Definitions.hex_2b.hex_64.Def_SocialLearningInefficiency_Main_TheoremTwoConstruction
import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates
import Definitions.hex_9f.hex_07.Def_SocialLearningInefficiency_Main_FullDisclosure


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional law indexed by the state (`true = h`). -/
def law (m : Model Ω) (θ : Bool) : Measure Ω := if θ then m.highLaw else m.lowLaw

/-- Conditional CDF indexed by the state. -/
def cdf (m : Model Ω) (θ : Bool) : ℝ → ℝ := if θ then highCDF m else lowCDF m

instance law_prob (m : Model Ω) (θ : Bool) : IsProbabilityMeasure (law m θ) := by
  cases θ
  · exact m.low_probability
  · exact m.high_probability

lemma cdf_eq (m : Model Ω) (θ : Bool) (x : ℝ) :
    cdf m θ x = (law m θ {ω | m.privateBelief 0 ω ≤ x}).toReal := by
  cases θ <;> rfl

lemma iid (m : Model Ω) (θ : Bool) : ConditionallyIID (law m θ) m.privateBelief := by
  cases θ
  · exact m.iid_low
  · exact m.iid_high

lemma cdf_mono (m : Model Ω) (θ : Bool) : Monotone (cdf m θ) := by
  intro x y h
  rw [cdf_eq, cdf_eq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

lemma cdf_nonneg (m : Model Ω) (θ : Bool) (x : ℝ) : 0 ≤ cdf m θ x := by
  rw [cdf_eq]; exact ENNReal.toReal_nonneg

lemma cdf_le_one (m : Model Ω) (θ : Bool) (x : ℝ) : cdf m θ x ≤ 1 := by
  rw [cdf_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma cdf_measurable (m : Model Ω) (θ : Bool) : Measurable (cdf m θ) :=
  (cdf_mono m θ).measurable

lemma cdf_cont {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) :
    Continuous (cdf m θ) := by
  cases θ
  · exact hc.2
  · exact hc.1

lemma measure_le (m : Model Ω) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | m.privateBelief n ω ≤ x} = ENNReal.ofReal (cdf m θ x) := by
  rw [(iid m θ).2.1 n x, cdf_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma measure_lt {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | m.privateBelief n ω < x} = ENNReal.ofReal (cdf m θ x) := by
  set v := (law m θ {ω | m.privateBelief n ω < x}).toReal with hv
  have hup : v ≤ cdf m θ x := by
    have := measure_le m θ n x
    rw [hv]
    apply ENNReal.toReal_le_of_le_ofReal (cdf_nonneg _ _ _)
    rw [← this]
    exact measure_mono fun ω hω => by simp only [mem_setOf_eq] at hω ⊢; linarith
  have hlow : ∀ ε > 0, cdf m θ (x - ε) ≤ v := by
    intro ε hε
    rw [hv, ← ENNReal.toReal_ofReal (cdf_nonneg m θ (x - ε)), ← measure_le m θ n]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun ω hω => by simp only [mem_setOf_eq] at hω ⊢; linarith)
  have ht : Tendsto (fun ε => cdf m θ (x - ε)) (𝓝[>] 0) (𝓝 (cdf m θ x)) := by
    have : Tendsto (fun ε : ℝ => x - ε) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun ε : ℝ => x - ε) (𝓝 0) (𝓝 (x - 0)) :=
        ((continuous_const.sub continuous_id).tendsto (0:ℝ))
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact ((cdf_cont hc θ).tendsto x).comp this
  have hge : cdf m θ x ≤ v :=
    le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hlow ε hε)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law m θ) _), ← hv, le_antisymm hup hge]

lemma measure_ge {m : Model Ω} (hc : ContinuousPrivateCDFs m) (θ : Bool) (n : ℕ) (x : ℝ) :
    law m θ {ω | x ≤ m.privateBelief n ω} = ENNReal.ofReal (1 - cdf m θ x) := by
  have hs : {ω | x ≤ m.privateBelief n ω} = {ω | m.privateBelief n ω < x}ᶜ := by
    ext ω; simp
  rw [hs, prob_compl_eq_one_sub (measurableSet_lt ((iid m θ).1 n) measurable_const),
    measure_lt hc, ENNReal.ofReal_sub _ (cdf_nonneg _ _ _), ENNReal.ofReal_one]

/-! ### σ-algebras -/

variable {m : Model Ω} {p : DisclosurePolicy m} {τ : TransferScheme}

set_option warn.classDefReducibility false in
/-- The σ-algebra before the action at time `n`: history plus current disclosure. -/
def before (r : Process m p τ) (n : ℕ) : MeasurableSpace Ω :=
  plannerHistory p r.action n ⊔ MeasurableSpace.comap (p.socialBelief n) inferInstance

lemma history_le (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action n ≤ ‹MeasurableSpace Ω› := by
  unfold plannerHistory
  refine iSup₂_le fun k _ => sup_le ?_ ?_
  · exact (r.measurable_action k).comap_le
  · exact (p.measurable_social k).comap_le

lemma before_le (r : Process m p τ) (n : ℕ) : before r n ≤ ‹MeasurableSpace Ω› :=
  sup_le (history_le r n) (p.measurable_social n).comap_le

lemma history_le_before (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action n ≤ before r n := le_sup_left

lemma history_succ (r : Process m p τ) (n : ℕ) :
    plannerHistory p r.action (n + 1) = before r n ⊔
      MeasurableSpace.comap (r.action n) inferInstance := by
  unfold before plannerHistory
  rw [Finset.range_add_one, Finset.iSup_insert]
  rw [sup_comm, sup_assoc, sup_comm (MeasurableSpace.comap (p.socialBelief n) _)]

lemma before_le_history_succ (r : Process m p τ) (n : ℕ) :
    before r n ≤ plannerHistory p r.action (n + 1) := by
  rw [history_succ]; exact le_sup_left

lemma history_mono (r : Process m p τ) : Monotone (plannerHistory p r.action) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (history_le_before r n).trans (before_le_history_succ r n)

lemma social_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (p.socialBelief n) :=
  Measurable.of_comap_le le_sup_right

lemma action_meas_succ (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action (n + 1)] (r.action n) := by
  rw [history_succ]; exact Measurable.of_comap_le le_sup_right

lemma social_meas_succ (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action (n + 1)] (p.socialBelief n) :=
  (social_meas_before r n).mono (before_le_history_succ r n) le_rfl

lemma cutoff_meas' {mΩ : MeasurableSpace Ω} {ν : Ω → ℝ}
    (τ : TransferScheme) (n : ℕ) (hν : Measurable[mΩ] ν) :
    Measurable[mΩ] (fun ω => privateBeliefCutoff (ν ω) (τ.offer n (ν ω))) := by
  have ht := (τ.measurable_offer n).comp hν
  exact ((measurable_const.sub hν).mul (measurable_const.sub ht)).div
    ((hν.mul (measurable_const.add ht)).add ((measurable_const.sub hν).mul (measurable_const.sub ht)))

lemma cutoff_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (realizedCutoff p τ n) :=
  cutoff_meas' τ n (social_meas_before r n)

lemma indep_before (r : Process m p τ) (θ : Bool) (n : ℕ) :
    Indep (MeasurableSpace.comap (m.privateBelief n) inferInstance) (before r n) (law m θ) := by
  cases θ
  · exact r.private_independent_low n
  · exact r.private_independent_high n

/-- Core conditioning identity: the current private belief is independent of everything
measurable before the action. -/
theorem lintegral_private {β : Type*} [MeasurableSpace β] (r : Process m p τ) (θ : Bool)
    (n : ℕ) (Y : Ω → β) (hY : Measurable[before r n] Y) (F : ℝ × β → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ ω, F (m.privateBelief n ω, Y ω) ∂law m θ =
      ∫⁻ ω, ∫⁻ x, F (x, Y ω) ∂((law m θ).map (m.privateBelief n)) ∂law m θ := by
  have hYm : Measurable Y := hY.mono (before_le r n) le_rfl
  have hq : Measurable (m.privateBelief n) := (iid m θ).1 n
  have hind : IndepFun (m.privateBelief n) Y (law m θ) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_before r θ n) hY.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hq.aemeasurable
    hYm.aemeasurable).1 hind
  rw [← lintegral_map hF (hq.prodMk hYm), hmap, lintegral_prod_symm _ hF.aemeasurable,
    lintegral_map _ hYm]
  exact hF.lintegral_prod_left'

/-- The low action happens exactly when the private belief is below the cutoff. -/
lemma action_false_iff (r : Process m p τ) (n : ℕ) (ω : Ω) :
    r.action n ω = false ↔ m.privateBelief n ω < realizedCutoff p τ n ω := by
  rw [r.rational_action]; simp

lemma action_true_iff (r : Process m p τ) (n : ℕ) (ω : Ω) :
    r.action n ω = true ↔ realizedCutoff p τ n ω ≤ m.privateBelief n ω := by
  rw [r.rational_action]; simp

/-- Conditioning formula for a function of the action and of a `before`-measurable variable. -/
theorem lintegral_action {β : Type*} [MeasurableSpace β] (hc : ContinuousPrivateCDFs m)
    (r : Process m p τ) (θ : Bool) (n : ℕ) (Y : Ω → β) (hY : Measurable[before r n] Y)
    (g : Bool → β → ℝ≥0∞) (hg : ∀ b, Measurable (g b)) :
    ∫⁻ ω, g (r.action n ω) (Y ω) ∂law m θ =
      ∫⁻ ω, (ENNReal.ofReal (1 - cdf m θ (realizedCutoff p τ n ω)) * g true (Y ω) +
        ENNReal.ofReal (cdf m θ (realizedCutoff p τ n ω)) * g false (Y ω)) ∂law m θ := by
  let Z : Ω → ℝ × β := fun ω => (realizedCutoff p τ n ω, Y ω)
  have hZ : Measurable[before r n] Z := (cutoff_meas_before r n).prodMk hY
  let F : ℝ × (ℝ × β) → ℝ≥0∞ := fun z =>
    (Ici z.2.1).indicator 1 z.1 * g true z.2.2 + (Iio z.2.1).indicator 1 z.1 * g false z.2.2
  have hF : Measurable F := by
    have h1 : MeasurableSet {z : ℝ × (ℝ × β) | z.2.1 ≤ z.1} :=
      measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
    have h2 : MeasurableSet {z : ℝ × (ℝ × β) | z.1 < z.2.1} :=
      measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
    have e1 : (fun z : ℝ × (ℝ × β) => (Ici z.2.1).indicator (1 : ℝ → ℝ≥0∞) z.1) =
        {z : ℝ × (ℝ × β) | z.2.1 ≤ z.1}.indicator 1 := by
      funext z; simp [Set.indicator]
    have e2 : (fun z : ℝ × (ℝ × β) => (Iio z.2.1).indicator (1 : ℝ → ℝ≥0∞) z.1) =
        {z : ℝ × (ℝ × β) | z.1 < z.2.1}.indicator 1 := by
      funext z; simp [Set.indicator]
    refine Measurable.add (Measurable.mul ?_ ((hg true).comp (measurable_snd.comp measurable_snd)))
      (Measurable.mul ?_ ((hg false).comp (measurable_snd.comp measurable_snd)))
    · rw [e1]; exact measurable_one.indicator h1
    · rw [e2]; exact measurable_one.indicator h2
  have hlhs : (fun ω => g (r.action n ω) (Y ω)) = fun ω => F (m.privateBelief n ω, Z ω) := by
    funext ω
    simp only [F, Z]
    by_cases h : realizedCutoff p τ n ω ≤ m.privateBelief n ω
    · have ha := (action_true_iff r n ω).2 h
      have h' : ¬ m.privateBelief n ω < realizedCutoff p τ n ω := not_lt.2 h
      rw [ha]; simp [Set.indicator, h, h']
    · have h' := not_le.1 h
      have ha := (action_false_iff r n ω).2 h'
      rw [ha]; simp [Set.indicator, h, h']
  rw [hlhs, lintegral_private r θ n Z hZ F hF]
  congr 1
  funext ω
  have hq : Measurable (m.privateBelief n) := (iid m θ).1 n
  simp only [F, Z]
  rw [lintegral_add_left ((measurable_one.indicator measurableSet_Ici).mul_const _),
    lintegral_mul_const _ (measurable_one.indicator measurableSet_Ici),
    lintegral_mul_const _ (measurable_one.indicator measurableSet_Iio),
    lintegral_indicator_one measurableSet_Ici, lintegral_indicator_one measurableSet_Iio,
    Measure.map_apply hq measurableSet_Ici, Measure.map_apply hq measurableSet_Iio]
  have e1 : m.privateBelief n ⁻¹' Ici (realizedCutoff p τ n ω) =
      {ω' | realizedCutoff p τ n ω ≤ m.privateBelief n ω'} := rfl
  have e2 : m.privateBelief n ⁻¹' Iio (realizedCutoff p τ n ω) =
      {ω' | m.privateBelief n ω' < realizedCutoff p τ n ω} := rfl
  rw [e1, e2, measure_ge hc, measure_lt hc]

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

/-! ### Positivity of the conditional CDFs on the open unit interval -/

/-- The four CDF values are strictly inside `(0,1)` at every interior cutoff. -/
def CDFPos (m : Model Ω) : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 →
    0 < highCDF m μ ∧ 0 < lowCDF m μ ∧ highCDF m μ < 1 ∧ lowCDF m μ < 1

lemma cdfPos_of {α : ℝ} (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m) (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) : CDFPos m := by
  obtain ⟨⟨cl, Cl, δl, hcl, -, hδl, hl⟩, ⟨ch, Ch, δh, hch, -, hδh, hh⟩⟩ :=
    lemma_3 m α hcont hbayes hsymm htail
  have hpos_h : ∀ μ, 0 < μ → 0 < highCDF m μ := by
    intro μ hμ
    set q := min μ (δh / 2)
    have hq : 0 < q := lt_min hμ (by linarith)
    have h1 := (hh q hq (lt_of_le_of_lt (min_le_right _ _) (by linarith))).1
    have h2 : highCDF m q ≤ highCDF m μ := cdf_mono m true (min_le_left _ _)
    have h3 : 0 < ch * Real.rpow q (α + 1) := mul_pos hch (Real.rpow_pos_of_pos hq _)
    linarith
  have hpos_l : ∀ μ, 0 < μ → 0 < lowCDF m μ := by
    intro μ hμ
    set q := min μ (δl / 2)
    have hq : 0 < q := lt_min hμ (by linarith)
    have h1 := (hl q hq (lt_of_le_of_lt (min_le_right _ _) (by linarith))).1
    have h2 : lowCDF m q ≤ lowCDF m μ := cdf_mono m false (min_le_left _ _)
    have h3 : 0 < cl * Real.rpow q α := mul_pos hcl (Real.rpow_pos_of_pos hq _)
    linarith
  intro μ h0 h1
  have s1 := hsymm μ ⟨h0.le, h1.le⟩
  have s2 := hsymm (1 - μ) ⟨by linarith, by linarith⟩
  simp only [sub_sub_cancel] at s2
  have a := hpos_l (1 - μ) (by linarith)
  have b := hpos_h (1 - μ) (by linarith)
  exact ⟨hpos_h μ h0, hpos_l μ h0, by linarith, by linarith⟩

lemma cdf_pos (h : CDFPos m) (θ : Bool) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    0 < cdf m θ μ ∧ cdf m θ μ < 1 := by
  obtain ⟨a, b, c, d⟩ := h μ h0 h1
  cases θ
  · exact ⟨b, d⟩
  · exact ⟨a, c⟩

/-! ### The cutoff lies in `(0,1)` -/

lemma privateBeliefCutoff_mem {ν t : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (ht : |t| < 1) :
    0 < privateBeliefCutoff ν t ∧ privateBeliefCutoff ν t < 1 := by
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have a : 0 < (1 - ν) * (1 - t) := mul_pos (by linarith) (by linarith)
  have b : 0 < ν * (1 + t) := mul_pos hν0 (by linarith)
  unfold privateBeliefCutoff
  constructor
  · exact div_pos a (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

lemma cutoff_mem (r : Process m p τ) (n : ℕ) (ω : Ω) :
    0 < realizedCutoff p τ n ω ∧ realizedCutoff p τ n ω < 1 := by
  obtain ⟨h0, h1⟩ := r.social_interior n ω
  exact privateBeliefCutoff_mem h0 h1 (τ.interior_lt_one n _ h0 h1)

/-! ### Logistic function -/

/-- The logistic function. -/
def expit (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

lemma expit_logOdds {π : ℝ} (h0 : 0 < π) (h1 : π < 1) : expit (logOdds π) = π := by
  unfold expit logOdds
  have h : 0 < π / (1 - π) := div_pos h0 (by linarith)
  rw [Real.exp_log h]
  have : (1 - π) ≠ 0 := by linarith
  field_simp
  ring

lemma expit_logOdds_add {π x y : ℝ} (h0 : 0 < π) (h1 : π < 1) (hx : 0 < x) (hy : 0 < y) :
    expit (logOdds π + Real.log (x / y)) = π * x / (π * x + (1 - π) * y) := by
  unfold expit logOdds
  have h : 0 < π / (1 - π) := div_pos h0 (by linarith)
  rw [Real.exp_add, Real.exp_log h, Real.exp_log (div_pos hx hy)]
  have : (1 - π) ≠ 0 := by linarith
  have : y ≠ 0 := hy.ne'
  field_simp
  ring

lemma measurable_logOdds : Measurable logOdds := by
  unfold logOdds; fun_prop

lemma measurable_expit : Measurable expit := by
  unfold expit; fun_prop

lemma measurable_highUpdate (m : Model Ω) : Measurable (highUpdate m) := by
  unfold highUpdate
  have h1 : Measurable (highCDF m) := cdf_measurable m true
  have h2 : Measurable (lowCDF m) := cdf_measurable m false
  exact Real.measurable_log.comp ((measurable_const.sub h1).div (measurable_const.sub h2))

lemma measurable_lowUpdate (m : Model Ω) : Measurable (lowUpdate m) := by
  unfold lowUpdate
  have h1 : Measurable (highCDF m) := cdf_measurable m true
  have h2 : Measurable (lowCDF m) := cdf_measurable m false
  exact Real.measurable_log.comp (h1.div h2)

/-- The update applied after action `b` at cutoff `μ`. -/
def update (m : Model Ω) (b : Bool) (μ : ℝ) : ℝ := if b then highUpdate m μ else lowUpdate m μ

lemma measurable_update (m : Model Ω) (b : Bool) : Measurable (update m b) := by
  cases b
  · exact measurable_lowUpdate m
  · exact measurable_highUpdate m

lemma planner_succ (r : Process m p τ) (n : ℕ) (ω : Ω) :
    p.plannerBelief (n + 1) ω = expit (logOdds (p.plannerBelief n ω) +
      update m (r.action n ω) (realizedCutoff p τ n ω)) := by
  have h := r.planner_update n ω
  have e : update m (r.action n ω) (realizedCutoff p τ n ω) =
      (if r.action n ω then highUpdate m (realizedCutoff p τ n ω)
        else lowUpdate m (realizedCutoff p τ n ω)) := by
    unfold update; cases r.action n ω <;> rfl
  rw [e, ← h, expit_logOdds (r.planner_interior _ _).1 (r.planner_interior _ _).2]

/-- The planner belief is measurable with respect to the planner history. -/
theorem planner_meas_history (r : Process m p τ) (n : ℕ) :
    Measurable[plannerHistory p r.action n] (p.plannerBelief n) := by
  induction n with
  | zero =>
    have : p.plannerBelief 0 = fun _ => 1 / 2 := funext r.planner_initial
    rw [this]; exact measurable_const
  | succ n ih =>
    have e : p.plannerBelief (n + 1) = fun ω => expit (logOdds (p.plannerBelief n ω) +
        update m (r.action n ω) (realizedCutoff p τ n ω)) := funext (planner_succ r n)
    rw [e]
    have hπ : Measurable[plannerHistory p r.action (n + 1)] (p.plannerBelief n) :=
      ih.mono (history_mono r (Nat.le_succ n)) le_rfl
    have hμ : Measurable[plannerHistory p r.action (n + 1)] (realizedCutoff p τ n) :=
      (cutoff_meas_before r n).mono (before_le_history_succ r n) le_rfl
    have ha := action_meas_succ r n
    have hU : Measurable[plannerHistory p r.action (n + 1)]
        (fun ω => update m (r.action n ω) (realizedCutoff p τ n ω)) := by
      have : (fun ω => update m (r.action n ω) (realizedCutoff p τ n ω)) =
          fun ω => if r.action n ω = true then highUpdate m (realizedCutoff p τ n ω)
            else lowUpdate m (realizedCutoff p τ n ω) := by
        funext ω; unfold update; cases r.action n ω <;> rfl
      rw [this]
      refine Measurable.ite ?_ ((measurable_highUpdate m).comp hμ)
        ((measurable_lowUpdate m).comp hμ)
      exact ha (measurableSet_singleton true)
    exact measurable_expit.comp ((measurable_logOdds.comp hπ).add hU)

lemma planner_meas_before (r : Process m p τ) (n : ℕ) :
    Measurable[before r n] (p.plannerBelief n) :=
  (planner_meas_history r n).mono (history_le_before r n) le_rfl

/-! ### Garbling in function form -/

lemma law_garbling (r : Process m p τ) (n : ℕ) : ∃ κ : Ω → Measure ℝ,
    (∀ ω, IsProbabilityMeasure (κ ω)) ∧ Measurable[plannerHistory p r.action n] κ ∧
    ∀ θ : Bool, ∀ A : Set Ω, MeasurableSet[plannerHistory p r.action n] A →
      ∀ B : Set ℝ, MeasurableSet B →
        law m θ (A ∩ p.socialBelief n ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂law m θ := by
  obtain ⟨κ, h1, h2, h3⟩ := r.disclosure_garbling n
  refine ⟨κ, h1, h2, fun θ A hA B hB => ?_⟩
  cases θ
  · exact (h3 A hA B hB).2
  · exact (h3 A hA B hB).1

/-- If `w` is measurable with respect to the planner history, integrating `w` against the
event `ν_n ∈ B` is the same as integrating it against the garbling probability of `B`. -/
theorem lintegral_garbling (r : Process m p τ) (n : ℕ) (κ : Ω → Measure ℝ)
    (hκ : Measurable[plannerHistory p r.action n] κ)
    (hg : ∀ θ : Bool, ∀ A : Set Ω, MeasurableSet[plannerHistory p r.action n] A →
      ∀ B : Set ℝ, MeasurableSet B →
        law m θ (A ∩ p.socialBelief n ⁻¹' B) = ∫⁻ ω in A, κ ω B ∂law m θ)
    (θ : Bool) (B : Set ℝ) (hB : MeasurableSet B) (w : Ω → ℝ≥0∞)
    (hw : Measurable[plannerHistory p r.action n] w) :
    ∫⁻ ω, (p.socialBelief n ⁻¹' B).indicator w ω ∂law m θ = ∫⁻ ω, κ ω B * w ω ∂law m θ := by
  have hle : plannerHistory p r.action n ≤ ‹MeasurableSpace Ω› := history_le r n
  have hκB : Measurable[plannerHistory p r.action n] (fun ω => κ ω B) :=
    (Measure.measurable_coe hB).comp hκ
  have hS : MeasurableSet (p.socialBelief n ⁻¹' B) := p.measurable_social n hB
  have heq : ((law m θ).restrict (p.socialBelief n ⁻¹' B)).trim hle =
      ((law m θ).withDensity (fun ω => κ ω B)).trim hle := by
    refine @Measure.ext _ (plannerHistory p r.action n) _ _ (fun A hA => ?_)
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA,
      Measure.restrict_apply (hle A hA), withDensity_apply _ (hle A hA), hg θ A hA B hB]
  rw [lintegral_indicator hS, ← lintegral_trim hle hw, heq, lintegral_trim hle hw,
    lintegral_withDensity_eq_lintegral_mul _ (hκB.mono hle le_rfl) (hw.mono hle le_rfl)]
  rfl

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

/-- The Bernoulli Hellinger affinity of the two conditional action laws at cutoff `μ`. -/
def affinity (m : Model Ω) (μ : ℝ) : ℝ :=
  Real.sqrt (highCDF m μ * lowCDF m μ) + Real.sqrt ((1 - highCDF m μ) * (1 - lowCDF m μ))

/-- Sign used for the statewise exponential supermartingale. -/
def sgn (θ : Bool) : ℝ := if θ then -1 else 1

lemma exp_half_log {z : ℝ} (hz : 0 < z) : Real.exp (Real.log z / 2) = Real.sqrt z := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz]; ring_nf

lemma mul_exp_neg_half_log {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    X * Real.exp (-1 * Real.log (X / Y) / 2) = Real.sqrt (X * Y) := by
  have e : -1 * Real.log (X / Y) / 2 = Real.log (Y / X) / 2 := by
    rw [show Y / X = (X / Y)⁻¹ by rw [inv_div], Real.log_inv]; ring
  rw [e, exp_half_log (div_pos hY hX)]
  rw [show X * Real.sqrt (Y / X) = Real.sqrt (X ^ 2) * Real.sqrt (Y / X) by
    rw [Real.sqrt_sq hX.le], ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp

lemma mul_exp_half_log {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Y * Real.exp (1 * Real.log (X / Y) / 2) = Real.sqrt (X * Y) := by
  rw [one_mul, exp_half_log (div_pos hX hY)]
  rw [show Y * Real.sqrt (X / Y) = Real.sqrt (Y ^ 2) * Real.sqrt (X / Y) by
    rw [Real.sqrt_sq hY.le], ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp

lemma affinity_le_one (m : Model Ω) (μ : ℝ) : affinity m μ ≤ 1 := by
  unfold affinity
  have a0 := cdf_nonneg m true μ
  have a1 := cdf_le_one m true μ
  have b0 := cdf_nonneg m false μ
  have b1 := cdf_le_one m false μ
  simp only [cdf, if_true, Bool.false_eq_true, if_false] at a0 a1 b0 b1
  have h1 : Real.sqrt (highCDF m μ * lowCDF m μ) ≤ (highCDF m μ + lowCDF m μ) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (highCDF m μ - lowCDF m μ)]
  have h2 : Real.sqrt ((1 - highCDF m μ) * (1 - lowCDF m μ)) ≤
      ((1 - highCDF m μ) + (1 - lowCDF m μ)) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (highCDF m μ - lowCDF m μ)]
  linarith

lemma affinity_nonneg (m : Model Ω) (μ : ℝ) : 0 ≤ affinity m μ := by
  unfold affinity; positivity

/-- One step of the statewise exponential identity: conditional on the history, the
expected factor `exp(∓Δℓ/2)` is the Hellinger affinity at the current cutoff. -/
theorem one_step (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (θ : Bool) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (sgn θ * logOdds (p.plannerBelief (n + 1) ω) / 2)) ∂law m θ =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (sgn θ * logOdds (p.plannerBelief n ω) / 2)) *
        ENNReal.ofReal (affinity m (realizedCutoff p τ n ω)) ∂law m θ := by
  let Y : Ω → ℝ × ℝ := fun ω => (p.plannerBelief n ω, realizedCutoff p τ n ω)
  have hY : Measurable[before r n] Y := (planner_meas_before r n).prodMk (cutoff_meas_before r n)
  let g : Bool → ℝ × ℝ → ℝ≥0∞ := fun b y =>
    ENNReal.ofReal (Real.exp (sgn θ * (logOdds y.1 + update m b y.2) / 2))
  have hg : ∀ b, Measurable (g b) := fun b =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul ((measurable_logOdds.comp measurable_fst).add
        ((measurable_update m b).comp measurable_snd))).div_const _))
  have hl : (fun ω => ENNReal.ofReal (Real.exp (sgn θ * logOdds (p.plannerBelief (n + 1) ω) / 2)))
      = fun ω => g (r.action n ω) (Y ω) := by
    funext ω
    simp only [g, Y]
    rw [r.planner_update n ω]
    unfold update; cases r.action n ω <;> rfl
  rw [hl, lintegral_action hc r θ n Y hY g hg]
  apply lintegral_congr; intro ω
  obtain ⟨μ0, μ1⟩ := cutoff_mem r n ω
  obtain ⟨a, b, c, d⟩ := hpos _ μ0 μ1
  simp only [g, Y]
  set μ := realizedCutoff p τ n ω
  set ℓ := logOdds (p.plannerBelief n ω)
  have split : ∀ U : ℝ, Real.exp (sgn θ * (ℓ + U) / 2) =
      Real.exp (sgn θ * ℓ / 2) * Real.exp (sgn θ * U / 2) := by
    intro U; rw [← Real.exp_add]; ring_nf
  rw [split, split, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have key : (1 - cdf m θ μ) * Real.exp (sgn θ * update m true μ / 2) +
      cdf m θ μ * Real.exp (sgn θ * update m false μ / 2) = affinity m μ := by
    unfold affinity update highUpdate lowUpdate
    cases θ
    · simp only [cdf, sgn, Bool.false_eq_true, if_false, if_true]
      rw [mul_exp_half_log (sub_pos.2 c) (sub_pos.2 d), mul_exp_half_log a b]
      ring
    · simp only [cdf, sgn, if_true, Bool.false_eq_true, if_false]
      rw [mul_exp_neg_half_log (sub_pos.2 c) (sub_pos.2 d), mul_exp_neg_half_log a b]
      ring
  have hF0 := cdf_nonneg m θ μ
  have hF1 := cdf_le_one m θ μ
  rw [← key, ENNReal.ofReal_add (by positivity) (by nlinarith [Real.exp_pos (sgn θ * update m false μ / 2)]),
    ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul hF0]
  ring

end SocialLearningInefficiency.Main.Infra


noncomputable section
open Filter Set
open scoped Topology Nat

namespace SocialLearningInefficiency.Main.Infra

lemma summable_rpow_mul_exp_neg {a K q : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hq : 0 < q) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ a * Real.exp (-(K * (n : ℝ) ^ q))) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, a + 2 ≤ q * j := by
    refine ⟨⌈(a + 2) / q⌉₊, ?_⟩
    have := Nat.le_ceil ((a + 2) / q)
    rw [div_le_iff₀ hq] at this; linarith
  apply (summable_nat_add_iff 1).1
  set C : ℝ := 2 ^ a * (j ! : ℝ) / K ^ j
  have hC : 0 ≤ C := by positivity
  have hs : Summable (fun n : ℕ => C * ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
    refine (h.mul_left C).congr fun n => ?_
    push_cast; ring_nf
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  push_cast
  set x : ℝ := (n : ℝ) + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hx0 : 0 < x := by linarith
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx0 q
  have hfact : (K * x ^ q) ^ j / (j ! : ℝ) ≤ Real.exp (K * x ^ q) :=
    Real.pow_div_factorial_le_exp (K * x ^ q) (by positivity) j
  have hpow : (K * x ^ q) ^ j = K ^ j * x ^ (q * j) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ q), ← Real.rpow_mul hx0.le]
  have hexp : Real.exp (-(K * x ^ q)) ≤ (j ! : ℝ) / (K ^ j * x ^ (q * j)) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    rw [hpow] at hfact
    rw [div_le_iff₀ (by positivity)] at hfact
    linarith
  have h2 : (x + 1) ^ a ≤ 2 ^ a * x ^ a := by
    rw [← Real.mul_rpow (by norm_num) hx0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) ha
  have hdecay : x ^ a / x ^ (q * j) ≤ x ^ (-2 : ℝ) := by
    rw [← Real.rpow_sub hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  calc (x + 1) ^ a * Real.exp (-(K * x ^ q))
      ≤ (2 ^ a * x ^ a) * ((j ! : ℝ) / (K ^ j * x ^ (q * j))) :=
        mul_le_mul h2 hexp (Real.exp_pos _).le (by positivity)
    _ = C * (x ^ a / x ^ (q * j)) := by simp only [C]; field_simp
    _ ≤ C * x ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hdecay hC

lemma cutoffFloor_pos {β η : ℝ} (hη : 0 < η) (n : ℕ) : 0 < cutoffFloor β η n := by
  unfold cutoffFloor
  exact mul_pos hη (Real.rpow_pos_of_pos (by positivity) _)

lemma cutoffFloor_le {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (n : ℕ) : cutoffFloor β η n ≤ η := by
  unfold cutoffFloor
  have : Real.rpow ((n : ℝ) + 1) (-1 / β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by
      have : 0 < 1 / β := by positivity
      rw [neg_div]; linarith)
  nlinarith

lemma cutoffFloor_tendsto {β η : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => cutoffFloor β η n) atTop (𝓝 0) := by
  unfold cutoffFloor
  have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / β))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by positivity)
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := (h1.comp h2).const_mul η
  simp only [mul_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp, neg_div]
  rfl

lemma cutoffFloor_rpow {α β η : ℝ} (hη : 0 < η) (n : ℕ) :
    Real.rpow (cutoffFloor β η n) α = η ^ α * ((n : ℝ) + 1) ^ (-(α / β)) := by
  unfold cutoffFloor
  change (η * ((n : ℝ) + 1) ^ (-1 / β)) ^ α = _
  rw [Real.mul_rpow hη.le (by positivity), ← Real.rpow_mul (by positivity)]
  congr 2; ring

/-- The summability estimate at the heart of Lemma 6. -/
theorem lemma6_series {α β η κ : ℝ} (hα : 0 < α) (hβα : α < β) (hη : 0 < η) (hη2 : η < 1 / 2)
    (hκ : 0 < κ) (N0 : ℕ) :
    Summable (fun n : ℕ => Real.exp (logOdds (1 - cutoffFloor β η n) / 2 -
      ∑ i ∈ Finset.range (n - N0), κ * Real.rpow (cutoffFloor β η (N0 + i)) α)) := by
  have hβ : 0 < β := hα.trans hβα
  set pp := α / β with hpp
  have hp0 : 0 < pp := div_pos hα hβ
  have hp1 : pp < 1 := by rw [div_lt_one hβ]; exact hβα
  set K := κ * η ^ α / 2 with hK
  have hK0 : 0 < K := by positivity
  set a := 1 / (2 * β)
  have ha : 0 ≤ a := by positivity
  have hS := (summable_rpow_mul_exp_neg ha hK0 (sub_pos.2 hp1)).mul_left (η ^ (-(1 / 2 : ℝ)))
  apply (summable_nat_add_iff (2 * N0 + 1)).1
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_nat_add_iff (2 * N0 + 1)).2 hS)
  set N := n + (2 * N0 + 1) with hN
  have hNpos : (0 : ℝ) < N := by positivity
  set c := cutoffFloor β η N
  have hc0 : 0 < c := cutoffFloor_pos hη N
  have hc1 : c ≤ η := cutoffFloor_le hβ hη N
  -- bound on the log odds term
  have hlog : logOdds (1 - c) ≤ -Real.log η + (1 / β) * Real.log ((N : ℝ) + 1) := by
    unfold logOdds
    rw [sub_sub_cancel]
    have h1 : Real.log ((1 - c) / c) ≤ Real.log (1 / c) :=
      Real.log_le_log (div_pos (by linarith) hc0) (div_le_div_of_nonneg_right (by linarith) hc0.le)
    have h2 : Real.log (1 / c) = -Real.log η + (1 / β) * Real.log ((N : ℝ) + 1) := by
      simp only [c, cutoffFloor, Real.rpow_eq_pow]
      rw [one_div, Real.log_inv, Real.log_mul hη.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity)]
      ring
    linarith
  -- lower bound on the sum
  have hd : (N - N0 : ℕ) = n + N0 + 1 := by omega
  have hsum : K * (N : ℝ) ^ (1 - pp) ≤
      ∑ i ∈ Finset.range (N - N0), κ * Real.rpow (cutoffFloor β η (N0 + i)) α := by
    have hterm : ∀ i ∈ Finset.range (N - N0),
        κ * η ^ α * (N : ℝ) ^ (-pp) ≤ κ * Real.rpow (cutoffFloor β η (N0 + i)) α := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [cutoffFloor_rpow hη, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      have : N0 + i + 1 ≤ N := by omega
      exact_mod_cast this
    have := Finset.card_nsmul_le_sum _ _ _ hterm
    rw [Finset.card_range, nsmul_eq_mul] at this
    refine le_trans ?_ this
    rw [hd]
    have hN1 : (N : ℝ) ≤ 2 * ((n + N0 + 1 : ℕ) : ℝ) := by
      have : N ≤ 2 * (n + N0 + 1) := by omega
      exact_mod_cast this
    have e : (N : ℝ) ^ (1 - pp) = (N : ℝ) * (N : ℝ) ^ (-pp) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv]
    rw [e]
    have hNp : 0 ≤ (N : ℝ) ^ (-pp) := by positivity
    have hk : 0 ≤ κ * η ^ α * (N : ℝ) ^ (-pp) / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hN1 hk
    simp only [K]
    nlinarith
  calc Real.exp (logOdds (1 - c) / 2 -
        ∑ i ∈ Finset.range (N - N0), κ * Real.rpow (cutoffFloor β η (N0 + i)) α)
      ≤ Real.exp ((-Real.log η + (1 / β) * Real.log ((N : ℝ) + 1)) / 2 -
          K * (N : ℝ) ^ (1 - pp)) := by
        apply Real.exp_le_exp.2; linarith
    _ = η ^ (-(1 / 2 : ℝ)) * (((N : ℝ) + 1) ^ a * Real.exp (-(K * (N : ℝ) ^ (1 - pp)))) := by
        rw [Real.rpow_def_of_pos hη (-(1 / 2 : ℝ)),
          Real.rpow_def_of_pos (show (0 : ℝ) < (N : ℝ) + 1 by positivity) a, ← Real.exp_add,
          ← Real.exp_add]
        congr 1; simp only [a]; ring

end SocialLearningInefficiency.Main.Infra


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SocialLearningInefficiency.Main.Infra

set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {p : DisclosurePolicy m}
  {τ : TransferScheme}

lemma tsum_ne_top_of_eventually {f : ℕ → ℝ≥0∞} {b : ℕ → ℝ} (N : ℕ) (hb0 : ∀ n, 0 ≤ b n)
    (hb : Summable b) (hf1 : ∀ n, f n ≤ 1) (hfb : ∀ n ≥ N, f n ≤ ENNReal.ofReal (b n)) :
    ∑' n, f n ≠ ⊤ := by
  have hle : ∀ n, f n ≤ ENNReal.ofReal (b n) + (if n < N then 1 else 0) := by
    intro n
    by_cases hn : n < N
    · simp only [hn, if_true]; exact (hf1 n).trans le_add_self
    · simp only [hn, if_false, add_zero]; exact hfb n (not_lt.1 hn)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg hb0 hb]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
    simp only [Finset.mem_range] at hn; simp [hn])]
  exact ENNReal.sum_ne_top.2 fun n _ => by split_ifs <;> simp

lemma logOdds_lt {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1) : logOdds x < logOdds y := by
  unfold logOdds
  apply Real.log_lt_log (div_pos hx0 (by linarith))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma logOdds_one_sub {c : ℝ} : logOdds c = -logOdds (1 - c) := by
  unfold logOdds
  rw [sub_sub_cancel, show c / (1 - c) = ((1 - c) / c)⁻¹ by rw [inv_div], Real.log_inv]

/-- The statewise exponential moment. -/
def expMoment (m : Model Ω) (p : DisclosurePolicy m) (θ : Bool) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (sgn θ * logOdds (p.plannerBelief n ω) / 2)) ∂law m θ

lemma expMoment_zero (r : Process m p τ) (θ : Bool) : expMoment m p θ 0 = 1 := by
  unfold expMoment
  have : ∀ ω, logOdds (p.plannerBelief 0 ω) = 0 := by
    intro ω; rw [r.planner_initial]; unfold logOdds; norm_num
  simp [this]

lemma expMoment_step (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (θ : Bool) (n : ℕ) (a : ℝ) (ha : ∀ ω, affinity m (realizedCutoff p τ n ω) ≤ a) :
    expMoment m p θ (n + 1) ≤ ENNReal.ofReal a * expMoment m p θ n := by
  unfold expMoment
  rw [one_step hpos hc r θ n, ← lintegral_const_mul]
  · apply lintegral_mono; intro ω
    simp only
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (ha ω)) zero_le
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_logOdds.comp (p.measurable_planner n))).div_const _))

lemma expMoment_le_one (hpos : CDFPos m) (hc : ContinuousPrivateCDFs m) (r : Process m p τ)
    (θ : Bool) (n : ℕ) : expMoment m p θ n ≤ 1 := by
  induction n with
  | zero => rw [expMoment_zero r θ]
  | succ n ih =>
    calc expMoment m p θ (n + 1) ≤ ENNReal.ofReal 1 * expMoment m p θ n :=
          expMoment_step hpos hc r θ n 1 fun ω => affinity_le_one m _
      _ ≤ 1 := by rw [ENNReal.ofReal_one, one_mul]; exact ih

lemma measurable_expFactor (θ : Bool) (n : ℕ) : Measurable fun ω => ENNReal.ofReal
    (Real.exp (sgn θ * logOdds (p.plannerBelief n ω) / 2)) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_logOdds.comp (p.measurable_planner n))).div_const _))

lemma markov_gen (θ : Bool) (n : ℕ) (S : Set Ω) (hSm : MeasurableSet S) (B : ℝ)
    (hS : ∀ ω ∈ S, 0 ≤ B + sgn θ * logOdds (p.plannerBelief n ω)) :
    law m θ S ≤ ENNReal.ofReal (Real.exp (B / 2)) * expMoment m p θ n := by
  unfold expMoment
  rw [← lintegral_const_mul _ (measurable_expFactor θ n), ← lintegral_indicator_one hSm]
  apply lintegral_mono; intro ω
  by_cases h : ω ∈ S
  · simp only
    rw [Set.indicator_of_mem h, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_exp
    have := hS ω h
    linarith
  · rw [Set.indicator_of_notMem h]; exact zero_le

/-- Lemma 6 (arXiv:2602.08812v2, p. 25), local proof. -/
theorem lemma6_main {α β η : ℝ} (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m) (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (hβα : α < β) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ),
      FullDisclosure p →
      (∀ n ω, cutoffFloor β η n ≤ realizedCutoff p τ n ω ∧
        realizedCutoff p τ n ω ≤ 1 - cutoffFloor β η n) →
      (∑' n : ℕ, m.highLaw {ω | p.plannerBelief n ω < 1 - cutoffFloor β η n}) < ⊤ ∧
        (∑' n : ℕ, m.lowLaw {ω | p.plannerBelief n ω > cutoffFloor β η n}) < ⊤ := by
  intro p τ r _ hcut
  obtain ⟨hη0, hη1⟩ := hη
  have hα : 0 < α := htail.1
  have hβ : 0 < β := hα.trans hβα
  have hpos := cdfPos_of hcont hbayes hsymm htail
  obtain ⟨κ, δ, hκ, hδ, h5⟩ := lemma_5 m α hcont hbayes hsymm htail
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    ((cutoffFloor_tendsto (η := η) hβ).eventually (gt_mem_nhds hδ))
  set c := cutoffFloor β η
  have hc0 : ∀ n, 0 < c n := cutoffFloor_pos hη0
  have hc1 : ∀ n, c n < 1 / 2 := fun n => lt_of_le_of_lt (cutoffFloor_le hβ hη0 n) hη1
  -- decay of the exponential moments
  have hdecay : ∀ θ : Bool, ∀ d : ℕ, expMoment m p θ (N0 + d) ≤ ENNReal.ofReal (Real.exp
      (-∑ i ∈ Finset.range d, κ * Real.rpow (c (N0 + i)) α)) := by
    intro θ d
    induction d with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero,
        ENNReal.ofReal_one, add_zero]
      exact expMoment_le_one hpos hcont r θ N0
    | succ d ih =>
      have hstep := expMoment_step hpos hcont r θ (N0 + d) (1 - κ * Real.rpow (c (N0 + d)) α)
        (fun ω => h5 (c (N0 + d)) (hc0 _) (hN0 _ (by omega)) _ (hcut _ ω).1 (hcut _ ω).2)
      calc expMoment m p θ (N0 + (d + 1)) = expMoment m p θ (N0 + d + 1) := by rw [add_assoc]
        _ ≤ ENNReal.ofReal (1 - κ * Real.rpow (c (N0 + d)) α) * expMoment m p θ (N0 + d) := hstep
        _ ≤ ENNReal.ofReal (Real.exp (-(κ * Real.rpow (c (N0 + d)) α))) *
            ENNReal.ofReal (Real.exp (-∑ i ∈ Finset.range d, κ * Real.rpow (c (N0 + i)) α)) := by
          apply mul_le_mul' (ENNReal.ofReal_le_ofReal _) ih
          linarith [Real.add_one_le_exp (-(κ * Real.rpow (c (N0 + d)) α))]
        _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_range_succ]
          ring_nf
  have hseries := lemma6_series hα hβα hη0 hη1 hκ N0
  set b : ℕ → ℝ := fun n => Real.exp (logOdds (1 - c n) / 2 -
      ∑ i ∈ Finset.range (n - N0), κ * Real.rpow (c (N0 + i)) α)
  have hbound : ∀ θ : Bool, ∀ n ≥ N0, ENNReal.ofReal (Real.exp (logOdds (1 - c n) / 2)) *
      expMoment m p θ n ≤ ENNReal.ofReal (b n) := by
    intro θ n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (mul_le_mul_of_nonneg_left (hdecay θ d) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp only [b, Nat.add_sub_cancel_left]
    apply le_of_eq; congr 1
  constructor
  · apply lt_top_iff_ne_top.2
    refine tsum_ne_top_of_eventually N0 (fun n => (Real.exp_pos _).le) hseries
      (fun n => prob_le_one) (fun n hn => ?_)
    refine le_trans ?_ (hbound true n hn)
    have := markov_gen (m := m) (p := p) true n {ω | p.plannerBelief n ω < 1 - c n}
      (measurableSet_lt (p.measurable_planner n) measurable_const) (logOdds (1 - c n)) (by
        intro ω hω
        obtain ⟨h0, -⟩ := r.planner_interior n ω
        have := logOdds_lt h0 hω (by linarith [hc0 n])
        simp only [sgn, if_true]; linarith)
    exact this
  · apply lt_top_iff_ne_top.2
    refine tsum_ne_top_of_eventually N0 (fun n => (Real.exp_pos _).le) hseries
      (fun n => prob_le_one) (fun n hn => ?_)
    refine le_trans ?_ (hbound false n hn)
    have := markov_gen (m := m) (p := p) false n {ω | p.plannerBelief n ω > c n}
      (measurableSet_lt measurable_const (p.measurable_planner n)) (logOdds (1 - c n)) (by
        intro ω hω
        obtain ⟨-, h1⟩ := r.planner_interior n ω
        have := logOdds_lt (hc0 n) hω h1
        rw [logOdds_one_sub] at this
        simp only [sgn, Bool.false_eq_true, if_false]; linarith)
    exact this

end SocialLearningInefficiency.Main.Infra


open SocialLearningInefficiency.Main

theorem solution {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α β η : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (hβα : α < β) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ),
      FullDisclosure p →
      (∀ n ω, cutoffFloor β η n ≤ realizedCutoff p τ n ω ∧
        realizedCutoff p τ n ω ≤ 1 - cutoffFloor β η n) →
      (∑' n : ℕ, m.highLaw {ω | p.plannerBelief n ω < 1 - cutoffFloor β η n}) < ⊤ ∧
        (∑' n : ℕ, m.lowLaw {ω | p.plannerBelief n ω > cutoffFloor β η n}) < ⊤ :=
  SocialLearningInefficiency.Main.Infra.lemma6_main hcont hbayes hsymm htail hβα hη
