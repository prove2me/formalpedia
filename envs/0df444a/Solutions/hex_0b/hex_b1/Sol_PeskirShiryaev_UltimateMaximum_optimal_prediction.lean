-- Prove2me | solution 1 for PeskirShiryaev.UltimateMaximum.optimal_prediction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:48:24.946855+00:00
-- url     : https://prove2.me/submissions/51c3144e-bd8d-4f1f-8a96-50dee56327eb

import Mathlib
import Definitions.hex_e8.hex_09.Def_PeskirShiryaev_UltimateMaximum_predictionModel
import Theorems.hex_1c.hex_a8.Thm_PeskirShiryaev_UltimateMaximum_brownian_drawdown_second_moment
import Theorems.hex_13.hex_be.Thm_PeskirShiryaev_UltimateMaximum_maximum_identDistrib_abs
import Theorems.hex_cc.hex_1d.Thm_PeskirShiryaev_UltimateMaximum_gaussian_max_square_bound
import Theorems.hex_2a.hex_a7.Thm_PeskirShiryaev_UltimateMaximum_candidate_equations

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PeskirShiryaev.UltimateMaximum.PSI

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

lemma maximum_eq_sSup_image (t : ℝ≥0) (ω : Ω) :
    maximum B t ω = sSup ((fun s => B s ω) '' Set.Icc 0 t) := by
  unfold maximum
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, ⟨bot_le, hs⟩, rfl⟩
  · rintro ⟨s, ⟨_, hs⟩, rfl⟩; exact ⟨s, hs, rfl⟩

lemma bdd_image (hcont : ∀ ω, Continuous (fun t => B t ω)) (t : ℝ≥0) (ω : Ω) :
    BddAbove ((fun s => B s ω) '' Set.Icc 0 t) :=
  (isCompact_Icc.image (hcont ω)).bddAbove

lemma le_maximum (hcont : ∀ ω, Continuous (fun t => B t ω)) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) : B s ω ≤ maximum B t ω := by
  rw [maximum_eq_sSup_image]
  exact le_csSup (bdd_image hcont t ω) ⟨s, ⟨bot_le, hst⟩, rfl⟩

lemma maximum_mem (hcont : ∀ ω, Continuous (fun t => B t ω)) (t : ℝ≥0) (ω : Ω) :
    ∃ s ≤ t, B s ω = maximum B t ω := by
  rw [maximum_eq_sSup_image]
  obtain ⟨s, hs, h⟩ := (isCompact_Icc.image (hcont ω)).sSup_mem
    ⟨_, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  exact ⟨s, hs.2, h⟩

lemma maximum_mono (hcont : ∀ ω, Continuous (fun t => B t ω)) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) : maximum B s ω ≤ maximum B t ω := by
  obtain ⟨r, hr, h⟩ := maximum_mem hcont s ω
  rw [← h]; exact le_maximum hcont (hr.trans hst) ω

lemma maximum_zero (ω : Ω) : maximum B 0 ω = B 0 ω := by
  unfold maximum
  have : {x : ℝ | ∃ s : ℝ≥0, s ≤ 0 ∧ B s ω = x} = {B 0 ω} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, nonpos_iff_eq_zero]
    constructor
    · rintro ⟨s, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨0, rfl, rfl⟩
  rw [this, csSup_singleton]

lemma maximum_shift (hcont : ∀ ω, Continuous (fun t => B t ω)) (t h : ℝ≥0) (ω : Ω) :
    maximum B (t + h) ω =
      max (maximum B t ω) (B t ω + maximum (fun s ω => B (t + s) ω - B t ω) h ω) := by
  have hW : ∀ ω, Continuous (fun s => (fun s ω => B (t + s) ω - B t ω) s ω) := fun ω =>
    ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  apply le_antisymm
  · obtain ⟨s, hs, hse⟩ := maximum_mem hcont (t + h) ω
    rw [← hse]
    rcases le_total s t with hst | hts
    · exact le_max_of_le_left (le_maximum hcont hst ω)
    · refine le_max_of_le_right ?_
      have h1 : s - t ≤ h := tsub_le_iff_left.2 hs
      have h2 := le_maximum hW h1 ω
      rw [add_tsub_cancel_of_le hts] at h2
      linarith
  · refine max_le (maximum_mono hcont le_self_add ω) ?_
    obtain ⟨s, hs, hse⟩ := maximum_mem hW h ω
    rw [← hse]
    have := le_maximum hcont (add_le_add_right hs t) ω
    linarith

lemma continuous_maximum (hcont : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) :
    Continuous (fun t => maximum B t ω) := by
  have key : ∀ t : ℝ≥0, maximum B t ω =
      sSup ((fun (p : ℝ≥0 × ℝ≥0) => B (p.2 * p.1) ω) ∘ (fun r => (t, r)) '' Set.Icc 0 1) := by
    intro t
    rw [maximum_eq_sSup_image]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Function.comp_apply]
    constructor
    · rintro ⟨s, ⟨_, hs⟩, rfl⟩
      rcases eq_or_ne t 0 with rfl | ht
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [nonpos_iff_eq_zero.1 hs]; simp
      · refine ⟨s / t, ⟨bot_le, div_le_one_of_le₀ hs bot_le⟩, ?_⟩
        rw [div_mul_cancel₀ s ht]
    · rintro ⟨r, ⟨_, hr⟩, rfl⟩
      exact ⟨r * t, ⟨bot_le, mul_le_of_le_one_left bot_le hr⟩, rfl⟩
  simp_rw [key]
  exact isCompact_Icc.continuous_sSup (f := fun t r => B (r * t) ω)
    ((hcont ω).comp (continuous_snd.mul continuous_fst))

noncomputable def supAbs (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  max (maximum B 1 ω) (maximum (fun t ω => -B t ω) 1 ω)

lemma abs_le_supAbs (hcont : ∀ ω, Continuous (fun t => B t ω)) {s : ℝ≥0} (hs : s ≤ 1)
    (ω : Ω) : |B s ω| ≤ supAbs B ω ∧ |maximum B s ω| ≤ supAbs B ω := by
  have hn : ∀ ω, Continuous (fun t => (fun t ω => -B t ω) t ω) := fun ω => (hcont ω).neg
  have h1 := le_maximum hcont hs ω
  have h2 := le_maximum hn hs ω
  have h3 := maximum_mono hcont hs ω
  have h4 := le_maximum hcont (le_refl s) ω
  unfold supAbs
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · have := le_max_right (maximum B 1 ω) (maximum (fun t ω => -B t ω) 1 ω); linarith
  · exact le_max_of_le_left h1
  · have := le_max_right (maximum B 1 ω) (maximum (fun t ω => -B t ω) 1 ω); linarith
  · exact le_max_of_le_left h3

lemma iSup_rat_eq (F : ℝ≥0 → ℝ) (hF : Continuous F) (t : ℝ≥0) :
    (⨆ q : ℚ, F ((min (q : ℝ) t).toNNReal)) = sSup (F '' Set.Icc 0 t) := by
  let cl : ℝ → ℝ≥0 := fun r => (min r t).toNNReal
  have hcl : Continuous cl := continuous_real_toNNReal.comp (continuous_id.min continuous_const)
  have hmem : ∀ r, cl r ∈ Set.Icc 0 t := fun r => ⟨bot_le, by
      show (min r t).toNNReal ≤ t
      rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _⟩
  have hfix : ∀ v ∈ Set.Icc (0:ℝ≥0) t, cl v = v := fun v hv => by
    show (min (v:ℝ) t).toNNReal = v
    rw [min_eq_left (NNReal.coe_le_coe.2 hv.2), Real.toNNReal_coe]
  apply IsLUB.ciSup_eq
  have hK : BddAbove (F '' Set.Icc 0 t) := (isCompact_Icc.image hF).bddAbove
  have hne : (F '' Set.Icc 0 t).Nonempty := ⟨_, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  have hL := isLUB_csSup hne hK
  refine ⟨?_, ?_⟩
  · rintro y ⟨q, rfl⟩
    exact hL.1 ⟨cl q, hmem q, rfl⟩
  · intro b hb
    apply hL.2
    rintro y ⟨v, hv, rfl⟩
    have hg : Continuous fun r : ℝ => F (cl r) := hF.comp hcl
    have := Rat.denseRange_cast.induction_on (p := fun r : ℝ => F (cl r) ≤ b)
      (v : ℝ) (isClosed_le hg continuous_const) (fun q => hb ⟨q, rfl⟩)
    rw [hfix v hv] at this
    exact this

lemma clamp_le (t : ℝ≥0) (q : ℚ) : (min (q : ℝ) t).toNNReal ≤ t := by
  rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _

variable [MeasurableSpace Ω]

lemma past_mono {s t : ℝ≥0} (hst : s ≤ t) : past B s ≤ past B t :=
  iSup₂_le fun r hr => le_iSup₂ (f := fun (r : ℝ≥0) (_ : r ≤ t) =>
    MeasurableSpace.comap (B r) inferInstance) r (hr.trans hst)

lemma past_le (hmeas : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    past B t ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun s _ => (hmeas s).comap_le

lemma measurable_past_eval {s t : ℝ≥0} (hst : s ≤ t) : Measurable[past B t] (B s) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun (r : ℝ≥0) (_ : r ≤ t) =>
    MeasurableSpace.comap (B r) inferInstance) s hst)

lemma past_eq_comap (t : ℝ≥0) :
    past B t = MeasurableSpace.comap (fun ω (v : Set.Iic t) => B v ω) MeasurableSpace.pi := by
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    exact le_iSup_of_le (⟨s, hs⟩ : Set.Iic t) le_rfl
  · refine iSup_le fun v => ?_
    exact le_iSup₂ (f := fun (r : ℝ≥0) (_ : r ≤ t) =>
      MeasurableSpace.comap (B r) inferInstance) (v : ℝ≥0) v.2

lemma measurable_maximum_past (hcont : ∀ ω, Continuous (fun t => B t ω)) {s t : ℝ≥0}
    (hst : s ≤ t) : Measurable[past B t] (maximum B s) := by
  have heq : maximum B s = fun ω => ⨆ q : ℚ, B ((min (q : ℝ) s).toNNReal) ω := by
    funext ω
    rw [maximum_eq_sSup_image, iSup_rat_eq (fun r => B r ω) (hcont ω) s]
  rw [heq]
  exact Measurable.iSup (fun q => measurable_past_eval ((clamp_le s q).trans hst))

lemma measurable_maximum (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t => B t ω)) (t : ℝ≥0) : Measurable (maximum B t) :=
  (measurable_maximum_past hcont le_rfl).mono (past_le hmeas t) le_rfl

lemma measurable_supAbs (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t => B t ω)) : Measurable (supAbs B) := by
  unfold supAbs
  exact (measurable_maximum hmeas hcont 1).max
    (measurable_maximum (B := fun t ω => -B t ω) (fun t => (hmeas t).neg)
      (fun ω => (hcont ω).neg) 1)

lemma admissible_measurable (hmeas : ∀ t, Measurable (B t)) {τ : Ω → ℝ≥0}
    (hτ : Admissible B τ) : Measurable τ :=
  measurable_of_Iic fun x => past_le hmeas x _ (hτ.1 x)

lemma measurable_stopped (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t => B t ω)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => B (τ ω) ω) ∧ Measurable (fun ω => maximum B (τ ω) ω) := by
  have j1 : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  have j2 : Measurable (Function.uncurry (maximum B)) :=
    measurable_uncurry_of_continuous_of_measurable (continuous_maximum hcont)
      (measurable_maximum hmeas hcont)
  exact ⟨j1.comp (hτ.prodMk measurable_id), j2.comp (hτ.prodMk measurable_id)⟩

lemma optimalTime_mem (hcont : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) :
    optimalTime B ω ∈ {t : ℝ≥0 | t ≤ 1 ∧
      maximum B t ω - B t ω ≥ criticalLevel * Real.sqrt (1 - (t : ℝ))} := by
  apply IsClosed.csInf_mem
  · apply IsClosed.inter (isClosed_le continuous_id continuous_const)
    exact isClosed_le
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
        NNReal.continuous_coe)))
      ((continuous_maximum hcont ω).sub (hcont ω))
  · refine ⟨1, le_rfl, ?_⟩
    have := le_maximum hcont (le_refl (1 : ℝ≥0)) ω
    simp only [NNReal.coe_one, sub_self, Real.sqrt_zero, mul_zero, ge_iff_le]
    linarith
  · exact OrderBot.bddBelow _

lemma optimalTime_spec (hcont : ∀ ω, Continuous (fun t => B t ω)) (hz : 0 < criticalLevel)
    (ω : Ω) :
    optimalTime B ω ≤ 1 ∧
    maximum B (optimalTime B ω) ω - B (optimalTime B ω) ω =
      criticalLevel * Real.sqrt (1 - (optimalTime B ω : ℝ)) := by
  obtain ⟨h1, h2⟩ := optimalTime_mem hcont ω
  refine ⟨h1, le_antisymm ?_ h2⟩
  set τ := optimalTime B ω with hτ
  have hne : τ ≠ 0 := by
    intro h0
    rw [h0, maximum_zero] at h2
    simp at h2
    linarith
  have hlt : ∀ s < τ, maximum B s ω - B s ω ≤ criticalLevel * Real.sqrt (1 - (s : ℝ)) := by
    intro s hs
    by_contra hc
    push Not at hc
    have : τ ≤ s := csInf_le (OrderBot.bddBelow _)
      ⟨hs.le.trans h1, hc.le⟩
    exact absurd hs (not_lt.2 this)
  have hcl : IsClosed {s : ℝ≥0 | maximum B s ω - B s ω ≤
      criticalLevel * Real.sqrt (1 - (s : ℝ))} :=
    isClosed_le ((continuous_maximum hcont ω).sub (hcont ω))
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
        NNReal.continuous_coe)))
  have hsub : Set.Iio τ ⊆ {s : ℝ≥0 | maximum B s ω - B s ω ≤
      criticalLevel * Real.sqrt (1 - (s : ℝ))} := fun s hs => hlt s hs
  have hmem : τ ∈ closure (Set.Iio τ) := by
    rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 hne⟩]; exact Set.mem_Iic.2 le_rfl
  exact closure_minimal hsub hcl hmem

lemma optimalTime_admissible (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t => B t ω)) : Admissible B (optimalTime B) := by
  refine ⟨fun t => ?_, fun ω => (optimalTime_mem hcont ω).1⟩
  rcases le_or_gt 1 t with ht | ht
  · have : {ω | optimalTime B ω ≤ t} = Set.univ :=
      Set.eq_univ_of_forall fun ω => (optimalTime_mem hcont ω).1.trans ht
    rw [this]; exact MeasurableSet.univ
  let g : ℝ≥0 → ℝ := fun s => criticalLevel * Real.sqrt (1 - (s : ℝ))
  have hg : Continuous g := continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub NNReal.continuous_coe))
  let F : Ω → ℝ≥0 → ℝ := fun ω s => maximum B s ω - B s ω - g s
  have hF : ∀ ω, Continuous (F ω) := fun ω =>
    ((continuous_maximum hcont ω).sub (hcont ω)).sub hg
  have hset : {ω | optimalTime B ω ≤ t} =
      (fun ω => ⨆ q : ℚ, F ω ((min (q : ℝ) t).toNNReal)) ⁻¹' Set.Ici 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
    rw [iSup_rat_eq (F ω) (hF ω) t]
    have hK : BddAbove (F ω '' Set.Icc 0 t) := (isCompact_Icc.image (hF ω)).bddAbove
    constructor
    · intro hle
      obtain ⟨_, h2⟩ := optimalTime_mem hcont ω
      refine le_trans ?_ (le_csSup hK ⟨optimalTime B ω, ⟨bot_le, hle⟩, rfl⟩)
      show 0 ≤ maximum B _ ω - B _ ω - g _
      simp only [g]; linarith
    · intro h0
      obtain ⟨s, hs, hse⟩ := (isCompact_Icc.image (hF ω)).sSup_mem
        ⟨_, 0, ⟨le_rfl, bot_le⟩, rfl⟩
      rw [← hse] at h0
      have : optimalTime B ω ≤ s := csInf_le (OrderBot.bddBelow _)
        ⟨hs.2.trans ht.le, by simp only [F, g] at h0; linarith⟩
      exact this.trans hs.2
  rw [hset]
  refine measurableSet_Ici.preimage ?_
  exact Measurable.iSup fun q =>
    (((measurable_maximum_past hcont (clamp_le t q)).sub
      (measurable_past_eval (clamp_le t q))).sub measurable_const)

end PeskirShiryaev.UltimateMaximum.PSI

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace PeskirShiryaev.UltimateMaximum.PSG
open PeskirShiryaev.UltimateMaximum PeskirShiryaev.UltimateMaximum.PSI

lemma lintegral_indepFun_pair {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ η, F (X ω, Y η) ∂P ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind
  calc ∫⁻ ω, F (X ω, Y ω) ∂P = ∫⁻ p, F p ∂(P.map (fun ω => (X ω, Y ω))) := by
        rw [lintegral_map hF (hX.prodMk hY)]
    _ = ∫⁻ p, F p ∂((P.map X).prod (P.map Y)) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ y, F (x, y) ∂(P.map Y) ∂(P.map X) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ η, F (X ω, Y η) ∂P ∂P := by
        rw [lintegral_map hF.lintegral_prod_right' hX]
        congr 1; funext ω
        rw [lintegral_map (f := fun y => F (X ω, y))
          (hF.comp (measurable_const.prodMk measurable_id)) hY]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

lemma past_shift_le (t h : ℝ≥0) :
    past (fun s ω => B (t + s) ω - B t ω) h ≤
      MeasurableSpace.comap (fun ω s => B (t + s) ω - B t ω) MeasurableSpace.pi := by
  refine iSup₂_le fun s _ => ?_
  show MeasurableSpace.comap (fun ω => B (t + s) ω - B t ω) _ ≤ _
  have : (fun ω => B (t + s) ω - B t ω) = (fun p : ℝ≥0 → ℝ => p s) ∘
      (fun ω s => B (t + s) ω - B t ω) := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply s).comap_le

lemma markov (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) (t h : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[past B t] A) {X : Ω → ℝ} (hX : Measurable[past B t] X)
    {F : ℝ × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, A.indicator (fun ω => F (X ω, (maximum (fun s ω => B (t + s) ω - B t ω) h ω,
        B (t + h) ω - B t ω))) ω ∂P =
    ∫⁻ ω, A.indicator (fun ω => ∫⁻ η, F (X ω, (maximum (fun s ω => B (t + s) ω - B t ω) h η,
        B (t + h) η - B t η)) ∂P) ω ∂P := by
  set W : ℝ≥0 → Ω → ℝ := fun s ω => B (t + s) ω - B t ω with hWdef
  have hWc : ∀ ω, Continuous fun s => W s ω := fun ω =>
    ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hWm : ∀ s, Measurable (W s) := fun s => (hmeas _).sub (hmeas _)
  set Wp : Ω → ℝ≥0 → ℝ := fun ω s => B (t + s) ω - B t ω with hWp
  set Z : Ω → Set.Iic t → ℝ := fun ω v => B v ω with hZ
  have hind0 : IndepFun Wp Z P := hB.toIsPreBrownianReal.indepFun_shift t
  set X' : Ω → ℝ × ℝ := fun ω => (A.indicator (fun _ => (1:ℝ)) ω, X ω) with hX'
  set Y : Ω → ℝ × ℝ := fun ω => (maximum W h ω, W h ω) with hY
  have hX'p : Measurable[past B t] X' :=
    Measurable.prodMk (measurable_const.indicator hA) hX
  have hYw : Measurable[MeasurableSpace.comap Wp MeasurableSpace.pi] Y := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_maximum_past hWc (le_refl h)).mono (past_shift_le t h) le_rfl
    · exact (measurable_pi_apply h).comp (comap_measurable Wp)
  have hind : IndepFun X' Y P := by
    rw [IndepFun_iff_Indep]
    have h1 := (IndepFun_iff_Indep _ _ _).1 hind0
    have h2 : MeasurableSpace.comap X' inferInstance ≤ MeasurableSpace.comap Z
        MeasurableSpace.pi := by rw [← past_eq_comap]; exact hX'p.comap_le
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h1.symm h2) hYw.comap_le
  have hX'm : Measurable X' := hX'p.mono (past_le hmeas t) le_rfl
  have hWpm : Measurable Wp := measurable_pi_iff.2 hWm
  have hYm : Measurable Y := hYw.mono hWpm.comap_le le_rfl
  let F' : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal p.1.1 * F (p.1.2, p.2)
  have hF' : Measurable F' := (ENNReal.measurable_ofReal.comp (measurable_fst.comp
    measurable_fst)).mul (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have key := lintegral_indepFun_pair hX'm hYm hind hF'
  have e1 : ∀ ω, F' (X' ω, Y ω) = A.indicator (fun ω => F (X ω, (maximum W h ω, W h ω))) ω := by
    intro ω
    by_cases hω : ω ∈ A <;> simp [F', X', Y, hω]
  have e2 : ∀ ω, ∫⁻ η, F' (X' ω, Y η) ∂P =
      A.indicator (fun ω => ∫⁻ η, F (X ω, (maximum W h η, W h η)) ∂P) ω := by
    intro ω
    by_cases hω : ω ∈ A <;> simp [F', X', Y, hω]
  simp only [e1, e2] at key
  have hh : ∀ ω, W h ω = B (t + h) ω - B t ω := fun ω => rfl
  simpa only [hh] using key

noncomputable def Gf (u d : ℝ) : ℝ := ∫ x, max d (Real.sqrt u * |x|) ^ 2 ∂(gaussianReal 0 1)

lemma lintegral_max_sq {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω) (u : ℝ≥0)
    {d : ℝ} (hd : 0 ≤ d) :
    ∫⁻ η, ENNReal.ofReal (max d (maximum W u η) ^ 2) ∂P = ENNReal.ofReal (Gf u d) := by
  have hid := maximum_identDistrib_abs P W hW hWm hWc u
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (max d x ^ 2) := by fun_prop
  have hl0 := (hid.comp hg).lintegral_eq
  simp only [Function.comp_def] at hl0
  rw [hl0]
  have hl := hW.hasLaw_eval u
  have e1 : ∫⁻ η, ENNReal.ofReal (max d |W u η| ^ 2) ∂P =
      ∫⁻ x, ENNReal.ofReal (max d |x| ^ 2) ∂(P.map (W u)) := by
    rw [lintegral_map (by fun_prop) (hWm u)]
  have hN : gaussianReal 0 u = (gaussianReal 0 1).map (fun y => Real.sqrt u * y) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt u.2]
  rw [e1, hl.map_eq, hN, lintegral_map (by fun_prop) (by fun_prop)]
  have hint := ((gaussian_max_square_bound).1 u d u.2 hd).1
  rw [Gf, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1; funext y
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma lintegral_dd_sq {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω) (u : ℝ≥0)
    {d : ℝ} (hd : 0 ≤ d) :
    ∫⁻ η, ENNReal.ofReal ((max d (maximum W u η) - W u η) ^ 2) ∂P =
      ENNReal.ofReal (d ^ 2 + u) := by
  obtain ⟨hint, hval⟩ := brownian_drawdown_second_moment P W hW hWm hWc d hd u
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]

lemma shift_facts (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) (t : ℝ≥0) :
    IsBrownianReal (fun s ω => B (t + s) ω - B t ω) P ∧
    (∀ s, Measurable ((fun s ω => B (t + s) ω - B t ω) s)) ∧
    (∀ ω, Continuous fun s => (fun s ω => B (t + s) ω - B t ω) s ω) :=
  ⟨hB.shift t, fun s => (hmeas _).sub (hmeas _), fun ω =>
    ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const⟩

lemma measurable_dd_past (hcont : ∀ ω, Continuous fun t => B t ω) (t : ℝ≥0) :
    Measurable[past B t] (fun ω => maximum B t ω - B t ω) :=
  (measurable_maximum_past hcont le_rfl).sub (measurable_past_eval le_rfl)

lemma dd_nonneg (hcont : ∀ ω, Continuous fun t => B t ω) (t : ℝ≥0) (ω : Ω) :
    0 ≤ maximum B t ω - B t ω := sub_nonneg.2 (le_maximum hcont le_rfl ω)

lemma terminal (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) {t : ℝ≥0} (ht : t ≤ 1)
    {A : Set Ω} (hA : MeasurableSet[past B t] A) :
    ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal ((maximum B 1 ω - B t ω) ^ 2)) ω ∂P =
    ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal
      (Gf (1 - (t : ℝ)) (maximum B t ω - B t ω))) ω ∂P := by
  obtain ⟨hW, hWm, hWc⟩ := shift_facts hB hmeas hcont t
  have hth : t + (1 - t) = 1 := add_tsub_cancel_of_le ht
  have hF : Measurable fun p : ℝ × (ℝ × ℝ) => ENNReal.ofReal (max p.1 p.2.1 ^ 2) := by fun_prop
  have key := markov hB hmeas hcont t (1 - t) hA (measurable_dd_past hcont t) hF
  have e1 : ∀ ω, maximum B 1 ω - B t ω =
      max (maximum B t ω - B t ω) (maximum (fun s ω => B (t + s) ω - B t ω) (1 - t) ω) := by
    intro ω
    rw [← hth, maximum_shift hcont t (1 - t) ω, hth]
    rw [show max (maximum B t ω) (B t ω + maximum (fun s ω => B (t + s) ω - B t ω) (1 - t) ω)
        = max (maximum B t ω - B t ω)
          (maximum (fun s ω => B (t + s) ω - B t ω) (1 - t) ω) + B t ω by
      rw [← max_add_add_right, sub_add_cancel]; congr 1; ring]
    ring
  dsimp only at key
  simp only [e1]
  rw [key]
  congr 1; funext ω
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    rw [lintegral_max_sq hW hWm hWc (1 - t) (dd_nonneg hcont t ω), NNReal.coe_sub ht,
      NNReal.coe_one]
  · simp only [Set.indicator_of_notMem hω]

lemma drawdown_step (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) {t t' : ℝ≥0} (htt : t ≤ t')
    {A : Set Ω} (hA : MeasurableSet[past B t] A) :
    ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal ((maximum B t' ω - B t' ω) ^ 2)) ω ∂P =
    ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal
      ((maximum B t ω - B t ω) ^ 2 + ((t' : ℝ) - t))) ω ∂P := by
  obtain ⟨hW, hWm, hWc⟩ := shift_facts hB hmeas hcont t
  have hth : t + (t' - t) = t' := add_tsub_cancel_of_le htt
  have hF : Measurable fun p : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal ((max p.1 p.2.1 - p.2.2) ^ 2) := by fun_prop
  have key := markov hB hmeas hcont t (t' - t) hA (measurable_dd_past hcont t) hF
  have e1 : ∀ ω, maximum B t' ω - B t' ω =
      max (maximum B t ω - B t ω) (maximum (fun s ω => B (t + s) ω - B t ω) (t' - t) ω) -
        (B (t + (t' - t)) ω - B t ω) := by
    intro ω
    rw [← hth, maximum_shift hcont t (t' - t) ω, hth]
    rw [show max (maximum B t ω) (B t ω + maximum (fun s ω => B (t + s) ω - B t ω) (t' - t) ω)
        = max (maximum B t ω - B t ω)
          (maximum (fun s ω => B (t + s) ω - B t ω) (t' - t) ω) + B t ω by
      rw [← max_add_add_right, sub_add_cancel]; congr 1; ring]
    rw [hth]; ring
  dsimp only at key
  simp only [e1]
  rw [key]
  congr 1; funext ω
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    have := lintegral_dd_sq (P := P) hW hWm hWc (t' - t) (dd_nonneg hcont t ω)
    rw [this, NNReal.coe_sub htt]
  · simp only [Set.indicator_of_notMem hω]

lemma integral_ind_eq_of_lintegral {E : Set Ω} (hE : MeasurableSet E) {g1 g2 : Ω → ℝ}
    (h1 : ∀ ω, 0 ≤ g1 ω) (h2 : ∀ ω, 0 ≤ g2 ω) (m1 : Measurable g1) (m2 : Measurable g2)
    (h : ∫⁻ ω, E.indicator (fun ω => ENNReal.ofReal (g1 ω)) ω ∂P =
      ∫⁻ ω, E.indicator (fun ω => ENNReal.ofReal (g2 ω)) ω ∂P) :
    ∫ ω in E, g1 ω ∂P = ∫ ω in E, g2 ω ∂P := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h1) m1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h2) m2.aestronglyMeasurable,
    ← lintegral_indicator hE, ← lintegral_indicator hE, h]

lemma neg_brownian (hB : IsBrownianReal B P) : IsBrownianReal (fun t ω => -B t ω) P := hB.neg

lemma integrable_maximum_sq {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω) (u : ℝ≥0) :
    Integrable (fun ω => maximum W u ω ^ 2) P := by
  have hid := (maximum_identDistrib_abs P W hW hWm hWc u).comp
    (by fun_prop : Measurable fun x : ℝ => x ^ 2)
  have h2 : Integrable (fun ω => (W u ω) ^ 2) P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two.integrable_sq
  refine hid.integrable_iff.2 ?_
  simpa [Function.comp_def, sq_abs] using h2

lemma integrable_supAbs_sq (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) :
    Integrable (fun ω => supAbs B ω ^ 2) P := by
  have h1 := integrable_maximum_sq hB hmeas hcont 1
  have h2 := integrable_maximum_sq (neg_brownian hB) (fun t => (hmeas t).neg)
    (fun ω => (hcont ω).neg) 1
  refine (h1.add h2).mono' ((measurable_supAbs hmeas hcont).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  unfold supAbs
  rcases le_total (maximum B 1 ω) (maximum (fun t ω => -B t ω) 1 ω) with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (maximum B 1 ω)]
  · rw [max_eq_left h]; nlinarith [sq_nonneg (maximum (fun t ω => -B t ω) 1 ω)]

noncomputable def kfun (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℕ := ⌈(2 : ℝ≥0) ^ n * τ ω⌉₊

noncomputable def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

noncomputable def tn (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 := grid n (kfun τ n ω)

lemma kfun_le {τ : Ω → ℝ≥0} (hτ : ∀ ω, τ ω ≤ 1) (n : ℕ) (ω : Ω) : kfun τ n ω ≤ 2 ^ n := by
  unfold kfun
  rw [Nat.ceil_le]
  push_cast
  calc (2 : ℝ≥0) ^ n * τ ω ≤ 2 ^ n * 1 := by gcongr; exact hτ ω
    _ = 2 ^ n := mul_one _

lemma kfun_le_iff (τ : Ω → ℝ≥0) (n j : ℕ) (ω : Ω) : kfun τ n ω ≤ j ↔ τ ω ≤ grid n j := by
  unfold kfun grid
  rw [Nat.ceil_le, le_div_iff₀ (by positivity), mul_comm]

lemma le_tn (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : τ ω ≤ tn τ n ω :=
  (kfun_le_iff τ n _ ω).1 le_rfl

lemma tn_le_one {τ : Ω → ℝ≥0} (hτ : ∀ ω, τ ω ≤ 1) (n : ℕ) (ω : Ω) : tn τ n ω ≤ 1 := by
  unfold tn grid
  rw [div_le_one (by positivity)]
  exact_mod_cast kfun_le hτ n ω

lemma tn_lt (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : (tn τ n ω : ℝ) < τ ω + 1 / 2 ^ n := by
  unfold tn grid kfun
  have h := Nat.ceil_lt_add_one (show (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * τ ω by positivity)
  have h2 : ((⌈(2 : ℝ≥0) ^ n * τ ω⌉₊ : ℝ≥0) : ℝ) < (2 : ℝ) ^ n * τ ω + 1 := by
    exact_mod_cast h
  push_cast
  rw [div_lt_iff₀ (by positivity)]
  calc _ < (2 : ℝ) ^ n * τ ω + 1 := h2
    _ = ((τ ω : ℝ) + 1 / 2 ^ n) * 2 ^ n := by field_simp

lemma tendsto_tn (τ : Ω → ℝ≥0) (ω : Ω) : Tendsto (fun n => tn τ n ω) atTop (𝓝 (τ ω)) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => NNReal.coe_le_coe.2 (le_tn τ n ω)) (fun n => (tn_lt τ n ω).le)
  have : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.add this

lemma measurable_tn (hmeas : ∀ t, Measurable (B t)) {τ : Ω → ℝ≥0} (hτ : Admissible B τ)
    (n : ℕ) : Measurable (tn τ n) := by
  have hm := admissible_measurable hmeas hτ
  unfold tn grid kfun
  exact ((measurable_from_nat (f := (Nat.cast : ℕ → ℝ≥0))).comp
    (Measurable.nat_ceil (measurable_const.mul hm))).div_const _

lemma measurableSet_kfun_eq {τ : Ω → ℝ≥0} (hτ : Admissible B τ) (n k : ℕ) :
    MeasurableSet[past B (grid n k)] {ω | kfun τ n ω = k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : {ω | kfun τ n ω = 0} = {ω | τ ω ≤ grid n 0} := by
      ext ω; simp only [Set.mem_setOf_eq]; rw [← kfun_le_iff]; omega
    rw [this]; exact hτ.1 _
  · have : {ω | kfun τ n ω = k} = {ω | τ ω ≤ grid n k} \ {ω | τ ω ≤ grid n (k - 1)} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_diff]; rw [← kfun_le_iff, ← kfun_le_iff]; omega
    rw [this]
    refine (hτ.1 _).diff (past_mono ?_ _ (hτ.1 _))
    unfold grid; gcongr; omega

lemma integral_tn_sum {τ : Ω → ℝ≥0} (hmeas : ∀ t, Measurable (B t)) (hτ : Admissible B τ)
    (n : ℕ) (f : ℝ≥0 → Ω → ℝ) (hf : ∀ k ≤ 2 ^ n, Integrable (f (grid n k)) P) :
    ∫ ω, f (tn τ n ω) ω ∂P =
      ∑ k ∈ Finset.range (2 ^ n + 1), ∫ ω in {ω | kfun τ n ω = k}, f (grid n k) ω ∂P := by
  have hE : ∀ k, MeasurableSet {ω | kfun τ n ω = k} := fun k =>
    past_le hmeas _ _ (measurableSet_kfun_eq hτ n k)
  have hpt : ∀ ω, f (tn τ n ω) ω = ∑ k ∈ Finset.range (2 ^ n + 1),
      {ω | kfun τ n ω = k}.indicator (f (grid n k)) ω := by
    intro ω
    rw [Finset.sum_eq_single (kfun τ n ω)]
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | kfun τ n ω' = kfun τ n ω} from rfl)]; rfl
    · intro k _ hk
      exact Set.indicator_of_notMem (fun h => hk h.symm) _
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (kfun_le hτ.2 n ω))) h
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun k hk => (hf k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).indicator (hE k))]
  exact Finset.sum_congr rfl fun k _ => integral_indicator (hE k)

lemma grid_le_one {n k : ℕ} (hk : k ≤ 2 ^ n) : grid n k ≤ 1 := by
  unfold grid; rw [div_le_one (by positivity)]; exact_mod_cast hk

noncomputable def cst : ℝ := 2 * Phi criticalLevel - 1

noncomputable def Dd (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ := maximum B s ω - B s ω

noncomputable def Gam (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  Gf (1 - (s : ℝ)) (Dd B s ω) - cst * ((1 - (s : ℝ)) + Dd B s ω ^ 2)

lemma Gf_cont : Continuous (fun p : ℝ × ℝ => Gf p.1 p.2) := gaussian_max_square_bound.2.1

lemma Gf_le {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) : Gf u d ≤ d ^ 2 + u :=
  (gaussian_max_square_bound.1 u d hu hd).2

lemma Gf_nonneg (u d : ℝ) : 0 ≤ Gf u d := integral_nonneg fun _ => sq_nonneg _

lemma Gf_ge {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) : cst * (u + d ^ 2) ≤ Gf u d :=
  gaussian_max_square_bound.2.2.1 u d hu hd

lemma cst_nonneg (hz : 0 < criticalLevel) (hr : rootEquation criticalLevel = 0) : 0 ≤ cst := by
  unfold cst
  unfold rootEquation at hr
  have hphi : 0 < phi criticalLevel := by unfold phi; positivity
  nlinarith [mul_pos hz hphi]

lemma Dd_nonneg (hcont : ∀ ω, Continuous fun t => B t ω) (s : ℝ≥0) (ω : Ω) : 0 ≤ Dd B s ω :=
  dd_nonneg hcont s ω

lemma Dd_le (hcont : ∀ ω, Continuous fun t => B t ω) {s : ℝ≥0} (hs : s ≤ 1) (ω : Ω) :
    Dd B s ω ≤ 2 * supAbs B ω := by
  have h := abs_le_supAbs hcont hs ω
  unfold Dd
  linarith [(abs_le.1 h.1).1, (abs_le.1 h.2).2]

lemma sqerr_le (hcont : ∀ ω, Continuous fun t => B t ω) {s : ℝ≥0} (hs : s ≤ 1) (ω : Ω) :
    (B s ω - maximum B 1 ω) ^ 2 ≤ 4 * supAbs B ω ^ 2 := by
  have h := abs_le_supAbs hcont hs ω
  have h1 := abs_le_supAbs hcont le_rfl ω
  have hM : 0 ≤ supAbs B ω := (abs_nonneg _).trans h.1
  have : |B s ω - maximum B 1 ω| ≤ 2 * supAbs B ω := by
    calc |B s ω - maximum B 1 ω| ≤ |B s ω| + |maximum B 1 ω| := abs_sub _ _
      _ ≤ 2 * supAbs B ω := by linarith [h.1, h1.2]
  calc (B s ω - maximum B 1 ω) ^ 2 = |B s ω - maximum B 1 ω| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * supAbs B ω) ^ 2 := by gcongr
    _ = 4 * supAbs B ω ^ 2 := by ring

lemma Gf_Dd_le (hcont : ∀ ω, Continuous fun t => B t ω) {s : ℝ≥0} (hs : s ≤ 1) (ω : Ω) :
    Gf (1 - (s : ℝ)) (Dd B s ω) ≤ 4 * supAbs B ω ^ 2 + 1 := by
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have h1 := Gf_le (sub_nonneg.2 hs') (Dd_nonneg hcont s ω)
  have h2 := Dd_le hcont hs ω
  have h3 := Dd_nonneg hcont s ω
  have : Dd B s ω ^ 2 ≤ (2 * supAbs B ω) ^ 2 := by gcongr
  nlinarith [s.2]

lemma integrable_of_bound {F : Ω → ℝ} (hF : AEStronglyMeasurable F P)
    (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) (a b : ℝ)
    (hle : ∀ ω, |F ω| ≤ a * supAbs B ω ^ 2 + b) : Integrable F P :=
  (((integrable_supAbs_sq hB hmeas hcont).const_mul a).add (integrable_const b)).mono' hF
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hle ω)

lemma measurable_Dd (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous fun t => B t ω)
    (s : ℝ≥0) : Measurable (Dd B s) :=
  (measurable_maximum hmeas hcont s).sub (hmeas s)

lemma measurable_Dd_stopped (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => Dd B (τ ω) ω) :=
  (measurable_stopped hmeas hcont hτ).2.sub (measurable_stopped hmeas hcont hτ).1

lemma measurable_Gam_stopped (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => Gam B (τ ω) ω) := by
  have hD := measurable_Dd_stopped hmeas hcont hτ
  have hu : Measurable fun ω => 1 - ((τ ω : ℝ≥0) : ℝ) := measurable_const.sub hτ.coe_nnreal_real
  unfold Gam
  exact (Gf_cont.measurable.comp (hu.prodMk hD)).sub (measurable_const.mul (hu.add (hD.pow_const 2)))

lemma measurable_Gf_stopped (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => Gf (1 - (τ ω : ℝ)) (Dd B (τ ω) ω)) := by
  have hD := measurable_Dd_stopped hmeas hcont hτ
  have hu : Measurable fun ω => 1 - ((τ ω : ℝ≥0) : ℝ) := measurable_const.sub hτ.coe_nnreal_real
  exact Gf_cont.measurable.comp (hu.prodMk hD)

lemma measurable_sqerr_stopped (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => (B (τ ω) ω - maximum B 1 ω) ^ 2) :=
  ((measurable_stopped hmeas hcont hτ).1.sub (measurable_maximum hmeas hcont 1)).pow_const 2

lemma integral_Dd_one_sq (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) : ∫ ω, Dd B 1 ω ^ 2 ∂P = 1 := by
  have h := drawdown_step (P := P) hB hmeas hcont (zero_le_one' ℝ≥0)
    (A := Set.univ) MeasurableSet.univ
  simp only [Set.indicator_univ] at h
  have h0 : ∀ ω, (maximum B 0 ω - B 0 ω) ^ 2 + (((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)) = 1 := by
    intro ω; rw [maximum_zero]; simp
  simp only [h0] at h
  have hm : Measurable fun ω => Dd B 1 ω ^ 2 := (measurable_Dd hmeas hcont 1).pow_const 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hm.aestronglyMeasurable]
  unfold Dd
  rw [h]; simp

lemma discrete_identity (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) {τ : Ω → ℝ≥0} (hτ : Admissible B τ) (n : ℕ) :
    ∫ ω, (B (tn τ n ω) ω - maximum B 1 ω) ^ 2 ∂P = cst + ∫ ω, Gam B (tn τ n ω) ω ∂P := by
  have hE : ∀ k, MeasurableSet {ω | kfun τ n ω = k} := fun k =>
    past_le hmeas _ _ (measurableSet_kfun_eq hτ n k)
  have htm := measurable_tn hmeas hτ n
  have htn1 := tn_le_one hτ.2 n

  have hL : ∫ ω, (B (tn τ n ω) ω - maximum B 1 ω) ^ 2 ∂P =
      ∫ ω, Gf (1 - (tn τ n ω : ℝ)) (Dd B (tn τ n ω) ω) ∂P := by
    rw [integral_tn_sum hmeas hτ n (fun s ω => (B s ω - maximum B 1 ω) ^ 2),
      integral_tn_sum hmeas hτ n (fun s ω => Gf (1 - (s : ℝ)) (Dd B s ω))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ 2 ^ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have ht := terminal (P := P) hB hmeas hcont (grid_le_one hk') (measurableSet_kfun_eq hτ n k)
      have e : ∀ ω, (B (grid n k) ω - maximum B 1 ω) ^ 2 = (maximum B 1 ω - B (grid n k) ω) ^ 2 :=
        fun ω => by ring
      simp only [e]
      refine integral_ind_eq_of_lintegral (hE k) (fun _ => sq_nonneg _) (fun _ => Gf_nonneg _ _)
        (((measurable_maximum hmeas hcont 1).sub (hmeas _)).pow_const 2) ?_ ht
      exact Gf_cont.measurable.comp (measurable_const.prodMk (measurable_Dd hmeas hcont _))
    · intro k hk
      exact integrable_of_bound (Gf_cont.measurable.comp (measurable_const.prodMk
        (measurable_Dd hmeas hcont _))).aestronglyMeasurable hB hmeas hcont 4 1 fun ω => by
          rw [abs_of_nonneg (Gf_nonneg _ _)]; exact Gf_Dd_le hcont (grid_le_one hk) ω
    · intro k hk
      exact integrable_of_bound (((hmeas _).sub (measurable_maximum hmeas hcont 1)).pow_const
        2).aestronglyMeasurable hB hmeas hcont 4 0 fun ω => by
          rw [abs_of_nonneg (sq_nonneg _), add_zero]; exact sqerr_le hcont (grid_le_one hk) ω

  have hD : ∫ ω, ((1 - (tn τ n ω : ℝ)) + Dd B (tn τ n ω) ω ^ 2) ∂P = 1 := by
    rw [integral_tn_sum hmeas hτ n (fun s ω => (1 - (s : ℝ)) + Dd B s ω ^ 2)]
    · have : ∀ k ∈ Finset.range (2 ^ n + 1),
          ∫ ω in {ω | kfun τ n ω = k}, ((1 - (grid n k : ℝ)) + Dd B (grid n k) ω ^ 2) ∂P =
          ∫ ω in {ω | kfun τ n ω = k}, Dd B 1 ω ^ 2 ∂P := by
        intro k hk
        have hk' : k ≤ 2 ^ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hg : (grid n k : ℝ) ≤ 1 := by exact_mod_cast grid_le_one hk'
        have hd := drawdown_step (P := P) hB hmeas hcont (grid_le_one hk')
          (measurableSet_kfun_eq hτ n k)
        symm
        refine integral_ind_eq_of_lintegral (hE k) (fun _ => sq_nonneg _)
          (fun ω => add_nonneg (sub_nonneg.2 hg) (sq_nonneg _))
          ((measurable_Dd hmeas hcont 1).pow_const 2)
          (measurable_const.add ((measurable_Dd hmeas hcont _).pow_const 2)) ?_
        unfold Dd
        rw [hd]
        congr 1; funext ω; congr 1; funext ω'; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl this]
      have hsum := integral_tn_sum (P := P) hmeas hτ n (fun _ ω => Dd B 1 ω ^ 2) (fun k _ =>
        integrable_of_bound ((measurable_Dd hmeas hcont 1).pow_const 2).aestronglyMeasurable
          hB hmeas hcont 4 0 fun ω => by
            rw [abs_of_nonneg (sq_nonneg _), add_zero]
            have := Dd_le hcont le_rfl ω
            have := Dd_nonneg hcont 1 ω
            nlinarith)
      rw [← hsum, integral_Dd_one_sq hB hmeas hcont]
    · intro k hk
      have hg : (grid n k : ℝ) ≤ 1 := by exact_mod_cast grid_le_one hk
      exact integrable_of_bound (measurable_const.add ((measurable_Dd hmeas hcont _).pow_const
        2)).aestronglyMeasurable hB hmeas hcont 4 1 fun ω => by
          rw [abs_of_nonneg (add_nonneg (sub_nonneg.2 hg) (sq_nonneg _))]
          have := Dd_le hcont (grid_le_one hk) ω
          have := Dd_nonneg hcont (grid n k) ω
          nlinarith [(grid n k).2]

  have hi1 : Integrable (fun ω => Gf (1 - (tn τ n ω : ℝ)) (Dd B (tn τ n ω) ω)) P :=
    integrable_of_bound (measurable_Gf_stopped hmeas hcont htm).aestronglyMeasurable hB hmeas hcont
      4 1 fun ω => by rw [abs_of_nonneg (Gf_nonneg _ _)]; exact Gf_Dd_le hcont (htn1 ω) ω
  have hi2 : Integrable (fun ω => (1 - (tn τ n ω : ℝ)) + Dd B (tn τ n ω) ω ^ 2) P := by
    refine integrable_of_bound ((measurable_const.sub htm.coe_nnreal_real).add
      ((measurable_Dd_stopped hmeas hcont htm).pow_const 2)).aestronglyMeasurable hB hmeas hcont
      4 1 fun ω => ?_
    have hg : (tn τ n ω : ℝ) ≤ 1 := by exact_mod_cast htn1 ω
    rw [abs_of_nonneg (add_nonneg (sub_nonneg.2 hg) (sq_nonneg _))]
    have := Dd_le hcont (htn1 ω) ω
    have := Dd_nonneg hcont (tn τ n ω) ω
    nlinarith [(tn τ n ω).2]
  unfold Gam
  rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul, hD, hL]
  ring

lemma continuous_Dd (hcont : ∀ ω, Continuous fun t => B t ω) (ω : Ω) :
    Continuous fun s => Dd B s ω :=
  (continuous_maximum hcont ω).sub (hcont ω)

lemma continuous_Gam (hcont : ∀ ω, Continuous fun t => B t ω) (ω : Ω) :
    Continuous fun s => Gam B s ω := by
  have hD := continuous_Dd hcont ω
  have hu : Continuous fun s : ℝ≥0 => 1 - (s : ℝ) := continuous_const.sub NNReal.continuous_coe
  unfold Gam
  exact (Gf_cont.comp (hu.prodMk hD)).sub (continuous_const.mul (hu.add (hD.pow 2)))

lemma Gam_nonneg (hcont : ∀ ω, Continuous fun t => B t ω) {s : ℝ≥0} (hs : s ≤ 1) (ω : Ω) :
    0 ≤ Gam B s ω := by
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  unfold Gam
  linarith [Gf_ge (sub_nonneg.2 hs') (Dd_nonneg hcont s ω)]

lemma Gam_le (hcont : ∀ ω, Continuous fun t => B t ω) (hc : 0 ≤ cst) {s : ℝ≥0} (hs : s ≤ 1)
    (ω : Ω) : Gam B s ω ≤ 4 * supAbs B ω ^ 2 + 1 := by
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have := Gf_Dd_le hcont hs ω
  have : 0 ≤ cst * ((1 - (s : ℝ)) + Dd B s ω ^ 2) :=
    mul_nonneg hc (add_nonneg (sub_nonneg.2 hs') (sq_nonneg _))
  unfold Gam
  linarith

lemma limit_identity (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t => B t ω) (hc : 0 ≤ cst) {τ : Ω → ℝ≥0}
    (hτ : Admissible B τ) :
    ∫ ω, (B (τ ω) ω - maximum B 1 ω) ^ 2 ∂P = cst + ∫ ω, Gam B (τ ω) ω ∂P := by
  have hF1 : Tendsto (fun n => ∫ ω, (B (tn τ n ω) ω - maximum B 1 ω) ^ 2 ∂P) atTop
      (𝓝 (∫ ω, (B (τ ω) ω - maximum B 1 ω) ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => 4 * supAbs B ω ^ 2)
      (fun n => (measurable_sqerr_stopped hmeas hcont (measurable_tn hmeas hτ n)).aestronglyMeasurable)
      ((integrable_supAbs_sq hB hmeas hcont).const_mul 4)
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sqerr_le hcont (tn_le_one hτ.2 n ω) ω
    · have hc' : Continuous fun s => (B s ω - maximum B 1 ω) ^ 2 :=
        ((hcont ω).sub continuous_const).pow 2
      exact (hc'.tendsto _).comp (tendsto_tn τ ω)
  have hF2 : Tendsto (fun n => ∫ ω, Gam B (tn τ n ω) ω ∂P) atTop
      (𝓝 (∫ ω, Gam B (τ ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => 4 * supAbs B ω ^ 2 + 1)
      (fun n => (measurable_Gam_stopped hmeas hcont (measurable_tn hmeas hτ n)).aestronglyMeasurable)
      (((integrable_supAbs_sq hB hmeas hcont).const_mul 4).add (integrable_const 1))
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Gam_nonneg hcont (tn_le_one hτ.2 n ω) ω)]
      exact Gam_le hcont hc (tn_le_one hτ.2 n ω) ω
    · exact ((continuous_Gam hcont ω).tendsto _).comp (tendsto_tn τ ω)
  exact tendsto_nhds_unique hF1 ((hF2.const_add cst).congr
    (fun n => (discrete_identity hB hmeas hcont hτ n).symm))

theorem main {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t => B t ω)) :
    0 < criticalLevel ∧ rootEquation criticalLevel = 0 ∧
    (∀ z : ℝ, rootEquation z = 0 → z = criticalLevel) ∧
    Admissible B (optimalTime B) ∧
    Integrable (squaredError B (optimalTime B)) P ∧
    (∫ ω, squaredError B (optimalTime B) ω ∂P) = 2 * Phi criticalLevel - 1 ∧
    predictionValue P B = ENNReal.ofReal (2 * Phi criticalLevel - 1) := by
  obtain ⟨hz, hr, hu, -⟩ := candidate_equations
  have hc := cst_nonneg hz hr
  have hadm := optimalTime_admissible hmeas hcont
  have key : ∀ τ, Admissible B τ →
      Integrable (squaredError B τ) P ∧ cst ≤ ∫ ω, squaredError B τ ω ∂P := by
    intro τ hτ
    have hm := admissible_measurable hmeas hτ
    refine ⟨integrable_of_bound (measurable_sqerr_stopped hmeas hcont hm).aestronglyMeasurable
      hB hmeas hcont 4 0 fun ω => ?_, ?_⟩
    · rw [squaredError, abs_of_nonneg (sq_nonneg _), add_zero]
      exact sqerr_le hcont (hτ.2 ω) ω
    · unfold squaredError
      rw [limit_identity hB hmeas hcont hc hτ]
      exact le_add_of_nonneg_right (integral_nonneg fun ω => Gam_nonneg hcont (hτ.2 ω) ω)
  have hopt : ∫ ω, squaredError B (optimalTime B) ω ∂P = cst := by
    unfold squaredError
    rw [limit_identity hB hmeas hcont hc hadm]
    have h0 : ∀ ω, Gam B (optimalTime B ω) ω = 0 := by
      intro ω
      obtain ⟨h1, h2⟩ := optimalTime_spec hcont hz ω
      have h1' : ((optimalTime B ω : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
      have hDd : Dd B (optimalTime B ω) ω =
          criticalLevel * Real.sqrt (1 - (optimalTime B ω : ℝ)) := h2
      unfold Gam
      rw [hDd, Gf, gaussian_max_square_bound.2.2.2 _ (sub_nonneg.2 h1')]
      unfold cst; ring
    simp only [h0, integral_zero, add_zero]
  refine ⟨hz, hr, hu, hadm, (key _ hadm).1, hopt, ?_⟩
  unfold predictionValue
  apply le_antisymm
  · refine iInf_le_of_le ⟨optimalTime B, hadm⟩ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (key _ hadm).1
      (ae_of_all _ fun _ => sq_nonneg _), hopt]
    rfl
  · refine le_iInf fun τ => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (key τ.1 τ.2).1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (key τ.1 τ.2).2

end PeskirShiryaev.UltimateMaximum.PSG

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : ProbabilityTheory.IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t => B t ω)) :
    0 < PeskirShiryaev.UltimateMaximum.criticalLevel ∧
    PeskirShiryaev.UltimateMaximum.rootEquation PeskirShiryaev.UltimateMaximum.criticalLevel = 0 ∧
    (∀ z : ℝ, PeskirShiryaev.UltimateMaximum.rootEquation z = 0 →
      z = PeskirShiryaev.UltimateMaximum.criticalLevel) ∧
    PeskirShiryaev.UltimateMaximum.Admissible B (PeskirShiryaev.UltimateMaximum.optimalTime B) ∧
    MeasureTheory.Integrable (PeskirShiryaev.UltimateMaximum.squaredError B
      (PeskirShiryaev.UltimateMaximum.optimalTime B)) P ∧
    (∫ ω, PeskirShiryaev.UltimateMaximum.squaredError B
      (PeskirShiryaev.UltimateMaximum.optimalTime B) ω ∂P) =
      2 * PeskirShiryaev.UltimateMaximum.Phi PeskirShiryaev.UltimateMaximum.criticalLevel - 1 ∧
    PeskirShiryaev.UltimateMaximum.predictionValue P B =
      ENNReal.ofReal (2 * PeskirShiryaev.UltimateMaximum.Phi
        PeskirShiryaev.UltimateMaximum.criticalLevel - 1) :=
  PeskirShiryaev.UltimateMaximum.PSG.main P B hB hmeas hcont
