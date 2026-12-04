-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_ladderSupremumIdentity
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-03T14:11:25.398988+00:00
-- url     : https://prove2.me/submissions/4635cf40-08fe-474c-9037-75a4954d21d9

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open Kyprianou.Ch09

local instance : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)

/-! ## The drift model on the one-point space (pattern: the N0 disproof). -/

/-- Deterministic drift process on the one-point space. -/
def l2X : ℝ≥0 → PUnit → ℝ := fun t _ => (t : ℝ)

/-- The constant bottom filtration on the one-point space. -/
def l2F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PUnit) :=
  ⟨fun _ => ⊥, monotone_const, fun _ => bot_le⟩

theorem l2F_apply (t : ℝ≥0) : l2F t = ⊥ := rfl

theorem l2_levy : LevyFoundations.IsLevyProcess l2X (Measure.dirac PUnit.unit) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext ω
    rfl
  · intro n t _ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _hS
    show (Measure.dirac PUnit.unit)
        (⋂ i ∈ S, (fun ω ↦ l2X (t i.succ) ω - l2X (t i.castSucc) ω) ⁻¹' sets i)
      = ∏ i ∈ S, (Measure.dirac PUnit.unit)
        ((fun ω ↦ l2X (t i.succ) ω - l2X (t i.castSucc) ω) ⁻¹' sets i)
    by_cases hall : ∀ i ∈ S, ∀ ω, l2X (t i.succ) ω - l2X (t i.castSucc) ω ∈ sets i
    · have hpre : ∀ i ∈ S,
          (fun ω ↦ l2X (t i.succ) ω - l2X (t i.castSucc) ω) ⁻¹' sets i = Set.univ :=
        fun i hi => Set.eq_univ_of_forall fun ω => hall i hi ω
      have hInter : (⋂ i ∈ S,
          (fun ω ↦ l2X (t i.succ) ω - l2X (t i.castSucc) ω) ⁻¹' sets i) = Set.univ :=
        Set.eq_univ_of_forall fun ω =>
          Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => hall i hi ω
      rw [hInter, measure_univ]
      symm
      apply Finset.prod_eq_one
      intro i hi
      rw [hpre i hi, measure_univ]
    · push_neg at hall
      obtain ⟨i₀, hi₀S, ω₀, hω₀⟩ := hall
      have hpre0 : (fun ω ↦ l2X (t i₀.succ) ω - l2X (t i₀.castSucc) ω) ⁻¹' sets i₀
          = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro ω hω
        exact hω₀ hω
      have hInter0 : (⋂ i ∈ S,
          (fun ω ↦ l2X (t i.succ) ω - l2X (t i.castSucc) ω) ⁻¹' sets i) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro ω hω
        exact hω₀ (Set.mem_iInter.1 (Set.mem_iInter.1 hω i₀) hi₀S)
      rw [hInter0, measure_empty]
      exact (Finset.prod_eq_zero hi₀S (by rw [hpre0, measure_empty])).symm
  · intro s h
    have hfun : LevyFoundations.increment l2X s (s + h)
        = LevyFoundations.increment l2X 0 h := by
      funext ω
      simp only [LevyFoundations.increment, l2X, NNReal.coe_add, NNReal.coe_zero,
        add_sub_cancel_left, sub_zero]
    rw [hfun]
    have hinc : LevyFoundations.increment l2X 0 h = fun _ : PUnit => (h : ℝ) := by
      funext ω
      simp [LevyFoundations.increment, l2X]
    rw [hinc]
    exact IdentDistrib.refl aemeasurable_const
  · apply Filter.Eventually.of_forall
    intro ω t
    refine ⟨?_, (t : ℝ), ?_⟩
    · exact NNReal.continuous_coe.continuousWithinAt
    · exact (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds

theorem l2_natFiltr (t : ℝ≥0) : PerfCorrMSQ.natFiltr l2X t = ⊥ := by
  unfold PerfCorrMSQ.natFiltr
  apply iSup_eq_bot.2
  intro u
  apply iSup_eq_bot.2
  intro _
  exact MeasurableSpace.comap_const _

theorem l2_genFrom : MeasurableSpace.generateFrom
    {A : Set PUnit | ∃ N : Set PUnit, MeasurableSet N ∧
      (Measure.dirac PUnit.unit) N = 0 ∧ A ⊆ N} = ⊥ := by
  apply le_antisymm _ bot_le
  apply MeasurableSpace.generateFrom_le
  intro A hA
  obtain ⟨N, _hNm, hN0, hAN⟩ := hA
  have hN : N = ∅ := by
    by_contra hne
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hNu : N = Set.univ := Set.eq_univ_of_forall fun x => by
      have hxa : x = a := Subsingleton.elim x a
      rw [hxa]
      exact ha
    rw [hNu, measure_univ] at hN0
    exact one_ne_zero hN0
  have hA0 : A = ∅ := by
    rw [hN] at hAN
    exact Set.subset_empty_iff.1 hAN
  rw [hA0]
  exact MeasurableSpace.measurableSet_bot_iff.2 (Or.inl rfl)

theorem l2_completed : Kyprianou.Ch03.IsCompletedNaturalFiltration
    (Measure.dirac PUnit.unit) l2X l2F := by
  intro t
  rw [l2_natFiltr, l2_genFrom, l2F_apply, bot_sup_eq]

theorem l2_rightcont : ∀ t : ℝ≥0, l2F t = ⨅ s ∈ Set.Ioi t, l2F s := by
  intro t
  have hmem : (t + 1) ∈ Set.Ioi t := by
    rw [Set.mem_Ioi]
    exact_mod_cast (lt_add_one (t : ℝ))
  calc l2F t = ⊥ := l2F_apply t
    _ = ⨅ s ∈ Set.Ioi t, l2F s := by
        have hle : (⨅ s ∈ Set.Ioi t, l2F s) ≤ l2F (t + 1) :=
          le_trans (iInf_le (fun s => ⨅ _ : s ∈ Set.Ioi t, l2F s) (t + 1))
            (iInf_le (fun _ : (t + 1) ∈ Set.Ioi t => l2F (t + 1)) hmem)
        rw [l2F_apply] at hle
        exact le_antisymm bot_le hle

theorem l2_source : B1.SourceModel (Measure.dirac PUnit.unit) l2X l2F :=
  ⟨l2_levy, l2_completed, l2_rightcont⟩

/-! ## The exponential horizon (pattern: the N1 compliant rebuild). -/

/-- The rate-1 exponential law has density `s ↦ e^{-s}` on `[0, ∞)`. -/
theorem l2_dens :
    ProbabilityTheory.expMeasure 1 = volume.withDensity
      (fun s => ENNReal.ofReal (if 0 ≤ s then Real.exp (-s) else 0)) := by
  rw [show ProbabilityTheory.expMeasure (1 : ℝ) = ProbabilityTheory.gammaMeasure 1 1 from rfl,
    ProbabilityTheory.gammaMeasure]
  congr 1
  funext s
  by_cases hs : 0 ≤ s
  · rw [ProbabilityTheory.gammaPDF_of_nonneg hs]
    simp [hs, Real.Gamma_one]
  · rw [ProbabilityTheory.gammaPDF_of_neg (not_le.1 hs)]
    simp [hs]

theorem l2_dens_meas : Measurable
    (fun s : ℝ => ENNReal.ofReal (if 0 ≤ s then Real.exp (-s) else 0)) :=
  ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Ici (Real.measurable_exp.comp measurable_neg)
      measurable_const)

theorem l2_expMeasure_Iic (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.expMeasure 1 (Set.Iic x)
      = ENNReal.ofReal (1 - Real.exp (-x)) := by
  have htoReal : (ProbabilityTheory.expMeasure 1 (Set.Iic x)).toReal
      = 1 - Real.exp (-x) := by
    have h := ProbabilityTheory.cdf_expMeasure_eq (show (0 : ℝ) < 1 by norm_num) x
    rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def, if_pos hx] at h
    simpa using h
  rw [← htoReal]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem l2_expMeasure_Ioi (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.expMeasure 1 (Set.Ioi x)
      = ENNReal.ofReal (Real.exp (-x)) := by
  have hcompl : Set.Ioi x = (Set.Iic x)ᶜ := (Set.compl_Iic).symm
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic, l2_expMeasure_Iic x hx]
  have hsum : ENNReal.ofReal (Real.exp (-x)) + ENNReal.ofReal (1 - Real.exp (-x)) = 1 := by
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hx)))]
    rw [show Real.exp (-x) + (1 - Real.exp (-x)) = 1 by ring, ENNReal.ofReal_one]
  rw [← hsum]
  exact ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top

/-- The horizon map: identity on positive reals, `⊤` on nonpositive reals. -/
noncomputable def l2e : ℝ → WithTop ℝ≥0 :=
  fun η => if 0 < η then ((Real.toNNReal η : ℝ≥0) : WithTop ℝ≥0) else ⊤

theorem l2_horizon_survival (t : ℝ≥0) :
    ProbabilityTheory.expMeasure 1 {η | (t : WithTop ℝ≥0) < l2e η}
      = ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  have hset : {η | (t : WithTop ℝ≥0) < l2e η}
      = Set.Iic (0 : ℝ) ∪ Set.Ioi (t : ℝ) := by
    ext η
    by_cases hη : 0 < η
    · simp only [l2e, if_pos hη, Set.mem_setOf_eq, Set.mem_union,
        Set.mem_Iic, Set.mem_Ioi, WithTop.coe_lt_coe]
      constructor
      · intro h
        right
        have h2 : (t : ℝ) < ((Real.toNNReal η : ℝ≥0) : ℝ) := by exact_mod_cast h
        rwa [Real.coe_toNNReal η hη.le] at h2
      · intro h
        rcases h with h | h
        · have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
          linarith
        · have h2 : t < Real.toNNReal η := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal η hη.le]
            exact h
          exact h2
    · push_neg at hη
      have hl : l2e η = ⊤ := if_neg (not_lt.2 hη)
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      rw [hl]
      exact iff_of_true (WithTop.coe_lt_top t) (Or.inl hη)
  rw [hset, measure_union (by
    rw [Set.disjoint_left]
    intro η h1 h2
    simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2
    exact not_lt_of_ge (le_trans h1 (NNReal.coe_nonneg t)) h2) measurableSet_Ioi,
    l2_expMeasure_Iic 0 le_rfl]
  rw [l2_expMeasure_Ioi (t : ℝ) (NNReal.coe_nonneg t)]
  simp

theorem l2_hExp : B1.ExponentialHorizon (ProbabilityTheory.expMeasure 1) 1 l2e :=
  Or.inr ⟨by norm_num, fun t => by
    rw [l2_horizon_survival]
    congr 2
    rw [neg_one_mul]⟩

/-! ## The exponential-horizon maximum of the drift is `max η 0`. -/

theorem l2_expMax (pair : PUnit × ℝ) :
    B1.expMaximum l2X l2e pair = max pair.2 0 := by
  obtain ⟨ω, η⟩ := pair
  show B1.pathSupAt l2X (l2e η) ω = max η 0
  by_cases hη : 0 < η
  · have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ l2e η}
        = Set.Iic (Real.toNNReal η) := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_Iic, l2e, if_pos hη, WithTop.coe_le_coe]
    have himg : (fun s : ℝ≥0 => l2X s ω) '' Set.Iic (Real.toNNReal η)
        = Set.Icc 0 η := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        simp only [l2X, Set.mem_Icc]
        refine ⟨NNReal.coe_nonneg s, ?_⟩
        have hle : (s : ℝ) ≤ (Real.toNNReal η : ℝ) := by exact_mod_cast hs
        rwa [Real.coe_toNNReal η hη.le] at hle
      · intro hx
        refine ⟨Real.toNNReal x, ?_, ?_⟩
        · show Real.toNNReal x ≤ Real.toNNReal η
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx.1, Real.coe_toNNReal η hη.le]
          exact hx.2
        · simp only [l2X]
          rw [Real.coe_toNNReal x hx.1]
    show sSup ((fun s : ℝ≥0 => l2X s ω)
      '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ l2e η}) = max η 0
    rw [hset, himg, csSup_Icc hη.le, max_eq_left hη.le]
  · push_neg at hη
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ l2e η} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro s
      show (s : WithTop ℝ≥0) ≤ l2e η
      rw [l2e, if_neg (not_lt.2 hη)]
      exact le_top
    have himg : (fun s : ℝ≥0 => l2X s ω) '' Set.univ = Set.Ici (0 : ℝ) := by
      ext x
      constructor
      · rintro ⟨s, -, rfl⟩
        exact NNReal.coe_nonneg s
      · intro hx
        exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
    show sSup ((fun s : ℝ≥0 => l2X s ω)
      '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ l2e η}) = max η 0
    rw [hset, himg, Real.sSup_of_not_bddAbove (not_bddAbove_Ici (0 : ℝ)),
      max_eq_right hη]

/-! ## Integral facts about the rate-1 exponential law. -/

theorem l2_smul_exp : (fun η : ℝ =>
      (ENNReal.ofReal (if 0 ≤ η then Real.exp (-η) else 0)).toReal
        • Real.exp (-1 * max η 0))
    = Set.indicator (Set.Ici 0) (fun η => Real.exp (-2 * η)) := by
  funext η
  by_cases hη : 0 ≤ η
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hη)]
    simp only [if_pos hη, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul,
      max_eq_left hη, neg_one_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  · rw [Set.indicator_of_notMem (fun h => hη (Set.mem_Ici.1 h))]
    simp [if_neg hη]

theorem l2_density_lt_top : ∀ᵐ x ∂(volume : Measure ℝ),
    ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0) < ∞ :=
  ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem l2_integral_exp :
    ∫ η, Real.exp (-1 * max η 0) ∂(ProbabilityTheory.expMeasure 1) = 1 / 2 := by
  rw [l2_dens, integral_withDensity_eq_integral_toReal_smul l2_dens_meas
    l2_density_lt_top, l2_smul_exp,
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (show (-2 : ℝ) < 0 by norm_num) 0]
  norm_num

theorem l2_smul_mean : (fun η : ℝ =>
      (ENNReal.ofReal (if 0 ≤ η then Real.exp (-η) else 0)).toReal
        • (max η 0 - 1))
    = Set.indicator (Set.Ici 0) (fun η => (η - 1) * Real.exp (-η)) := by
  funext η
  by_cases hη : 0 ≤ η
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hη)]
    simp only [if_pos hη, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul,
      max_eq_left hη]
    exact mul_comm _ _
  · rw [Set.indicator_of_notMem (fun h => hη (Set.mem_Ici.1 h))]
    simp [if_neg hη]

theorem l2_integrableOn_exp_mul :
    IntegrableOn (fun η : ℝ => Real.exp (-η) * η) (Set.Ioi 0) volume := by
  have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
  refine h.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

theorem l2_integrableOn_exp :
    IntegrableOn (fun η : ℝ => Real.exp (-η)) (Set.Ioi 0) volume := by
  have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 1 by norm_num)
  refine h.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one]

theorem l2_integrable_mean : Integrable (fun η : ℝ => max η 0 - 1)
    (ProbabilityTheory.expMeasure 1) := by
  rw [l2_dens, integrable_withDensity_iff_integrable_smul₀' l2_dens_meas.aemeasurable
    l2_density_lt_top, l2_smul_mean, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi' (μ := (volume : Measure ℝ))
      (f := fun η : ℝ => (η - 1) * Real.exp (-η)) (b := (0 : ℝ)) (by simp)
      (by exact enorm_ne_top)]
  have hsub : IntegrableOn (fun η : ℝ => Real.exp (-η) * η - Real.exp (-η))
      (Set.Ioi 0) volume :=
    l2_integrableOn_exp_mul.sub l2_integrableOn_exp
  refine hsub.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  ring

theorem l2_integral_mean :
    ∫ η, (max η 0 - 1) ∂(ProbabilityTheory.expMeasure 1) = 0 := by
  rw [l2_dens, integral_withDensity_eq_integral_toReal_smul l2_dens_meas
    l2_density_lt_top, l2_smul_mean,
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hsub : ∫ η in Set.Ioi (0 : ℝ), (η - 1) * Real.exp (-η)
      = ∫ η in Set.Ioi (0 : ℝ), (Real.exp (-η) * η - Real.exp (-η)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    ring
  rw [hsub, integral_sub l2_integrableOn_exp_mul l2_integrableOn_exp]
  have hval : ∫ η in Set.Ioi (0 : ℝ), Real.exp (-η) * η = 1 := by
    have h := Real.Gamma_eq_integral (show (0 : ℝ) < 2 by norm_num)
    rw [show Real.Gamma 2 = 1 by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one, mul_one]] at h
    have hcongr : ∫ η in Set.Ioi (0 : ℝ), Real.exp (-η) * η
        = ∫ η in Set.Ioi (0 : ℝ), Real.exp (-η) * η ^ ((2 : ℝ) - 1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hcongr]
    exact h.symm
  rw [hval, integral_exp_neg_Ioi, neg_zero, Real.exp_zero, sub_self]

theorem l2_integral_prod_exp :
    ∫ pair, Real.exp (-1 * B1.expMaximum l2X l2e pair)
      ∂((Measure.dirac PUnit.unit).prod (ProbabilityTheory.expMeasure 1))
      = 1 / 2 := by
  have hfun : (fun pair : PUnit × ℝ => Real.exp (-1 * B1.expMaximum l2X l2e pair))
      = fun pair => Real.exp (-1 * max pair.2 0) :=
    funext fun p => by rw [l2_expMax p]
  rw [hfun, MeasureTheory.Measure.dirac_prod]
  show ∫ pair : PUnit × ℝ, Real.exp (-1 * max pair.2 0)
      ∂(Measure.map (fun η : ℝ => (PUnit.unit, η))
        (ProbabilityTheory.expMeasure 1)) = 1 / 2
  have hmeas : AEMeasurable (fun η : ℝ => (PUnit.unit, η))
      (ProbabilityTheory.expMeasure 1) :=
    measurable_prodMk_left.aemeasurable
  have hsm : AEStronglyMeasurable (fun pair : PUnit × ℝ => Real.exp (-1 * max pair.2 0))
      (Measure.map (fun η : ℝ => (PUnit.unit, η))
        (ProbabilityTheory.expMeasure 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_snd.max continuous_const))).aestronglyMeasurable
  rw [integral_map hmeas hsm]
  exact l2_integral_exp

/-! ## The remaining hypotheses in the countermodel. -/

theorem l2_dirac_real_univ : (Measure.dirac PUnit.unit).real Set.univ = 1 := by
  rw [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]

theorem l2_jump : B1.IsJumpMeasureFor (Measure.dirac PUnit.unit) l2X 0 := by
  refine ⟨by simp, integrable_zero_measure.integrableOn, 1, 0, le_rfl,
    fun θ => ⟨integrable_zero_measure, fun t => ?_⟩⟩
  dsimp only
  have hL : (∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((l2X t ω : ℝ) : ℂ))
        ∂(Measure.dirac PUnit.unit))
      = Complex.exp (Complex.I * (θ : ℂ) * ((t : ℝ) : ℂ)) := by
    have hfun : (fun ω => Complex.exp (Complex.I * (θ : ℂ) * ((l2X t ω : ℝ) : ℂ)))
        = fun _ => Complex.exp (Complex.I * (θ : ℂ) * ((t : ℝ) : ℂ)) :=
      funext fun ω => by simp [l2X]
    rw [hfun, integral_const, l2_dirac_real_univ, one_smul]
  rw [hL, integral_zero_measure]
  congr 1
  push_cast
  ring

theorem l2_posmoment : B1.PositiveJumpMoment (0 : Measure ℝ) 1 :=
  integrable_zero_measure.integrableOn

/-- The Appell family for `Y = max η 0` under `Exp(1)`, at order `n = 1`. -/
noncomputable def l2Q : ℕ → Polynomial ℝ :=
  fun k => if k = 0 then 1 else if k = 1 then Polynomial.X - Polynomial.C 1 else 0

theorem l2_hQ : B1.AppellPolynomialFamily ((Measure.dirac PUnit.unit).prod
    (ProbabilityTheory.expMeasure 1)) (B1.expMaximum l2X l2e) 1 l2Q := by
  refine ⟨by simp [l2Q], ?_, ?_⟩
  · intro k hk
    interval_cases k
    simp [l2Q, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C]
  · intro k hk1 hk2
    interval_cases k
    have heval : (fun pair : PUnit × ℝ => (l2Q 1).eval (B1.expMaximum l2X l2e pair))
        = fun pair => max pair.2 0 - 1 := by
      funext p
      rw [l2_expMax p]
      simp [l2Q, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [heval]
    constructor
    · rw [MeasureTheory.Measure.dirac_prod]
      show Integrable (fun pair : PUnit × ℝ => max pair.2 0 - 1)
        (Measure.map (fun η : ℝ => (PUnit.unit, η))
          (ProbabilityTheory.expMeasure 1))
      refine (integrable_map_measure
        ((continuous_snd.max continuous_const).sub continuous_const).aestronglyMeasurable
        (measurable_const.prodMk measurable_id).aemeasurable).2 ?_
      exact l2_integrable_mean
    · rw [MeasureTheory.Measure.dirac_prod]
      show (∫ pair : PUnit × ℝ, (max pair.2 0 - 1)
          ∂(Measure.map (fun η : ℝ => (PUnit.unit, η))
            (ProbabilityTheory.expMeasure 1))) = 0
      have hmeas : AEMeasurable (fun η : ℝ => (PUnit.unit, η))
          (ProbabilityTheory.expMeasure 1) :=
        measurable_prodMk_left.aemeasurable
      have hsm : AEStronglyMeasurable (fun pair : PUnit × ℝ => max pair.2 0 - 1)
          (Measure.map (fun η : ℝ => (PUnit.unit, η))
            (ProbabilityTheory.expMeasure 1)) :=
        ((continuous_snd.max continuous_const).sub continuous_const).aestronglyMeasurable
      rw [integral_map hmeas hsm]
      exact l2_integral_mean

/-! ## The degenerate ladder package: `H ≡ 0`, `κ(q, ·) ≡ 1`. -/

/-- The zero process. -/
def l2H : ℝ≥0 → PUnit → ℝ := fun _ _ => 0

/-- `κ(0, ·) = 0` (forced by `H ≡ 0`), `κ(a, ·) = 1` for `a ≠ 0` — in
particular `κ(q, ·) ≡ 1` at `q = 1`, with Bernstein data `a0 = 1`, `d0 = 0`,
`νH = 0`. Nothing in the package ties this `κ(q, ·)` to `X`. -/
noncomputable def l2κ : ℝ → ℝ → ℝ := fun a _ => if a = 0 then 0 else 1

theorem l2_levyH : LevyFoundations.IsLevyProcess l2H (Measure.dirac PUnit.unit) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · intro n t _ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _hS
    have hinc : ∀ i : Fin n,
        (fun ω ↦ l2H (t i.succ) ω - l2H (t i.castSucc) ω) = fun _ => (0 : ℝ) :=
      fun i => funext fun ω => by
        show (0 : ℝ) - 0 = 0
        exact sub_self 0
    show (Measure.dirac PUnit.unit)
        (⋂ i ∈ S, (fun ω ↦ l2H (t i.succ) ω - l2H (t i.castSucc) ω) ⁻¹' sets i)
      = ∏ i ∈ S, (Measure.dirac PUnit.unit)
        ((fun ω ↦ l2H (t i.succ) ω - l2H (t i.castSucc) ω) ⁻¹' sets i)
    have hset : (⋂ i ∈ S, (fun ω ↦ l2H (t i.succ) ω - l2H (t i.castSucc) ω) ⁻¹' sets i)
        = ⋂ i ∈ S, (fun _ : PUnit => (0 : ℝ)) ⁻¹' sets i :=
      Set.iInter_congr fun i => Set.iInter_congr fun _ => by rw [hinc i]
    have hprod : (∏ i ∈ S, (Measure.dirac PUnit.unit)
          ((fun ω ↦ l2H (t i.succ) ω - l2H (t i.castSucc) ω) ⁻¹' sets i))
        = ∏ i ∈ S, (Measure.dirac PUnit.unit)
          ((fun _ : PUnit => (0 : ℝ)) ⁻¹' sets i) :=
      Finset.prod_congr rfl fun i _ => by rw [hinc i]
    rw [hset, hprod]
    show (Measure.dirac PUnit.unit)
        (⋂ i ∈ S, (fun _ : PUnit => (0 : ℝ)) ⁻¹' sets i)
      = ∏ i ∈ S, (Measure.dirac PUnit.unit)
        ((fun _ : PUnit => (0 : ℝ)) ⁻¹' sets i)
    by_cases hall : ∀ i ∈ S, (0 : ℝ) ∈ sets i
    · have hpre : ∀ i ∈ S, (fun _ : PUnit => (0 : ℝ)) ⁻¹' sets i = Set.univ :=
        fun i hi => Set.eq_univ_of_forall fun ω => hall i hi
      have hInter : (⋂ i ∈ S, (fun _ : PUnit => (0 : ℝ)) ⁻¹' sets i) = Set.univ :=
        Set.eq_univ_of_forall fun ω =>
          Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => hall i hi
      rw [hInter, measure_univ]
      symm
      apply Finset.prod_eq_one
      intro i hi
      rw [hpre i hi, measure_univ]
    · push_neg at hall
      obtain ⟨i₀, hi₀S, h0⟩ := hall
      have hpre0 : (fun _ : PUnit => (0 : ℝ)) ⁻¹' sets i₀ = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun ω hω => h0 hω
      have hInter0 : (⋂ i ∈ S, (fun _ : PUnit => (0 : ℝ)) ⁻¹' sets i) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro ω hω
        exact h0 (Set.mem_iInter.1 (Set.mem_iInter.1 hω i₀) hi₀S)
      rw [hInter0, measure_empty]
      exact (Finset.prod_eq_zero hi₀S (by rw [hpre0, measure_empty])).symm
  · intro s h
    have hfun : LevyFoundations.increment l2H s (s + h)
        = LevyFoundations.increment l2H 0 h := by
      funext ω
      simp [LevyFoundations.increment, l2H]
    have hinc0 : LevyFoundations.increment l2H 0 h = fun _ => (0 : ℝ) := by
      funext ω
      simp [LevyFoundations.increment, l2H]
    rw [hfun, hinc0]
    exact IdentDistrib.refl aemeasurable_const
  · apply Filter.Eventually.of_forall
    intro ω t
    exact ⟨continuousWithinAt_const, 0,
      tendsto_const_nhds.mono_left nhdsWithin_le_nhds⟩

theorem l2_hLad :
    LevyFoundations.IsLevyProcess l2H (Measure.dirac PUnit.unit) ∧
    (∀ t : ℝ≥0, AEMeasurable (l2H t) (Measure.dirac PUnit.unit)) ∧
    (∀ᵐ ω ∂(Measure.dirac PUnit.unit), Monotone (fun t : ℝ≥0 => l2H t ω)) ∧
    (∀ t : ℝ≥0, ∀ᵐ ω ∂(Measure.dirac PUnit.unit),
      ∃ s : ℝ≥0, l2H t ω = B1.pathSupAt l2X ((s : WithTop ℝ≥0)) ω) ∧
    (∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
      (∫ ω, Real.exp (-θ * l2H t ω) ∂(Measure.dirac PUnit.unit))
        = Real.exp (-(t : ℝ) * l2κ 0 θ)) ∧
    (∀ θ : ℝ, 0 ≤ θ → 0 < l2κ 1 θ) ∧
    0 ≤ (1 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : Measure ℝ) (Set.Iic 0) = 0 ∧
    IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) (0 : Measure ℝ) ∧
    (∀ θ : ℝ, 0 ≤ θ → l2κ 1 θ
      = 1 + 0 * θ + ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x))
        ∂(0 : Measure ℝ)) := by
  refine ⟨l2_levyH, fun t => aemeasurable_const, ?_, ?_, ?_, ?_, by norm_num,
    by norm_num, by simp, integrable_zero_measure.integrableOn, ?_⟩
  · exact Filter.Eventually.of_forall fun ω => monotone_const
  · intro t
    apply Filter.Eventually.of_forall
    intro ω
    refine ⟨0, ?_⟩
    show (0 : ℝ) = B1.pathSupAt l2X (((0 : ℝ≥0)) : WithTop ℝ≥0) ω
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)} = {0} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, WithTop.coe_le_coe]
      constructor
      · intro hle
        exact le_antisymm hle zero_le
      · intro h
        rw [h]
    unfold B1.pathSupAt
    rw [hset]
    simp [l2X, Set.image_singleton]
  · intro t θ _hθ
    have h1 : (∫ ω, Real.exp (-θ * l2H t ω) ∂(Measure.dirac PUnit.unit)) = 1 := by
      have hfun : (fun ω => Real.exp (-θ * l2H t ω)) = fun _ => (1 : ℝ) :=
        funext fun ω => by simp [l2H]
      rw [hfun, integral_const, l2_dirac_real_univ, one_smul]
    rw [h1]
    simp [l2κ]
  · intro θ _hθ
    simp [l2κ]
  · intro θ _hθ
    simp [l2κ, Measure.restrict_zero, integral_zero_measure]

/-! ## Assembly: the identity fails at `θ = 1` (`1 / 2 ≠ 1`). -/

theorem solution :
    ¬ (∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q)
    (H : ℝ≥0 → Ω → ℝ) (κ : ℝ → ℝ → ℝ) (a0 d0 : ℝ) (νH : Measure ℝ)
    (hLad : LevyFoundations.IsLevyProcess H P ∧
      (∀ t : ℝ≥0, AEMeasurable (H t) P) ∧
      (∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => H t ω)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∃ s : ℝ≥0, H t ω = B1.pathSupAt X ((s : WithTop ℝ≥0)) ω) ∧
      (∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
        (∫ ω, Real.exp (-θ * H t ω) ∂P) = Real.exp (-(t : ℝ) * κ 0 θ)) ∧
      (∀ θ : ℝ, 0 ≤ θ → 0 < κ q θ) ∧
      0 ≤ a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ q θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)),
    ∀ θ : ℝ, 0 ≤ θ →
      (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν))
        = κ q 0 / κ q θ) := by
  intro h
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  have key := @h PUnit ℝ _ _ (Measure.dirac PUnit.unit) _
    (ProbabilityTheory.expMeasure 1) _ l2F l2X l2e 0 1 1 l2Q
    l2_source l2_jump (le_refl 1) (by norm_num) l2_posmoment l2_hExp l2_hQ
    l2H l2κ 1 0 0 l2_hLad
  have h1 := key 1 zero_le_one
  rw [l2_integral_prod_exp] at h1
  have hκ : l2κ 1 0 = 1 ∧ l2κ 1 1 = 1 := ⟨by simp [l2κ], by simp [l2κ]⟩
  rw [hκ.1, hκ.2] at h1
  norm_num at h1
