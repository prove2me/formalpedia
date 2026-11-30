-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_stopped_mesh_payment_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:49:12.428945+00:00
-- url     : https://prove2.me/submissions/36ac7c2b-c39e-4923-8153-76cea387c7c6

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_de.hex_b2.Thm_AvramDividend_Classical_avram_a07_finite_measure_strict_grid_quadrature_convergence
import Theorems.hex_21.hex_59.Thm_AvramDividend_Classical_avram_p3_g2_original_prepayment_riskProcess_joint_measurable
import Theorems.hex_bc.hex_08.Thm_AvramDividend_Classical_avram_gbB269_original_postpayment_reserve_joint_time_sample_measurable
import Theorems.hex_d1.hex_2a.Thm_AvramDividend_Classical_avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable
import Theorems.hex_e0.hex_89.Thm_AvramDividend_Classical_avram_gbB30_zero_nu_original_generator_exact
import Theorems.hex_b4.hex_62.Thm_AvramDividend_Classical_avram_ubv_top11_original_zero_nu_global_continuous_ae
import Theorems.hex_11.hex_b4.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_has_leftLimits
import Theorems.hex_b1.hex_c6.Thm_AvramDividend_Classical_avram_bv_source14_original_dividend_rightLimit_leftLim_eq_pre
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Theorems.hex_86.hex_ee.Thm_AvramDividend_Classical_avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
import Theorems.hex_fe.hex_fc.Thm_AvramDividend_Classical_avram_a07_local_C2_secant_endpoint_convergence
import Theorems.hex_9e.hex_46.Thm_AvramDividend_Classical_avram_a07_dividendMeasure_Ioo_prepayment_mass
import Theorems.hex_f9.hex_21.Thm_AvramDividend_Classical_dividendMeasure_Ioc_rightLimit
import Theorems.hex_28.hex_a3.Thm_AvramDividend_Classical_dividendMeasure_Ioc_lt_top
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_70.hex_cb.Thm_AvramDividend_Classical_avram_ubv_top12_original_zero_nu_capped_path_uniform_continuity

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
open Filter
open scoped Topology
open ProbabilityTheory
/-- Transfer convergence from a measurable patch to the actual functions
when they coincide on measurable events eventually almost surely. -/
private theorem a07_patch_convergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (A B : ℕ → Ω → ℝ) (f : Ω → ℝ) (good : ℕ → Set Ω)
    (hB : ∀ j, Measurable (B j))
    (hG : ∀ j, MeasurableSet (good j))
    (hEq : ∀ j ω, ω ∈ good j → A j ω = B j ω)
    (hEventually : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∈ good j)
    (hLim : ∀ᵐ ω ∂P, Tendsto (fun j => A j ω) atTop (𝓝 (f ω))) :
    TendstoInMeasure P A atTop f := by
  classical
  have hPatch : TendstoInMeasure P B atTop f := by
    apply tendstoInMeasure_of_tendsto_ae (fun j => (hB j).aestronglyMeasurable)
    filter_upwards [hEventually, hLim] with ω hg hl
    exact hl.congr' (hg.mono (fun j hj => hEq j ω hj))
  let I : ℕ → Ω → ℝ := fun j ω => if ω ∈ good j then 0 else 1
  have hI : TendstoInMeasure P I atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun j => (Measurable.ite (hG j) measurable_const measurable_const :
        Measurable (I j)).aestronglyMeasurable)
    filter_upwards [hEventually] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono (fun j hj => by simp [I, hj]))
  have hBad : Tendsto (fun j => P (good j)ᶜ) atTop (𝓝 0) := by
    have hh := tendstoInMeasure_iff_dist.mp hI 1 (by norm_num)
    have hset (j : ℕ) : {ω | (1 : ℝ) ≤ dist (I j ω) 0} = (good j)ᶜ := by
      ext ω
      by_cases h : ω ∈ good j <;> simp [I, h, Real.dist_eq]
    simpa only [hset] using hh
  rw [tendstoInMeasure_iff_dist] at hPatch ⊢
  intro ε hε
  have hh := (hPatch ε hε).add hBad
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => by positivity) (fun j => ?_)
  calc
    _ ≤ P ({ω | ε ≤ dist (B j ω) (f ω)} ∪ (good j)ᶜ) := by
      apply measure_mono
      intro ω hω
      by_cases h : ω ∈ good j
      · left
        change ε ≤ dist (B j ω) (f ω)
        rw [← hEq j ω h]
        exact hω
      · exact Or.inr h
    _ ≤ _ := measure_union_le _ _

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0)
    (q : ℝ) (v : ℝ → ℝ) (a b l u : ℝ) (hal : a < l) (hub : u < b)
    (hv : ContDiffOn ℝ 2 v (Ioo a b))
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ρ : Ω → ℝ≥0) (T : ℝ≥0)
    (hStop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hBound : ∀ ω, ρ ω ≤ T)
    (hInitial : ∀ ω, x - rightLimit D 0 ω ∈ Icc l u)
    (hActive : ∀ ω t, 0 < t → t < ρ ω →
      riskProcess X x D t ω ∈ Icc l u ∧
      (riskProcess X x D t ω - (rightLimit D t ω - D t ω)) ∈ Icc l u)
    (hTerminal : ∀ᵐ ω ∂P, 0 < ρ ω → riskProcess X x D (ρ ω) ω ∈ Icc l u) :
  let pre : ℝ≥0 → Ω → ℝ := riskProcess X x D
  let jump : ℝ≥0 → Ω → ℝ := fun t ω => rightLimit D t ω - D t ω
  let post : ℝ≥0 → Ω → ℝ := fun t ω => pre t ω - jump t ω
  let toll : Ω → ℝ → ℝ := fun ω s =>
    if jump s.toNNReal ω = 0 then deriv v (pre s.toNNReal ω)
    else (v (pre s.toNNReal ω) - v (post s.toNNReal ω)) / jump s.toNNReal ω
  let paid : Ω → ℝ → ℝ := fun ω s => Real.exp (-(q * s)) * toll ω s
  let finish : Ω → ℝ := fun ω =>
    if ρ ω = 0 then post (ρ ω) ω else pre (ρ ω) ω
  let driftTerm : Ω → ℝ → ℝ := fun ω s =>
    Real.exp (-(q * s)) * (X.generator v (pre s.toNNReal ω) - q * v (pre s.toNNReal ω))
  let clamp : ℝ → ℝ := fun y => max l (min u y)
  let R : ℝ≥0 → Ω → ℝ := fun t ω => X.X t ω - (t : ℝ) * X.c
  let step : ℕ → ℝ≥0 := fun j => T / ((j + 1 : ℕ) : ℝ≥0)
  let left : ℕ → ℕ → ℝ≥0 := fun j i => (i : ℝ≥0) * step j
  let weight : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    if ρ ω ≤ left j i then 0 else
      Real.exp (-(q * (left j i : ℝ))) * deriv v (clamp (post (left j i) ω))
  let S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j + 1),
    weight j i ω * (R (left j i + step j) ω - R (left j i) ω)
  let residual : Ω → ℝ := fun ω =>
    (Real.exp (-(q * (ρ ω : ℝ))) * v (finish ω) +
      (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω))) -
        v (post 0 ω) - (∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s)
  let g : ℕ → ℕ → Ω → ℝ≥0 := fun j i ω => min (left j i) (ρ ω)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if t = ρ ω then finish ω else post t ω
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let Z : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    Y (g j i ω) ω + X.X (g j (i+1) ω) ω - X.X (g j i ω) ω
  let Pay : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    E (g j (i+1) ω) * (v (Z j i ω) - v (Y (g j (i+1) ω) ω))
  let Drift : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    E (g j i ω) * (X.generator v (Y (g j i ω) ω) - q * v (Y (g j i ω) ω)) *
      ((g j (i+1) ω : ℝ) - (g j i ω : ℝ))
  let Driver : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    (E (g j (i+1) ω) * v (Z j i ω) - E (g j i ω) * v (Y (g j i ω) ω))
  TendstoInMeasure P Pay atTop (fun ω => ∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω)) := by 
  classical
  intro pre jump post toll paid finish driftTerm clamp R step left weight S residual
  intro g Y E Z Pay Drift Driver
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero
    (μ := P) (s := Set.univ) (by simp)
  have hlu : l ≤ u := (hInitial ω₀).1.trans (hInitial ω₀).2
  let L := (a+l)/2
  let U := (u+b)/2
  have hL : a < L ∧ L < l := by dsimp [L]; constructor <;> linarith
  have hU : u < U ∧ U < b := by dsimp [U]; constructor <;> linarith
  have hBand : Icc L U ⊆ Ioo a b :=
    fun y hy => ⟨hL.1.trans_le hy.1, hy.2.trans_lt hU.2⟩
  have hInner : Icc l u ⊆ Icc L U :=
    fun y hy => ⟨hL.2.le.trans hy.1, hy.2.trans hU.1.le⟩
  have hgMono (j : ℕ) (ω : Ω) : Monotone (fun i => g j i ω) := by
    intro i k hik
    exact min_le_min_right _ (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hik) ((by positivity)))
  have hg0 (j : ℕ) (ω : Ω) : g j 0 ω = 0 := by simp [g, left]
  have hg1 (j : ℕ) (ω : Ω) : g j (j+1) ω = ρ ω := by
    have hn : (((j+1 : ℕ) : ℝ≥0)) ≠ 0 := by positivity
    have hleft : left j (j+1) = T := by
      dsimp [left, step]
      rw [mul_comm, div_mul_cancel₀ _ hn]
    simp [g, hleft, min_eq_right (hBound ω)]
  have hnext (j i : ℕ) : left j (i+1) = left j i + step j := by
    dsimp [left]
    push_cast
    ring
  have hgLe (j i : ℕ) (ω : Ω) : g j i ω ≤ ρ ω := min_le_right _ _
  have hwidth (j i : ℕ) (ω : Ω) :
      (g j (i+1) ω : ℝ) - (g j i ω : ℝ) ≤ (step j : ℝ) := by
    by_cases hh : left j i ≤ ρ ω
    · have hnextle : g j (i+1) ω ≤ left j i + step j := by
        rw [← hnext]
        exact min_le_left _ _
      have hreal : (g j (i+1) ω : ℝ) ≤ (left j i : ℝ) + (step j : ℝ) := by
        exact_mod_cast hnextle
      rw [show g j i ω = left j i from min_eq_left hh]
      linarith
    · have hcur : g j i ω = ρ ω := min_eq_right (le_of_not_ge hh)
      have hreal : (g j (i+1) ω : ℝ) ≤ (ρ ω : ℝ) :=
        NNReal.coe_le_coe.mpr (hgLe j (i+1) ω)
      rw [hcur]
      linarith [NNReal.coe_nonneg (step j)]
  have hstep0 : Tendsto (fun j => (step j : ℝ)) atTop (𝓝 0) := by
    simpa [step, NNReal.coe_div, NNReal.coe_natCast, Function.comp_def, Nat.cast_add] using
      ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp
        (tendsto_add_atTop_nat 1))
  have hpost0 (ω : Ω) : post 0 ω ∈ Icc l u := by
    simpa [post, pre, jump, riskProcess, X.X_zero, hD.1] using hInitial ω
  have hpostActive (ω : Ω) (t : ℝ≥0) (ht : t < ρ ω) :
      post t ω ∈ Icc l u := by
    by_cases h : t = 0
    · simpa [h] using hpost0 ω
    · exact (hActive ω t (bot_lt_iff_ne_bot.mpr h) ht).2

  have hp : Measurable (fun z : ℝ≥0 × Ω => pre z.1 z.2) :=
    avram_p3_g2_original_prepayment_riskProcess_joint_measurable X x D hD
  have hz : Measurable (fun z : ℝ≥0 × Ω => post z.1 z.2) := by
    convert avram_gbB269_original_postpayment_reserve_joint_time_sample_measurable X x D hD using 1
    funext z
    dsimp [post, pre, jump, riskProcess]
    ring
  have hρr := avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable ρ hStop
  have hρ : Measurable ρ := by
    convert hρr.real_toNNReal using 1
    funext ω
    simp
  have hf : Measurable finish := Measurable.ite (hρ (measurableSet_singleton 0))
    (hz.comp (hρ.prodMk measurable_id)) (hp.comp (hρ.prodMk measurable_id))
  have hgm (j i : ℕ) : Measurable (g j i) := measurable_const.min hρ
  have hYm (j i : ℕ) : Measurable (fun ω => Y (g j i ω) ω) :=
    Measurable.ite (measurableSet_eq_fun (hgm j i) hρ) hf
      (hz.comp ((hgm j i).prodMk measurable_id))

  have hYband (ω : Ω) (hterm : 0 < ρ ω → pre (ρ ω) ω ∈ Icc l u)
      (t : ℝ≥0) (ht : t ≤ ρ ω) : Y t ω ∈ Icc l u := by
    by_cases hh : t = ρ ω
    · subst t
      by_cases hzero : ρ ω = 0
      · simpa [Y, finish, hzero] using hpost0 ω
      · simpa [Y, finish, hzero] using hterm (bot_lt_iff_ne_bot.mpr hzero)
    · simpa [Y, hh] using hpostActive ω t (lt_of_le_of_ne ht hh)
  let C : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    E (g j (i+1) ω) *
      (if Z j i ω = Y (g j (i+1) ω) ω then deriv v (Z j i ω)
       else (v (Z j i ω) - v (Y (g j (i+1) ω) ω)) /
         (Z j i ω - Y (g j (i+1) ω) ω))
  have hmass (j i : ℕ) (ω : Ω) :
      (dividendMeasure D ω
        (Ioc (g j i ω : ℝ) (g j (i+1) ω : ℝ) ∩ Ioo 0 (ρ ω : ℝ))).toReal =
        Z j i ω - Y (g j (i+1) ω) ω := by
    let s := g j i ω
    let t := g j (i+1) ω
    have hst : s ≤ t := hgMono j ω (Nat.le_succ i)
    have ht : t ≤ ρ ω := hgLe j (i+1) ω
    change (dividendMeasure D ω
      (Ioc (s : ℝ) (t : ℝ) ∩ Ioo 0 (ρ ω : ℝ))).toReal =
      (Y s ω + X.X t ω - X.X s ω) - Y t ω
    by_cases he : s = t
    · simp [he]
    · have hlt : s < t := lt_of_le_of_ne hst he
      have hs : s ≠ ρ ω := ne_of_lt (hlt.trans_le ht)
      have hstR : (s : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt
      by_cases hfinal : t = ρ ω
      · have hset : Ioc (s : ℝ) (t : ℝ) ∩ Ioo 0 (ρ ω : ℝ) =
            Ioo (s : ℝ) (t : ℝ) := by
          ext r
          rw [← hfinal]
          simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
          constructor
          · exact fun h => ⟨h.1.1, h.2.2⟩
          · intro h
            exact ⟨⟨h.1, h.2.le⟩, ⟨(NNReal.coe_nonneg s).trans_lt h.1,h.2⟩⟩
        rw [hset, avram_a07_dividendMeasure_Ioo_prepayment_mass D hD ω s t hlt]
        have hpos : ρ ω ≠ 0 := ne_of_gt (hfinal ▸ (show 0 ≤ s by positivity).trans_lt hlt)
        simp [Y, hs, hfinal, finish, hpos, post, pre, jump, riskProcess] <;> ring
      · have hltρ : t < ρ ω := lt_of_le_of_ne ht hfinal
        have hset : Ioc (s : ℝ) (t : ℝ) ∩ Ioo 0 (ρ ω : ℝ) =
            Ioc (s : ℝ) (t : ℝ) := by
          ext r
          simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
          exact ⟨fun h => h.1, fun h => ⟨h, ⟨(NNReal.coe_nonneg s).trans_lt h.1,
            h.2.trans_lt (NNReal.coe_lt_coe.mpr hltρ)⟩⟩⟩
        rw [hset, dividendMeasure_Ioc_rightLimit D hD,
          ENNReal.toReal_ofReal (sub_nonneg.mpr
            (avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω hst))]
        simp [Y, hs, hfinal, post, pre, jump, riskProcess] <;> ring
  have hord (j i : ℕ) (ω : Ω) : Y (g j (i+1) ω) ω ≤ Z j i ω := by
    apply sub_nonneg.mp
    rw [← hmass j i ω]
    exact ENNReal.toReal_nonneg
  have hPayEq (j : ℕ) (ω : Ω) : Pay j ω =
      ∑ i ∈ Finset.range (j+1), C j i ω *
        (dividendMeasure D ω
          (Ioc (g j i ω : ℝ) (g j (i+1) ω : ℝ) ∩ Ioo 0 (ρ ω : ℝ))).toReal := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hmass]
    dsimp [C]
    by_cases hh : Z j i ω = Y (g j (i+1) ω) ω
    · simp [hh]
    · rw [if_neg hh]
      rw [mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hh)]
  let good : ℕ → Set Ω := fun j => {ω | ∀ i ∈ Finset.range (j+1),
    Z j i ω ∈ Icc L U ∧ Y (g j (i+1) ω) ω ∈ Icc L U}
  have hZm (j i : ℕ) : Measurable (Z j i) := by
    have hXm (k : ℕ) : Measurable (fun ω => X.X (g j k ω) ω) :=
      (avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
        X hX D hD ρ hStop (step j) k).1
    exact ((hYm j i).add (hXm (i+1))).sub (hXm i)
  have hGoodMeas (j : ℕ) : MeasurableSet (good j) := by
    have heq : good j = ⋂ i : ℕ, {ω | i ∈ Finset.range (j+1) →
        Z j i ω ∈ Icc L U ∧ Y (g j (i+1) ω) ω ∈ Icc L U} := by
      ext ω
      simp [good]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ Finset.range (j+1)
    · simp only [hi, true_implies]
      exact ((hZm j i) measurableSet_Icc).inter ((hYm j (i+1)) measurableSet_Icc)
    · simp [hi]
  let V : ℝ → ℝ := (Ioo a b).piecewise v (fun _ => 0)
  have hV : Measurable V :=
    hv.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
  let Pay₀ : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    E (g j (i+1) ω) * (V (Z j i ω) - V (Y (g j (i+1) ω) ω))
  have hPatch (j : ℕ) : Measurable (Pay₀ j) := by
    apply Finset.measurable_sum
    intro i hi
    exact (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp (hgm j (i+1)))).neg)).mul
      ((hV.comp (hZm j i)).sub (hV.comp (hYm j (i+1))))
  have hSame (j : ℕ) (ω : Ω) (h : ω ∈ good j) : Pay j ω = Pay₀ j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hZ,hY⟩ := h i hi
    simp [V, Set.piecewise_eq_of_mem _ _ _ (hBand hZ),
      Set.piecewise_eq_of_mem _ _ _ (hBand hY)]
  have hGood : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∈ good j := by
    filter_upwards [hTerminal,
      avram_ubv_top12_original_zero_nu_capped_path_uniform_continuity X hν T]
      with ω hterm hUC
    let η := min (l-L) (U-u)
    have hη : 0 < η := lt_min (sub_pos.mpr hL.2) (sub_pos.mpr hU.1)
    obtain ⟨d, hd, hX⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
    have hSmall := (Metric.tendsto_atTop.mp hstep0) d hd
    obtain ⟨N,hN⟩ := hSmall
    refine eventually_atTop.mpr ⟨N, ?_⟩
    intro j hj
    intro i hi
    have hs : g j i ω ∈ Icc 0 T :=
      ⟨by positivity, (hgLe j i ω).trans (hBound ω)⟩
    have ht : g j (i+1) ω ∈ Icc 0 T :=
      ⟨by positivity, (hgLe j (i+1) ω).trans (hBound ω)⟩
    have hw := hwidth j i ω
    have hm := NNReal.coe_le_coe.mpr (hgMono j ω (Nat.le_succ i))
    have hd' : dist (g j (i+1) ω) (g j i ω) < d := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm)]
      have h := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h
      exact hw.trans_lt h
    have hInc := hX _ ht _ hs hd'
    rw [Real.dist_eq] at hInc
    have hY := hYband ω hterm _ (hgLe j i ω)
    have hYn := hYband ω hterm _ (hgLe j (i+1) ω)
    refine ⟨?_, hInner hYn⟩
    have habs := abs_lt.mp hInc
    have hlη : η ≤ l-L := min_le_left _ _
    have huη : η ≤ U-u := min_le_right _ _
    change L ≤ Z j i ω ∧ Z j i ω ≤ U
    dsimp [Z]
    constructor <;> linarith [hY.1,hY.2,habs.1,habs.2,hlη,huη]
  apply a07_patch_convergence Pay Pay₀
    (fun ω => ∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω))
    good hPatch hGoodMeas hSame hGood
  filter_upwards [hGood, avram_ubv_top11_original_zero_nu_global_continuous_ae X hν]
    with ω hgood hcont
  have hc₁ := hv.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc₁.mono hBand)
  let B := Real.exp (|q| * (T : ℝ)) * max K 0
  have hSecant (p r : ℝ) (hrp : r ≤ p) (hp : p ∈ Icc L U) (hr : r ∈ Icc L U) :
      |if p=r then deriv v p else (v p-v r)/(p-r)| ≤ max K 0 := by
    by_cases he : p=r
    · simp only [if_pos he]
      exact (by simpa [Real.norm_eq_abs] using hK p hp :
        |deriv v p| ≤ K).trans (le_max_left _ _)
    · have hsub : Icc r p ⊆ Ioo a b :=
        fun z hz => hBand ⟨hr.1.trans hz.1,hz.2.trans hp.2⟩
      obtain ⟨z,hz,hval⟩ := exists_deriv_eq_slope v
        (lt_of_le_of_ne hrp (Ne.symm he)) (hv.continuousOn.mono hsub)
        ((hv.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hsub))
      have hz' : z ∈ Icc L U := ⟨hr.1.trans hz.1.le,hz.2.le.trans hp.2⟩
      rw [if_neg he, ← hval]
      exact (by simpa [Real.norm_eq_abs] using hK z hz' :
        |deriv v z| ≤ K).trans (le_max_left _ _)
  have hBoundC : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (j+1), |C j i ω| ≤ B := by
    filter_upwards [hgood] with j hj
    intro i hi
    have he : E (g j (i+1) ω) ≤ Real.exp (|q| * (T : ℝ)) := by
      dsimp [E]
      apply Real.exp_le_exp.mpr
      calc
        -(q * (g j (i+1) ω : ℝ)) = (-q) * (g j (i+1) ω : ℝ) := by ring
        _ ≤ |q| * (g j (i+1) ω : ℝ) := mul_le_mul_of_nonneg_right
          (neg_le_abs q) (NNReal.coe_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr ((hgLe j (i+1) ω).trans (hBound ω))) (abs_nonneg _)
    obtain ⟨hZ,hY⟩ := hj i hi
    dsimp [C]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul he (hSecant _ _ (hord j i ω) hZ hY) (abs_nonneg _) (Real.exp_pos _).le
  let G : ℕ → ℕ → ℝ := fun j i => (g j i ω : ℝ)
  have hLocal (t : ℝ) (ht : t ∈ Ioo 0 (ρ ω : ℝ)) (i : ℕ → ℕ)
      (hi : ∀ j, i j ∈ Finset.range (j+1) ∧ t ∈ Ioc (G j (i j)) (G j (i j+1))) :
      Tendsto (fun j => C j (i j) ω) atTop (𝓝 (paid ω t)) := by
    let s := t.toNNReal
    let k : ℕ → ℝ≥0 := fun j => g j (i j) ω
    let r : ℕ → ℝ≥0 := fun j => g j (i j+1) ω
    have hs : (s : ℝ) = t := Real.coe_toNNReal t ht.1.le
    have hst : s < ρ ω := NNReal.coe_lt_coe.mp (by simpa only [hs] using ht.2)
    have hspos : 0 < s := Real.toNNReal_pos.mpr ht.1
    have hleft : Tendsto (fun j => (k j : ℝ)) atTop (𝓝 t) := by
      have htlow : Tendsto (fun j => t - (step j : ℝ)) atTop (𝓝 t) := by
        simpa using (tendsto_const_nhds.sub hstep0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le htlow tendsto_const_nhds
        (fun j => ?_) (fun j => (hi j).2.1.le)
      have hw := hwidth j (i j) ω
      have hh := (hi j).2.2
      change t ≤ (g j (i j+1) ω : ℝ) at hh
      dsimp [k]
      linarith
    have hright : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 t) := by
      have htup : Tendsto (fun j => t + (step j : ℝ)) atTop (𝓝 t) := by
        simpa using (tendsto_const_nhds.add hstep0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htup
        (fun j => (hi j).2.2) (fun j => ?_)
      have hw := hwidth j (i j) ω
      have hh := (hi j).2.1
      change (g j (i j) ω : ℝ) < t at hh
      dsimp [r]
      linarith
    have hk : Tendsto k atTop (𝓝 s) :=
      NNReal.tendsto_coe.mp (by simpa [hs] using hleft)
    have hr : Tendsto r atTop (𝓝 s) :=
      NNReal.tendsto_coe.mp (by simpa [hs] using hright)
    have hkle (j : ℕ) : k j < s := by
      apply NNReal.coe_lt_coe.mp
      rw [hs]
      exact (hi j).2.1
    have hrge (j : ℕ) : s ≤ r j := by
      apply NNReal.coe_le_coe.mp
      rw [hs]
      exact (hi j).2.2
    have hkWithin : Tendsto k atTop (𝓝[<] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hk, Eventually.of_forall hkle⟩
    have hrWithin : Tendsto r atTop (𝓝[Ici s] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hrge⟩
    have hDlim := tendsto_leftLim_of_tendsto
      (dividendStrategy_rightLimit_has_leftLimits D hD ω s hspos)
    rw [avram_bv_source14_original_dividend_rightLimit_leftLim_eq_pre D hD ω s hspos]
      at hDlim
    have hDleft := hDlim.comp hkWithin
    have hDright := (dividendStrategy_rightLimit_rightContinuous D hD ω s).tendsto.comp
      hrWithin
    have hXright := hcont.continuousAt.tendsto.comp hr
    have hZlim : Tendsto (fun j => Z j (i j) ω) atTop (𝓝 (pre s ω)) := by
      have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add hXright).sub hDleft
      have hh' : Tendsto (fun j => x + X.X (r j) ω - rightLimit D (k j) ω)
          atTop (𝓝 (pre s ω)) := by simpa [pre, riskProcess] using hh
      exact hh'.congr (fun j => by
        have hneq : k j ≠ ρ ω := ne_of_lt ((hkle j).trans hst)
        simp [Z, k, r, Y, hneq, post, pre, jump, riskProcess] <;> ring)
    have hYlim : Tendsto (fun j => Y (r j) ω) atTop (𝓝 (post s ω)) := by
      have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add hXright).sub hDright
      have hh' : Tendsto (fun j => x + X.X (r j) ω - rightLimit D (r j) ω)
          atTop (𝓝 (post s ω)) := by
        have hpEq : post s ω = x + X.X s ω - rightLimit D s ω := by
          simp [post, pre, jump, riskProcess] <;> ring
        simpa only [hpEq, Function.comp_def] using hh
      have hlt := hr.eventually_lt tendsto_const_nhds hst
      exact hh'.congr' (hlt.mono (fun j hj => by
        simp [Y, ne_of_lt hj, post, pre, jump, riskProcess] <;> ring))
    obtain ⟨hpre,hpost⟩ := hActive ω s hspos hst
    have horder : post s ω ≤ pre s ω := by
      dsimp [post, jump]
      linarith [dividendStrategy_le_rightLimit D hD ω s]
    have hQ := avram_a07_local_C2_secant_endpoint_convergence v a b hv
      (fun j => Z j (i j) ω) (fun j => Y (r j) ω)
      (pre s ω) (post s ω) (fun j => hord j (i j) ω) horder
      (hBand (hInner hpre)) (hBand (hInner hpost)) hZlim hYlim
    have hE : Continuous E :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)
    have hh := (hE.continuousAt.tendsto.comp hr).mul hQ
    have heq : pre s ω - post s ω = jump s ω := by dsimp [post]; ring
    have hiff : pre s ω = post s ω ↔ jump s ω = 0 := by
      rw [← heq, sub_eq_zero]
    simpa [C, r, paid, toll, E, hs, hiff, heq] using hh
  have hfin : dividendMeasure D ω (Ioo (0 : ℝ) (ρ ω : ℝ)) < ⊤ :=
    (measure_mono Ioo_subset_Ioc_self).trans_lt
      (dividendMeasure_Ioc_lt_top D hD ω 0 (ρ ω : ℝ))
  have hconv := avram_a07_finite_measure_strict_grid_quadrature_convergence
    (dividendMeasure D ω) (ρ ω : ℝ) hfin G
    (fun j i k hik => NNReal.coe_le_coe.mpr (hgMono j ω hik))
    (fun j => by simp [G, hg0]) (fun j => by simp [G, hg1])
    (fun j i => C j i ω) (paid ω) B hBoundC hLocal
  exact hconv.congr (fun j => (hPayEq j ω).symm)
