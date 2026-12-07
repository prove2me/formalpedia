-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_uniform_escape
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T08:29:55.904647+00:00
-- url     : https://prove2.me/submissions/a7195a97-9690-42af-be1b-ca69da95a200

/-
O2 ASSEMBLY — Ch10 Build 7, leaf O2: final QT assembly for L2 uniform escape.
Target: `Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_uniform_escape`
(node 2a5c4235, Open). `theorem solution` (no namespace) below.

Proof architecture (falsify-verified in falsify_o2.py — Feller exact +
compound-Poisson Laplace-bound checks, all PASS):
  With `F t y = ∫⁻ m in Iic b, ofReal m.toReal ∂ transition Y t y` and
  `P t y = Y.law y {Y_t = 0}`:
  (A) `sizeBiasedTransition Y t y (Iic b) = F t y.toNNReal / y` for `0 < y`
      (`ENNReal.ofReal_div_of_pos` + `lintegral_const_mul`).
  (B) `F t y ≤ ofReal (exp (b-1)) * (1 - P t y)` — pointwise `m ≤ exp(b-1)`
      on `(0, b]` from `x * exp(-x) ≤ exp(-1)`, mass at `0` contributes `0`.
  (O1a) pairwise subadditivity `F t (x+y) ≤ F t x + F t y`
      (node 3731251e — cite only once live Proved).
  (O1b) `P t 1 ≤ P t y` for `0 < y ≤ 1` (node b7720c3d, live Proved).
  (4) `P t 1 → 1` (entrance-cumulant donor 324a266f, valid at `0 ≤ ρ`).
  With `ε t = ofReal (exp (b-1)) * (1 - P t 1) → 0`:
  `y ∈ [δ,1] ⟹ QT ≤ ε t / δ`, `y > 1 ⟹ QT ≤ 2 * ε t`
  (iterate (O1a) `n = ⌊y⌋₊` times, divide by `y`, use `n / y ≤ 1`,
  `(n+1) / y ≤ 2`); the `⨆` is squeezed to `0`.
  No affine extinction law is used; no `ρ = 0` Laplace feed exists or is used.
-/

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_ce.hex_45.Def_Kyprianou_Ch10_SizeBiasedTransition
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_32.hex_4a.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_at_infinity
import Theorems.hex_37.hex_31.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_truncated_first_moment_subadditive
import Theorems.hex_b7.hex_72.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_extinction_probability_monotone

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity inversePositiveMechanism)

/-- `ψ` grows to infinity when its derivative does: MVT on `[θ₀, θ]` with
`deriv F ξ ≥ 1` for `ξ ≥ θ₀`. (Draft analytic core, unverified until now.) -/
private theorem mechanism_grows_of_deriv_tendsto
    (T : Mechanism.Parameters)
    (hderiv : Tendsto (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ)) atTop atTop) :
    MechanismGrows T := by
  set F : ℝ → ℝ := fun r => Mechanism.psi T (Real.toNNReal r) with hF
  have hFcont : Continuous F :=
    (Grey.branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal
  have hev : ∀ᶠ θ : Time in atTop, (1 : ℝ) ≤ deriv F (θ : ℝ) :=
    hderiv.eventually_ge_atTop 1
  obtain ⟨θ₀, hθ₀⟩ := eventually_atTop.1 hev
  have hθ₀nn : Real.toNNReal (θ₀ : ℝ) = θ₀ := Real.toNNReal_coe
  have hbound : ∀ᶠ θ : Time in atTop,
      F (θ₀ : ℝ) + ((θ : ℝ) - (θ₀ : ℝ)) ≤ F (θ : ℝ) := by
    filter_upwards [eventually_ge_atTop θ₀] with θ hθ
    rcases eq_or_lt_of_le hθ with h | h
    · subst h; simp
    · have hθR : (θ₀ : ℝ) < (θ : ℝ) := by exact_mod_cast h
      obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope F hθR
        hFcont.continuousOn
        (fun ξ hξ => by
          have hd : DifferentiableAt ℝ F ξ := by
            by_contra hnd
            have h0 : deriv F ξ = 0 := deriv_zero_of_not_differentiableAt hnd
            have h1 : (1 : ℝ) ≤ deriv F ξ := by
              have hξ0 : (θ₀ : ℝ) ≤ ξ := le_of_lt hξ.1
              have := hθ₀ (Real.toNNReal ξ) (by
                show θ₀ ≤ Real.toNNReal ξ
                rw [← hθ₀nn]
                exact Real.toNNReal_mono hξ0)
              rwa [Real.coe_toNNReal ξ (le_trans (NNReal.coe_nonneg θ₀) hξ0)] at this
            rw [h0] at h1; norm_num at h1
          exact hd.differentiableWithinAt)
      have h1 : (1 : ℝ) ≤ deriv F ξ := by
        have hξ0 : (θ₀ : ℝ) ≤ ξ := le_of_lt hξ.1
        have h2 := hθ₀ (Real.toNNReal ξ) (by
          show θ₀ ≤ Real.toNNReal ξ
          rw [← hθ₀nn]
          exact Real.toNNReal_mono hξ0)
        rwa [Real.coe_toNNReal ξ (le_trans (NNReal.coe_nonneg θ₀) hξ0)] at h2
      have hpos : (0 : ℝ) < (θ : ℝ) - (θ₀ : ℝ) := sub_pos.mpr hθR
      rw [hξeq, le_div_iff₀ hpos] at h1
      linarith
  have hcoelim : Tendsto (fun θ : Time => (θ : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlin : Tendsto (fun θ : Time => F (θ₀ : ℝ) + ((θ : ℝ) - (θ₀ : ℝ)))
      atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [tendsto_atTop.1 hcoelim (N - F (θ₀ : ℝ) + (θ₀ : ℝ))] with θ hθ
    linarith [hθ]
  show Tendsto (fun θ : Time => Mechanism.psi T θ) atTop atTop
  have hψ : (fun θ : Time => Mechanism.psi T θ) = fun (θ : Time) => F (θ : ℝ) := by
    funext θ
    rw [hF]
    simp only [Real.toNNReal_coe]
  rw [hψ]
  exact tendsto_atTop_mono' atTop hbound hlin

/-- Part ii's tail hypothesis is exactly `GreyAtInfinity`: the integrands
agree pointwise (`ψ ≤ 0` is the complement of `0 < ψ`).
(Draft analytic core, unverified until now.) -/
private theorem grey_at_infinity_of_tail (T : Mechanism.Parameters)
    (htail : ∃ a : Time, 0 < a ∧
      (∫⁻ s in Set.Ici (a : ℝ),
        (if 0 < Mechanism.psi T (Real.toNNReal s) then
          ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
         else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) :
    GreyAtInfinity T := by
  obtain ⟨a, ha, hfin⟩ := htail
  show ∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      inversePositiveMechanism T (Real.toNNReal s) ∂ (volume : Measure ℝ)) < ⊤
  refine ⟨a, ha, ?_⟩
  have heq : (fun s : ℝ => inversePositiveMechanism T (Real.toNNReal s))
      = fun s => (if 0 < Mechanism.psi T (Real.toNNReal s) then
          ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
         else (⊤ : Mass)) := by
    funext s
    unfold inversePositiveMechanism
    by_cases h : Mechanism.psi T (Real.toNNReal s) ≤ 0
    · rw [if_pos h, if_neg (not_lt.mpr h)]
    · rw [if_neg h, if_pos (not_le.mp h)]
  rw [heq]
  exact hfin

/-- Extinction from mass `1` becomes certain: `P_1(Y_t = 0) → 1`.
This is the entrance-cumulant donor (valid at `0 ≤ ρ`) plus the
`𝓝Within 0 (Ioi 0)`-to-`𝓝 0` upgrade (the cumulant is nonnegative) and
`exp ∘ log`. (Draft analytic core, unverified until now.) -/
private theorem extinction_prob_one {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hY : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hg : MechanismGrows T) (hGrey : GreyAtInfinity T)
    (hρ : HasRightSlope (Mechanism.psi T) ((0 : ℝ) : EReal)) :
    Tendsto (fun t : Time => (Y.law 1 {ω | Y.process t ω = 0}).toReal)
      atTop (nhds 1) := by
  obtain ⟨hv, hp⟩ := Grey.population_entrance_cumulant_at_infinity Y T hM hCd hY
    hk hg hGrey 0 hρ (le_refl 0)
  -- The cumulant `v t = toNNReal (-log (p t).toReal)` is eventually `< ε`.
  have hsmall : ∀ ε : Time, 0 < ε → ∀ᶠ t in atTop,
      Real.toNNReal (-Real.log ((Y.law 1 {ω | Y.process t ω = 0}).toReal)) < ε := by
    intro ε hε
    exact hv.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))
  -- Hence `v t → 0` in `𝓝 0` (not just within `Ioi 0`).
  have hv0 : Tendsto
      (fun t : Time => Real.toNNReal (-Real.log
        ((Y.law 1 {ω | Y.process t ω = 0}).toReal))) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsmall (Real.toNNReal ε) (Real.toNNReal_pos.mpr hε)] with t ht
    rw [NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hcoe : ((Real.toNNReal ε : Time) : ℝ) = ε :=
      Real.coe_toNNReal ε (le_of_lt hε)
    have ht' : ((Real.toNNReal (-Real.log
        ((Y.law 1 {ω | Y.process t ω = 0}).toReal)) : Time) : ℝ)
        < ((Real.toNNReal ε : Time) : ℝ) := by exact_mod_cast ht
    rwa [hcoe] at ht'
  -- `(v t : ℝ) = -log (p t).toReal`, since `(p t).toReal ≤ 1`.
  have hcoe : ∀ t : Time,
      ((Real.toNNReal (-Real.log ((Y.law 1 {ω | Y.process t ω = 0}).toReal)) : Time) : ℝ)
        = -Real.log ((Y.law 1 {ω | Y.process t ω = 0}).toReal) := by
    intro t
    apply Real.coe_toNNReal
    have hple : (Y.law 1 {ω | Y.process t ω = 0}).toReal ≤ 1 := by
      haveI := Y.probability 1
      have h1 : Y.law 1 {ω | Y.process t ω = 0} ≤ 1 :=
        measure_mono (Set.subset_univ _) |>.trans_eq (measure_univ)
      exact ENNReal.toReal_mono ENNReal.one_ne_top h1
        |>.trans_eq ENNReal.toReal_one
    exact neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hple)
  have hlog : Tendsto
      (fun t : Time => -Real.log ((Y.law 1 {ω | Y.process t ω = 0}).toReal))
      atTop (nhds 0) := by
    have hcomp := (NNReal.continuous_coe.tendsto (0 : Time)).comp hv0
    simp only [NNReal.coe_zero, Function.comp_def] at hcomp
    exact hcomp.congr (fun t => hcoe t)
  have hlog' : Tendsto
      (fun t : Time => Real.log ((Y.law 1 {ω | Y.process t ω = 0}).toReal))
      atTop (nhds 0) := by
    simpa using hlog.neg
  have hexp := (Real.continuous_exp.tendsto (0 : ℝ)).comp hlog'
  simp only [Real.exp_zero, Function.comp_def] at hexp
  -- `(p t).toReal = exp (log (p t).toReal)` eventually, since `p t > 0`.
  have hpos : ∀ᶠ t in atTop, 0 < (Y.law 1 {ω | Y.process t ω = 0}).toReal := by
    filter_upwards [hp] with t ht
    have h1 : Y.law 1 {ω | Y.process t ω = 0} ≤ 1 := by
      haveI := Y.probability 1
      exact measure_mono (Set.subset_univ _) |>.trans_eq measure_univ
    exact ENNReal.toReal_pos_iff.mpr
      ⟨ht, lt_of_le_of_lt h1 (lt_top_iff_ne_top.mpr ENNReal.one_ne_top)⟩
  exact hexp.congr' (hpos.mono (fun t ht => Real.exp_log ht))

/-- `x * exp(-x) ≤ exp(-1)` for `x ≥ 0`: from `x ≤ exp (x - 1)`. -/
private theorem mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) :
    x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h1 : x ≤ Real.exp (x - 1) := by
    have h := Real.add_one_le_exp (x - 1)
    rwa [sub_add_cancel] at h
  calc x * Real.exp (-x)
      ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Step B: the truncated first moment is controlled by the survival
probability `1 - P t y`. Pointwise on `(0, b]`, `m ≤ exp (b - 1)`,
and the mass at `m = 0` contributes `0` to the integral. -/
private theorem truncated_first_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (b : Time) (y : Time) :
    (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal ∂ transition Y t y)
      ≤ ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
          * (1 - Y.law y {ω | Y.process t ω = 0}) := by
  classical
  set C : Mass := ENNReal.ofReal (Real.exp ((b : ℝ) - 1)) with hC
  set μ : Measure Mass := transition Y t y with hμ
  haveI : IsProbabilityMeasure μ := ⟨by
    haveI := Y.probability y
    rw [hμ]
    show (Y.law y).map (Y.process t) univ = 1
    rw [Measure.map_apply (Y.measurable_coordinate t) MeasurableSet.univ]
    simp⟩
  have hbtop : (b : Mass) ≠ ⊤ := ENNReal.coe_ne_top
  have hpoint : ∀ m : Mass, m ∈ Set.Iic (b : Mass) →
      ENNReal.ofReal m.toReal ≤ Set.indicator ({0} : Set Mass)ᶜ (fun _ => C) m := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hmne : m ≠ ⊤ := ne_top_of_le_ne_top hbtop (Set.mem_Iic.mp hm)
      have hmem : m ∈ ({0} : Set Mass)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact hm0
      rw [Set.indicator_of_mem hmem, hC]
      apply ENNReal.ofReal_le_ofReal
      have hle : m.toReal ≤ (b : ℝ) := by
        have h := ENNReal.toReal_mono hbtop (Set.mem_Iic.mp hm)
        rwa [ENNReal.coe_toReal] at h
      have hfact : m.toReal
          = (m.toReal * Real.exp (-m.toReal)) * Real.exp m.toReal := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      calc m.toReal
          = (m.toReal * Real.exp (-m.toReal)) * Real.exp m.toReal := hfact
        _ ≤ Real.exp (-1) * Real.exp (b : ℝ) :=
            mul_le_mul (mul_exp_neg_le m.toReal ENNReal.toReal_nonneg)
              (Real.exp_le_exp.mpr hle) (Real.exp_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp ((b : ℝ) - 1) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hg : Measurable (Set.indicator ({0} : Set Mass)ᶜ (fun _ => C)) :=
    measurable_const.indicator (measurableSet_singleton (0 : Mass)).compl
  have hP : μ {0} = Y.law y {ω | Y.process t ω = 0} := by
    rw [hμ]
    show (Y.law y).map (Y.process t) {0} = _
    rw [Measure.map_apply (Y.measurable_coordinate t)
      (measurableSet_singleton (0 : Mass))]
    congr 1
  calc (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal ∂ μ)
      ≤ ∫⁻ m in Set.Iic (b : Mass), Set.indicator ({0} : Set Mass)ᶜ (fun _ => C) m ∂ μ :=
        MeasureTheory.setLIntegral_mono hg hpoint
    _ = C * μ (Set.Iic (b : Mass) ∩ {0}ᶜ) := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Iic,
          Set.indicator_indicator, MeasureTheory.lintegral_indicator
          (measurableSet_Iic.inter (measurableSet_singleton (0 : Mass)).compl),
          MeasureTheory.setLIntegral_const]
    _ ≤ C * μ {0}ᶜ :=
        mul_le_mul_of_nonneg_left
          (measure_mono Set.inter_subset_right :
            μ (Set.Iic (b : Mass) ∩ ({0} : Set Mass)ᶜ) ≤ μ ({0} : Set Mass)ᶜ)
          zero_le
    _ = C * (1 - μ {0}) := by
        have hne : μ {0} ≠ ⊤ := by
          apply ne_top_of_le_ne_top ENNReal.one_ne_top
          have h : μ {0} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          rwa [measure_univ] at h
        rw [measure_compl (measurableSet_singleton (0 : Mass)) hne, measure_univ]
    _ = C * (1 - Y.law y {ω | Y.process t ω = 0}) := by
        rw [hP]

/-- Step B + O1b: the truncated first moment at any `0 < y ≤ 1` is bounded
by the vanishing scale `ε t = ofReal (exp (b-1)) * (1 - P t 1)`. -/
private theorem truncated_first_moment_le_epsilon {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (b : Time) (hB : HasBranching Y)
    (y : Time) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal ∂ transition Y t y)
      ≤ ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
          * (1 - Y.law 1 {ω | Y.process t ω = 0}) := by
  have h1 := truncated_first_moment_le Y t b y
  have h2 := Kyprianou.Ch10.Draft.exercise_10_3_ii_extinction_probability_monotone
    Ω inferInstance Y hB t y hy0 hy1
  calc (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal ∂ transition Y t y)
      ≤ ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
          * (1 - Y.law y {ω | Y.process t ω = 0}) := h1
    _ ≤ ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
          * (1 - Y.law 1 {ω | Y.process t ω = 0}) :=
        mul_le_mul_of_nonneg_left (tsub_le_tsub_left h2.2 _) zero_le

/-- Step A: the size-biased kernel at finite `0 < y` is the truncated first
moment divided by `y`. -/
private theorem sizeBiased_eq_div {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (b : Time) (y : Mass)
    (hy0 : y ≠ 0) (hyt : y ≠ ⊤) :
    sizeBiasedTransition Y t y (Set.Iic (b : Mass))
      = (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
          ∂ transition Y t y.toNNReal) / y := by
  have hypos : 0 < y.toReal := ENNReal.toReal_pos hy0 hyt
  have hdiv : ∀ m : Mass, ENNReal.ofReal (m.toReal / y.toReal)
      = ENNReal.ofReal m.toReal / ENNReal.ofReal y.toReal :=
    fun m => ENNReal.ofReal_div_of_pos hypos
  have hext : extendedTransition Y t y = transition Y t y.toNNReal := by
    show (if y = ⊤ then Measure.dirac (⊤ : Mass)
      else transition Y t y.toNNReal) = transition Y t y.toNNReal
    rw [if_neg hyt]
  have hf : Measurable (fun m : Mass => ENNReal.ofReal m.toReal) :=
    ENNReal.measurable_ofReal.comp ENNReal.measurable_toReal
  have hcm : ∀ c : Mass,
      (∫⁻ m in Set.Iic (b : Mass), c * ENNReal.ofReal m.toReal
          ∂ transition Y t y.toNNReal)
        = c * ∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
            ∂ transition Y t y.toNNReal := by
    intro c
    rw [← MeasureTheory.lintegral_indicator measurableSet_Iic]
    have hset : (Set.Iic (b : Mass)).indicator
        (fun m : Mass => c * ENNReal.ofReal m.toReal)
          = fun m => c * (Set.Iic (b : Mass)).indicator
              (fun m : Mass => ENNReal.ofReal m.toReal) m := by
      funext m
      by_cases hm : m ∈ Set.Iic (b : Mass)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    rw [hset, MeasureTheory.lintegral_const_mul _ (hf.indicator measurableSet_Iic),
      MeasureTheory.lintegral_indicator measurableSet_Iic]
  unfold sizeBiasedTransition
  rw [if_neg hy0, if_neg hyt, hext]
  have hdiv2 : ∀ m : Mass, ENNReal.ofReal m.toReal / ENNReal.ofReal y.toReal
      = (ENNReal.ofReal y.toReal)⁻¹ * ENNReal.ofReal m.toReal := by
    intro m
    rw [div_eq_mul_inv, mul_comm]
  simp only [hdiv, hdiv2]
  rw [hcm, ENNReal.ofReal_toReal hyt, div_eq_mul_inv]
  exact mul_comm _ _

/-- Iterating the O1a subadditivity `n` times. -/
private theorem truncated_first_moment_nfold {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (b : Mass) (hB : HasBranching Y)
    (n : ℕ) (z : Time) :
    (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t ((n : Time) + z))
      ≤ (n : Mass) * (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal
            ∂ transition Y t 1)
          + (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t z) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hcast : ((n + 1 : ℕ) : Time) = (n : Time) + 1 := by push_cast; ring
      have hrew : ((n + 1 : ℕ) : Time) + z = ((n : Time) + z) + 1 := by
        rw [hcast]; ring
      have hstep : (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal
              ∂ transition Y t (((n + 1 : ℕ) : Time) + z))
          ≤ (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal
              ∂ transition Y t ((n : Time) + z))
            + (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t 1) := by
        rw [hrew]
        exact Kyprianou.Ch10.Draft.exercise_10_3_ii_truncated_first_moment_subadditive
          Ω inferInstance Y t b ((n : Time) + z) 1 hB
      calc (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal
              ∂ transition Y t (((n + 1 : ℕ) : Time) + z))
          ≤ (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal
              ∂ transition Y t ((n : Time) + z))
            + (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t 1) := hstep
        _ ≤ ((n : Mass) * (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal
              ∂ transition Y t 1)
            + (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t z))
            + (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t 1) :=
          add_le_add ih (le_refl _)
        _ = ((n + 1 : ℕ) : Mass) * (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal
              ∂ transition Y t 1)
            + (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t z) := by
          push_cast
          ring

/-- L2: uniform escape of the size-biased transitions from compacts. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (rho = 0 →
    ∀ (b δ : Time), 0 < δ →
      Tendsto (fun t : Time =>
        ⨆ (y : Mass) (_ : (δ : Mass) ≤ y) (_ : y ≠ ⊤),
          sizeBiasedTransition Y t y (Set.Iic (b : Mass)))
        atTop (nhds 0)) := by
  intro Ω m Y T rho hB hM hCd hCons hY hρ hnn hk hderiv htail hrho b δ hδ
  subst hrho
  have hg : MechanismGrows T := mechanism_grows_of_deriv_tendsto T hderiv
  have hGrey : GreyAtInfinity T := grey_at_infinity_of_tail T htail
  have hP1 := extinction_prob_one Y T hM hCd hY hk hg hGrey hρ
  -- `P t y ≤ 1` for every `t` and `y`.
  have hPle1 : ∀ (t y : Time),
      Y.law y {ω | Y.process t ω = 0} ≤ 1 := by
    intro t y
    haveI := Y.probability y
    have h : Y.law y {ω | Y.process t ω = 0} ≤ Y.law y Set.univ :=
      measure_mono (Set.subset_univ _)
    rwa [measure_univ] at h
  -- The vanishing scale `ε t = ofReal (exp (b-1)) * (1 - P t 1) → 0`.
  -- (ENNReal has no `ContinuousMul`, so the tendstos go through
  -- `ENNReal.tendsto_ofReal` from the real-valued scale.)
  have h1m : Tendsto (fun t : Time =>
      1 - (Y.law 1 {ω | Y.process t ω = 0}).toReal) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hP1
    simpa using h
  have hreal : Tendsto (fun t : Time =>
      Real.exp ((b : ℝ) - 1)
        * (1 - (Y.law 1 {ω | Y.process t ω = 0}).toReal)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := Real.exp ((b : ℝ) - 1))).mul h1m
    simpa using h
  have heq : ∀ t : Time, ENNReal.ofReal
      (1 - (Y.law 1 {ω | Y.process t ω = 0}).toReal)
        = 1 - Y.law 1 {ω | Y.process t ω = 0} := by
    intro t
    have hle := hPle1 t 1
    have hsub : (1 - Y.law 1 {ω | Y.process t ω = 0}).toReal
        = 1 - (Y.law 1 {ω | Y.process t ω = 0}).toReal := by
      rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [← hsub]
    exact ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hε : Tendsto
      (fun t : Time => ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
        * (1 - Y.law 1 {ω | Y.process t ω = 0})) atTop (nhds 0) := by
    have h := ENNReal.tendsto_ofReal hreal
    simp only [ENNReal.ofReal_zero] at h
    refine h.congr (fun t => ?_)
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), heq t]
  -- `ε t / δ → 0` and `2 * ε t → 0`.
  have hεδ : Tendsto (fun t : Time =>
      (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
        * (1 - Y.law 1 {ω | Y.process t ω = 0})) / (δ : Mass))
      atTop (nhds 0) := by
    have hrealδ : Tendsto (fun t : Time =>
        (Real.exp ((b : ℝ) - 1)
          * (1 - (Y.law 1 {ω | Y.process t ω = 0}).toReal)) / (δ : ℝ))
        atTop (nhds 0) := by
      have h := hreal.div_const (δ : ℝ)
      simpa using h
    have h := ENNReal.tendsto_ofReal hrealδ
    simp only [ENNReal.ofReal_zero] at h
    refine h.congr (fun t => ?_)
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hδ : (0 : ℝ) < (δ : ℝ)),
      ENNReal.ofReal_mul (Real.exp_nonneg _), heq t, ENNReal.ofReal_coe_nnreal]
  have h2ε : Tendsto (fun t : Time =>
      2 * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
        * (1 - Y.law 1 {ω | Y.process t ω = 0}))) atTop (nhds 0) := by
    have hreal2 : Tendsto (fun t : Time =>
        2 * (Real.exp ((b : ℝ) - 1)
          * (1 - (Y.law 1 {ω | Y.process t ω = 0}).toReal))) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hreal
      simpa using h
    have h := ENNReal.tendsto_ofReal hreal2
    simp only [ENNReal.ofReal_zero] at h
    refine h.congr (fun t => ?_)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_ofNat, heq t]
  -- The per-`t` sup bound: every `QT t y` is below `max (ε t / δ) (2 * ε t)`.
  have hsup : ∀ t : Time,
      (⨆ (y : Mass) (_ : (δ : Mass) ≤ y) (_ : y ≠ ⊤),
        sizeBiasedTransition Y t y (Set.Iic (b : Mass)))
      ≤ max ((ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
          * (1 - Y.law 1 {ω | Y.process t ω = 0})) / (δ : Mass))
        (2 * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
          * (1 - Y.law 1 {ω | Y.process t ω = 0}))) := by
    intro t
    apply iSup_le; intro y
    apply iSup_le; intro hyδ
    apply iSup_le; intro hyne
    have hδpos : (0 : Mass) < (δ : Mass) := by exact_mod_cast hδ
    by_cases hy1 : y ≤ 1
    · -- Regime `[δ, 1]`: `QT = F / y ≤ ε t / y ≤ ε t / δ`.
      have hy0 : y ≠ 0 := fun h0 => (not_le_of_gt hδpos) (h0 ▸ hyδ)
      have hyn : y.toNNReal ≤ 1 := by
        have h : ((y.toNNReal : Time) : Mass) ≤ (1 : Mass) := by
          rw [ENNReal.coe_toNNReal hyne]
          exact hy1
        exact_mod_cast h
      have hypos : 0 < y.toNNReal := by
        have h : (0 : Mass) < ((y.toNNReal : Time) : Mass) := by
          rw [ENNReal.coe_toNNReal hyne]
          exact lt_of_lt_of_le hδpos hyδ
        exact_mod_cast h
      have hF := truncated_first_moment_le_epsilon Y t b hB y.toNNReal hypos hyn
      calc sizeBiasedTransition Y t y (Set.Iic (b : Mass))
          = (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
              ∂ transition Y t y.toNNReal) / y :=
            sizeBiased_eq_div Y t b y hy0 hyne
        _ ≤ (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
              * (1 - Y.law 1 {ω | Y.process t ω = 0})) / y :=
            ENNReal.div_le_div_right hF y
        _ ≤ (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
              * (1 - Y.law 1 {ω | Y.process t ω = 0})) / (δ : Mass) :=
            ENNReal.div_le_div_left hyδ _
        _ ≤ max _ _ := le_max_left _ _
    · -- Regime `(1, ∞)`: iterate the O1a subadditivity `n = ⌊y⌋₊` times.
      push_neg at hy1
      have hy0 : y ≠ 0 := ne_of_gt (zero_lt_one.trans hy1)
      set n : ℕ := ⌊y.toReal⌋₊ with hn
      set z : Time := y.toNNReal - (n : Time) with hz
      have hynR : (n : ℝ) ≤ y.toReal := Nat.floor_le ENNReal.toReal_nonneg
      have hynR2 : y.toReal < (n : ℝ) + 1 := Nat.lt_floor_add_one y.toReal
      have hn1 : 1 ≤ n := by
        rw [hn, Nat.one_le_floor_iff]
        have hle : (1 : Mass) ≤ y := le_of_lt hy1
        have h := ENNReal.toReal_mono hyne hle
        rwa [ENNReal.toReal_one] at h
      have hnle : (n : Time) ≤ y.toNNReal := by
        have h : ((n : Time) : ℝ) ≤ (y.toNNReal : ℝ) := by
          simp only [NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal]
          exact hynR
        exact_mod_cast h
      have hzn : (n : Time) + z = y.toNNReal := by
        rw [hz]
        exact add_tsub_cancel_of_le hnle
      have hlt : y.toNNReal < 1 + (n : Time) := by
        have h : (y.toNNReal : ℝ) < ((1 + (n : Time) : Time) : ℝ) := by
          simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast,
            ENNReal.coe_toNNReal_eq_toReal]
          linarith [hynR2]
        exact_mod_cast h
      have hz1 : z < 1 := by
        rw [hz]
        exact (tsub_lt_iff_right hnle).mpr hlt
      have hz0 : 0 ≤ z := zero_le
      by_cases hzpos : 0 < z
      · -- `z > 0`: `F ≤ n * ε t + ε t = (n+1) * ε t`, `(n+1) / y ≤ 2`.
        have hFz := truncated_first_moment_le_epsilon Y t b hB z hzpos (le_of_lt hz1)
        have hF1 := truncated_first_moment_le Y t b 1
        have hF : (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
              ∂ transition Y t y.toNNReal)
            ≤ ((n : Mass) + 1) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
              * (1 - Y.law 1 {ω | Y.process t ω = 0})) := by
          have h3 := truncated_first_moment_nfold Y t (b : Mass) hB n z
          rw [hzn] at h3
          calc (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
                  ∂ transition Y t y.toNNReal)
              ≤ (n : Mass) * (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
                    ∂ transition Y t 1)
                  + (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
                      ∂ transition Y t z) := h3
            _ ≤ (n : Mass) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0}))
                  + (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0})) :=
                add_le_add (mul_le_mul_of_nonneg_left hF1 zero_le) hFz
            _ = ((n : Mass) + 1) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0})) := by
                rw [add_mul, one_mul]
        calc sizeBiasedTransition Y t y (Set.Iic (b : Mass))
            = (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
                ∂ transition Y t y.toNNReal) / y :=
              sizeBiased_eq_div Y t b y hy0 hyne
          _ ≤ (((n : Mass) + 1) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                * (1 - Y.law 1 {ω | Y.process t ω = 0}))) / y :=
              ENNReal.div_le_div_right hF y
          _ ≤ 2 * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                * (1 - Y.law 1 {ω | Y.process t ω = 0})) := by
              rw [ENNReal.div_le_iff hy0 hyne]
              have hny : ((n : Mass) + 1) ≤ 2 * y := by
                have hn_le : (n : Mass) ≤ y := by
                  have h := ENNReal.ofReal_le_ofReal hynR
                  rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hyne] at h
                have h1_le : (1 : Mass) ≤ y := le_of_lt hy1
                calc (n : Mass) + 1 ≤ y + y := add_le_add hn_le h1_le
                  _ = 2 * y := (two_mul y).symm
              calc ((n : Mass) + 1) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0}))
                  ≤ (2 * y) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0})) :=
                    mul_le_mul_of_nonneg_right hny zero_le
                _ = (2 * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0}))) * y := by ring
          _ ≤ max _ _ := le_max_right _ _
      · -- `z = 0`: `y.toNNReal = n`, so `F ≤ n * ε t` and `n / y ≤ 1`.
        have hz00 : z = 0 := le_antisymm (le_of_not_gt hzpos) hz0
        have hyeq : y.toNNReal = (n : Time) := by
          rw [← hzn, hz00]
          simp
        have hgt : (1 : Time) < (n : Time) := by
          rw [← hyeq]
          have h : ((1 : Time) : Mass) < ((y.toNNReal : Time) : Mass) := by
            rw [ENNReal.coe_toNNReal hyne]
            exact hy1
          exact_mod_cast h
        have hn2 : 2 ≤ n := by
          have hRn : (1 : ℝ) < (n : ℝ) := by
            have h : ((1 : Time) : ℝ) < ((n : Time) : ℝ) := by exact_mod_cast hgt
            simpa using h
          have h1n : 1 < n := by exact_mod_cast hRn
          omega
        have hcast : ((n - 1 : ℕ) : Time) + 1 = (n : Time) := by
          have hN : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
          calc ((n - 1 : ℕ) : Time) + 1 = ((n - 1 + 1 : ℕ) : Time) := by
                push_cast; ring
            _ = (n : Time) := by rw [hN]
        have hF : (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
              ∂ transition Y t y.toNNReal)
            ≤ (n : Mass) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
              * (1 - Y.law 1 {ω | Y.process t ω = 0})) := by
          have h3 := truncated_first_moment_nfold Y t (b : Mass) hB (n - 1) 1
          rw [hcast, ← hyeq] at h3
          have hF1 := truncated_first_moment_le Y t b 1
          calc (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
                  ∂ transition Y t y.toNNReal)
              ≤ ((n - 1 : ℕ) : Mass) * (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
                    ∂ transition Y t 1)
                  + (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
                      ∂ transition Y t 1) := h3
            _ ≤ ((n - 1 : ℕ) : Mass) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0}))
                  + (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0})) :=
                add_le_add (mul_le_mul_of_nonneg_left hF1 zero_le) hF1
            _ = (n : Mass) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0})) := by
                have hcast2 : ((n - 1 : ℕ) : Mass) + 1 = (n : Mass) := by
                  have hN : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
                  calc ((n - 1 : ℕ) : Mass) + 1 = ((n - 1 + 1 : ℕ) : Mass) := by
                        push_cast; ring
                    _ = (n : Mass) := by rw [hN]
                rw [← hcast2, add_mul, one_mul]
        calc sizeBiasedTransition Y t y (Set.Iic (b : Mass))
            = (∫⁻ m in Set.Iic (b : Mass), ENNReal.ofReal m.toReal
                ∂ transition Y t y.toNNReal) / y :=
              sizeBiased_eq_div Y t b y hy0 hyne
          _ ≤ ((n : Mass) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                * (1 - Y.law 1 {ω | Y.process t ω = 0}))) / y :=
              ENNReal.div_le_div_right hF y
          _ ≤ 2 * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                * (1 - Y.law 1 {ω | Y.process t ω = 0})) := by
              have hn_le : (n : Mass) ≤ y := by
                have h := ENNReal.ofReal_le_ofReal hynR
                rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hyne] at h
              have h1 : ((n : Mass) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0}))) / y
                  ≤ (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                    * (1 - Y.law 1 {ω | Y.process t ω = 0})) := by
                rw [ENNReal.div_le_iff hy0 hyne]
                calc (n : Mass) * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                      * (1 - Y.law 1 {ω | Y.process t ω = 0}))
                    ≤ (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                      * (1 - Y.law 1 {ω | Y.process t ω = 0})) * (n : Mass) := by
                      rw [mul_comm]
                  _ ≤ (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                      * (1 - Y.law 1 {ω | Y.process t ω = 0})) * y :=
                      mul_le_mul_of_nonneg_left hn_le zero_le
              exact h1.trans (by
                calc (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                      * (1 - Y.law 1 {ω | Y.process t ω = 0}))
                    = 1 * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                      * (1 - Y.law 1 {ω | Y.process t ω = 0})) := (one_mul _).symm
                  _ ≤ 2 * (ENNReal.ofReal (Real.exp ((b : ℝ) - 1))
                      * (1 - Y.law 1 {ω | Y.process t ω = 0})) :=
                      mul_le_mul_of_nonneg_right (by norm_num) zero_le)
          _ ≤ max _ _ := le_max_right _ _
  -- Squeeze the `⨆` to `0` by `tendsto_order`.
  rw [tendsto_order]
  refine ⟨fun a ha => (not_lt_of_ge zero_le ha).elim, fun c hc => ?_⟩
  filter_upwards [hεδ.eventually (Iio_mem_nhds hc), h2ε.eventually (Iio_mem_nhds hc)]
    with t h1 h2
  exact lt_of_le_of_lt (hsup t) (max_lt h1 h2)
