-- Prove2me | solution 2 for Kyprianou.Ch02.compensatedSmallJumpStrongAdaptedL2MartingaleV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:29:09.415687+00:00
-- url     : https://prove2.me/submissions/8c6c688c-d0ad-437d-aeaf-940d47fd59ae

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch02.compensatedSmallJumpStrongAdaptedL2MartingaleV1
-- Original proof   : submission 03f43655-3d91-44af-8efb-632651a01e9d by pageman (2026-12-10T20:06:37.538388+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of pageman.
--

-- ROUND 49: the L2 front of the Kyprianou (2006) Chapter 10 campaign.
-- Target: the L2 front, card proved in this round (id recorded in out/round49/).
--
-- THE WORMHOLE.  The whole card reduces to ONE interface: the SECOND MOMENT OF A
-- COMPENSATED BAND,
--     int w, (band eps t w)^2 dP  <=  t * int x in {x | eps <= |x| && |x| < 1}, x^2 dnu,
-- whose right-hand side is UNIFORM IN eps (bounded by t * int_{|x| < 1} x^2 dnu < infty).
-- Applied to the SHELL {x | eps m <= |x| && |x| < eps n} this yields a Cauchy estimate for
-- the band family; Fatou turns it into the L2 bound of the uniform limit M, and the
-- martingale property follows by passing the set-integral identity of the bands through
-- the L1 limit.
--
-- WHAT DOES NOT TRANSPLANT: nothing is imported from the canonical limit proof; only its
-- analytic core (the compensated-band second-moment lemma) is reused.

import Mathlib
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_c9.hex_7d.Thm_Kyprianou_compensatedGeneralRegionMartingaleCh02V3_clean
import Theorems.hex_b7.hex_7f.Thm_Kyprianou_Ch02_prmSimpleMarkRawCampbellSecondMomentV1
import Theorems.hex_0d.hex_5b.Thm_Kyprianou_Ch02_prmMarkedIntegralMeasurableAmbientV1
import Theorems.hex_10.hex_8b.Thm_Kyprianou_Ch02_completedPoissonFiltrationExistsGeneralV1
import Theorems.hex_07.hex_e8.Thm_Kyprianou_Ch02_compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1_clean
import Theorems.hex_f4.hex_49.Thm_Kyprianou_Ch02_cadlagOfSmallJumpUniformApproxV1
import Theorems.hex_38.hex_df.Thm_Kyprianou_finiteRegionPoissonIntegralCh02V3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

noncomputable section

namespace CompensatedSmallJumpLimitHelpers

/-! ### Section 1: Poisson first moment and reference intensity on `(0, t] × A` -/

private lemma referenceIntensity_Ioc_prod (ν : Measure ℝ) [SigmaFinite ν]
    (t : ℝ≥0) {A : Set ℝ} :
    LevyStochCalc.Poisson.referenceIntensity ν (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A) =
      ENNReal.ofReal (t : ℝ) * ν A := by
  unfold LevyStochCalc.Poisson.referenceIntensity
  rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc]
  have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Ici (0 : ℝ) = Set.Ioc (0 : ℝ) (t : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx => le_of_lt hx.1
  rw [hsub, Real.volume_Ioc, sub_zero]

private lemma referenceIntensity_Ioc_prod_ne_top (ν : Measure ℝ) [SigmaFinite ν]
    (t : ℝ≥0) {A : Set ℝ} (hAfin : ν A < ⊤) :
    LevyStochCalc.Poisson.referenceIntensity ν (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A) ≠ ⊤ := by
  rw [referenceIntensity_Ioc_prod ν t]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin.ne

private lemma hasSum_poisson_first (μ : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)) (μ : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
    mul_zero, sub_zero]
  have hterm : (fun n : ℕ =>
      Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => (Real.exp (-(μ : ℝ)) * (μ : ℝ)) * ((μ : ℝ) ^ n / (n.factorial : ℝ)) := by
    funext n
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hterm]
  have hexp : HasSum (fun n : ℕ => (μ : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp (μ : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (μ : ℝ)
  have h := hexp.mul_left (Real.exp (-(μ : ℝ)) * (μ : ℝ))
  have hval : Real.exp (-(μ : ℝ)) * (μ : ℝ) * Real.exp (μ : ℝ) = (μ : ℝ) := by
    calc Real.exp (-(μ : ℝ)) * (μ : ℝ) * Real.exp (μ : ℝ)
        = (μ : ℝ) * (Real.exp (-(μ : ℝ)) * Real.exp (μ : ℝ)) := by ring
      _ = (μ : ℝ) * Real.exp (-(μ : ℝ) + (μ : ℝ)) := by rw [← Real.exp_add]
      _ = (μ : ℝ) := by simp
  rwa [hval] at h

private lemma prm_count_int_and_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) (hAfin : ν A < ⊤) :
    Integrable (fun ω => (N.N ω (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A)).toReal) P ∧
      ∫ ω, (N.N ω (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A)).toReal ∂P = (t : ℝ) * (ν A).toReal := by
  let S := Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ A
  have hS : MeasurableSet S := measurableSet_Ioc.prod hA
  have hSfin : LevyStochCalc.Poisson.referenceIntensity ν S ≠ ⊤ :=
    referenceIntensity_Ioc_prod_ne_top ν t hAfin
  let μ : ℝ≥0 := (LevyStochCalc.Poisson.referenceIntensity ν S).toNNReal
  have hμ_eq : (μ : ℝ) = (t : ℝ) * (ν A).toReal := by
    have h1 : (μ : ℝ) = (LevyStochCalc.Poisson.referenceIntensity ν S).toReal := rfl
    rw [h1, referenceIntensity_Ioc_prod ν t, ENNReal.toReal_mul, ENNReal.toReal_ofReal t.coe_nonneg]
  have hN_meas : Measurable (fun ω => N.N ω S) := N.measurable_eval hS
  have hcast_meas : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  have hlaw : P.map (fun ω => N.N ω S) =
      (ProbabilityTheory.poissonMeasure μ).map (fun n : ℕ => (n : ℝ≥0∞)) :=
    N.poisson_law hS hSfin
  have htoReal_meas : Measurable (fun r : ℝ≥0∞ => r.toReal) := ENNReal.measurable_toReal
  have hpois_int : Integrable (fun n : ℕ => (n : ℝ)) (ProbabilityTheory.poissonMeasure μ) := by
    rw [ProbabilityTheory.integrable_poissonMeasure_iff]
    exact (hasSum_poisson_first μ).summable.congr fun n => by rw [Real.norm_eq_abs, Nat.abs_cast]
  have hpois_mean : ∫ n : ℕ, (n : ℝ) ∂(ProbabilityTheory.poissonMeasure μ) = (μ : ℝ) := by
    rw [ProbabilityTheory.integral_poissonMeasure]
    simpa only [smul_eq_mul] using (hasSum_poisson_first μ).tsum_eq
  have hint : Integrable (fun ω => (N.N ω S).toReal) P := by
    change Integrable ((fun r : ℝ≥0∞ => r.toReal) ∘ fun ω => N.N ω S) P
    rw [← integrable_map_measure htoReal_meas.aestronglyMeasurable hN_meas.aemeasurable, hlaw,
      integrable_map_measure htoReal_meas.aestronglyMeasurable hcast_meas.aemeasurable]
    simpa only [Function.comp_def, ENNReal.toReal_natCast] using hpois_int
  have hmean : ∫ ω, (N.N ω S).toReal ∂P = (t : ℝ) * (ν A).toReal := by
    have h1 : ∫ ω, (N.N ω S).toReal ∂P = ∫ r, r.toReal ∂(P.map (fun ω => N.N ω S)) :=
      (integral_map hN_meas.aemeasurable htoReal_meas.aestronglyMeasurable).symm
    have h2 : ∫ r, r.toReal ∂((ProbabilityTheory.poissonMeasure μ).map (fun n : ℕ => (n : ℝ≥0∞))) =
        ∫ n : ℕ, ((n : ℝ≥0∞).toReal) ∂(ProbabilityTheory.poissonMeasure μ) :=
      integral_map hcast_meas.aemeasurable htoReal_meas.aestronglyMeasurable
    rw [h1, hlaw, h2]
    simp only [ENNReal.toReal_natCast, hpois_mean, hμ_eq]
  exact ⟨hint, hmean⟩

/-! ### Section 2: Lévy measure band properties and deterministic fast-decay sequence `ε` -/

private lemma band_measurableSet (a b : ℝ) :
    MeasurableSet {x : ℝ | a ≤ |x| ∧ |x| < b} :=
  continuous_abs.measurable (measurableSet_Ico : MeasurableSet (Set.Ico a b))

private lemma band_measure_lt_top {ν : Measure ℝ} (hν : ProbabilityTheory.IsLevyMeasure ν)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ν {x : ℝ | a ≤ |x| ∧ |x| < b} < ⊤ :=
  lt_of_le_of_lt (measure_mono fun _ hx => hx.1) (hν.measure_setOf_abs_ge_lt_top ha)

private lemma band_integrable_and_memLp {ν : Measure ℝ} (hν : ProbabilityTheory.IsLevyMeasure ν)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) :
    Integrable (fun x : ℝ => x) (ν.restrict {x : ℝ | a ≤ |x| ∧ |x| < b}) ∧
      MemLp (fun x : ℝ => x) 2 (ν.restrict {x : ℝ | a ≤ |x| ∧ |x| < b}) := by
  let A := {x : ℝ | a ≤ |x| ∧ |x| < b}
  have hA : MeasurableSet A := band_measurableSet a b
  have hAfin : ν A < ⊤ := band_measure_lt_top hν ha b
  haveI : IsFiniteMeasure (ν.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  have hbd : ∀ᵐ x ∂(ν.restrict A), ‖x‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Real.norm_eq_abs]
    exact hx.2.le.trans hb
  refine ⟨Integrable.mono' (integrable_const 1) measurable_id.aestronglyMeasurable hbd,
    MemLp.of_bound measurable_id.aestronglyMeasurable 1 hbd⟩

private lemma levy_sq_integrable_unit {ν : Measure ℝ} (hν : ProbabilityTheory.IsLevyMeasure ν) :
    Integrable (fun x : ℝ => x ^ 2) (ν.restrict {x : ℝ | |x| < 1}) := by
  let U := {x : ℝ | |x| < 1}
  have hU : MeasurableSet U := continuous_abs.measurable measurableSet_Iio
  refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hle : ∀ᵐ x ∂(ν.restrict U), ‖x ^ 2‖ₑ ≤ ENNReal.ofReal (min 1 (x ^ 2)) := by
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.enorm_of_nonneg (sq_nonneg x)]
    have hxsq : x ^ 2 ≤ 1 := by
      have h1 : |x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx.le 2
      simpa [sq_abs] using h1
    rw [min_eq_right hxsq]
  calc
    ∫⁻ x in U, ‖x ^ 2‖ₑ ∂ν ≤ ∫⁻ x in U, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν :=
      lintegral_mono_ae hle
    _ ≤ ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν := setLIntegral_le_lintegral _ _
    _ < ⊤ := hν.2

private lemma exists_small_jump_seq {ν : Measure ℝ} (hν : ProbabilityTheory.IsLevyMeasure ν) :
    ∃ ε : ℕ → ℝ,
      StrictAnti ε ∧
      (∀ n, 0 < ε n ∧ ε n < 1) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ n, ∫ x in {x : ℝ | 0 < |x| ∧ |x| < ε n}, x ^ 2 ∂ν ≤ 1 / (16 : ℝ) ^ n) := by
  let U := {x : ℝ | |x| < 1}
  have hU : MeasurableSet U := continuous_abs.measurable measurableSet_Iio
  have hsq_int : Integrable (fun x : ℝ => x ^ 2) (ν.restrict U) := levy_sq_integrable_unit hν
  -- Show `∫_{|x| < 1/(k+2)} x^2 dν → 0` as `k → ∞`
  have htail_zero : ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
      ∃ e : ℝ, 0 < e ∧ e < r ∧ e < 1 ∧
        ∫ x in {x : ℝ | 0 < |x| ∧ |x| < e}, x ^ 2 ∂ν ≤ δ := by
    intro δ hδ r hr
    let S : ℕ → Set ℝ := fun k => {x : ℝ | 0 < |x| ∧ |x| < 1 / ((k : ℝ) + 2)}
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k =>
      continuous_abs.measurable (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) _))
    have hS_sub : ∀ k, S k ⊆ U := fun k x hx => by
      have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hx.2.trans h1
    have htend : Tendsto (fun k => ∫ x in U, (S k).indicator (fun y => y ^ 2) x ∂ν) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ in U, (0 : ℝ) ∂ν := by simp
      rw [h0]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => x ^ 2)
        (fun k => ((measurable_id.pow_const 2).indicator (hS_meas k)).aestronglyMeasurable)
        hsq_int
        (fun k => Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ S k
          · simp [hx, Real.norm_of_nonneg (sq_nonneg x)]
          · simp [hx, sq_nonneg x])
        (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx0 : x = 0
      · subst hx0; simp [S]
      · have habs : 0 < |x| := abs_pos.mpr hx0
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / |x|)
        refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
        have hnot : x ∉ S k := by
          intro hmem
          have h1 : 1 / |x| < (k : ℝ) + 2 := by
            have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have h2 : 1 / ((k : ℝ) + 2) < |x| := by
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ habs] at h1
            linarith
          exact not_lt_of_ge h2.le hmem.2
        simp [hnot]
    have hev1 : ∀ᶠ k : ℕ in atTop, ∫ x in U, (S k).indicator (fun y => y ^ 2) x ∂ν < δ :=
      htend.eventually (gt_mem_nhds hδ)
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hev2 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / ((k : ℝ) + 2) < r :=
      hinv.eventually (gt_mem_nhds hr)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    refine ⟨1 / ((k : ℝ) + 2), by positivity, hk2, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    · have heq : ∫ x in S k, x ^ 2 ∂ν = ∫ x in U, (S k).indicator (fun y => y ^ 2) x ∂ν := by
        rw [integral_indicator (hS_meas k), Measure.restrict_restrict (hS_meas k),
          Set.inter_eq_left.mpr (hS_sub k)]
      rw [heq]
      exact hk1.le
  -- Recursive construction of `ε : ℕ → ℝ`
  have hstep : ∀ (n : ℕ) (prev : ℝ), 0 < prev →
      ∃ e : ℝ, 0 < e ∧ e < min prev (1 / ((n : ℝ) + 2)) ∧ e < 1 ∧
        ∫ x in {x : ℝ | 0 < |x| ∧ |x| < e}, x ^ 2 ∂ν ≤ 1 / (16 : ℝ) ^ n := fun n prev hp =>
    htail_zero (1 / (16 : ℝ) ^ n) (by positivity) (min prev (1 / ((n : ℝ) + 2)))
      (lt_min hp (by positivity))
  choose next hnext_pos hnext_lt hnext_lt1 hnext_int using hstep
  let seq : ℕ → {e : ℝ // 0 < e} :=
    Nat.rec ⟨next 0 1 one_pos, hnext_pos 0 1 one_pos⟩
      fun n acc => ⟨next (n + 1) acc.1 acc.2, hnext_pos (n + 1) acc.1 acc.2⟩
  let ε : ℕ → ℝ := fun n => (seq n).1
  have hε_pos : ∀ n, 0 < ε n := fun n => (seq n).2
  have hε_lt_min : ∀ n, ε (n + 1) < min (ε n) (1 / (((n + 1 : ℕ) : ℝ) + 2)) :=
    fun n => hnext_lt (n + 1) (seq n).1 (seq n).2
  have hε_anti : StrictAnti ε :=
    strictAnti_nat_of_succ_lt fun n => lt_of_lt_of_le (hε_lt_min n) (min_le_left _ _)
  have hε_lt1 : ∀ n, ε n < 1 := by
    intro n
    cases n with
    | zero => exact hnext_lt1 0 1 one_pos
    | succ k => exact hnext_lt1 (k + 1) (seq k).1 (seq k).2
  have hε_le_inv : ∀ n, ε n ≤ 1 / ((n : ℝ) + 2) := by
    intro n
    cases n with
    | zero => exact (lt_of_lt_of_le (hnext_lt 0 1 one_pos) (min_le_right _ _)).le
    | succ k => exact (lt_of_lt_of_le (hε_lt_min k) (min_le_right _ _)).le
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hε_pos n).le) hε_le_inv ?_
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε_int : ∀ n, ∫ x in {x : ℝ | 0 < |x| ∧ |x| < ε n}, x ^ 2 ∂ν ≤ 1 / (16 : ℝ) ^ n := by
    intro n
    cases n with
    | zero => exact hnext_int 0 1 one_pos
    | succ k => exact hnext_int (k + 1) (seq k).1 (seq k).2
  exact ⟨ε, hε_anti, fun n => ⟨hε_pos n, hε_lt1 n⟩, hε_tendsto, hε_int⟩

/-! ### Section 3: Towards-zero dyadic `SimpleFunc` and compensated `L²` isometry bound -/

private def truncCell (A : Set ℝ) (m : ℕ) (i : Bool × Fin (2 ^ m)) : Set ℝ :=
  if i.1 then
    A ∩ {x : ℝ | 0 ≤ x ∧ ((i.2.1 : ℝ) / (2 : ℝ) ^ m) ≤ x ∧ x < (((i.2.1 : ℝ) + 1) / (2 : ℝ) ^ m)}
  else
    A ∩ {x : ℝ | x < 0 ∧ ((i.2.1 : ℝ) / (2 : ℝ) ^ m) ≤ -x ∧ -x < (((i.2.1 : ℝ) + 1) / (2 : ℝ) ^ m)}

private noncomputable def truncVal (m : ℕ) (i : Bool × Fin (2 ^ m)) : ℝ :=
  if i.1 then (i.2.1 : ℝ) / (2 : ℝ) ^ m else -((i.2.1 : ℝ) / (2 : ℝ) ^ m)

private lemma truncCell_measurableSet {A : Set ℝ} (hA : MeasurableSet A) (m : ℕ)
    (i : Bool × Fin (2 ^ m)) : MeasurableSet (truncCell A m i) := by
  unfold truncCell
  split_ifs
  · exact hA.inter (measurableSet_Ici.inter measurableSet_Ico)
  · have h1 : MeasurableSet {x : ℝ | x < 0} := measurableSet_Iio
    have h2 : MeasurableSet {x : ℝ | ((i.2.1 : ℝ) / (2 : ℝ) ^ m) ≤ -x ∧ -x < (((i.2.1 : ℝ) + 1) / (2 : ℝ) ^ m)} :=
      measurable_neg (measurableSet_Ico : MeasurableSet (Set.Ico _ _))
    exact hA.inter (h1.inter h2)

private lemma truncCell_pairwise_disjoint (A : Set ℝ) (m : ℕ) :
    Pairwise fun i j : Bool × Fin (2 ^ m) => Disjoint (truncCell A m i) (truncCell A m j) := by
  intro i j hne
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases i with ⟨bi, ki⟩
  rcases j with ⟨bj, kj⟩
  cases bi <;> cases bj
  · simp only [truncCell, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, Set.mem_setOf_eq] at hxi hxj
    have h1 : (ki.1 : ℝ) < (kj.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hxi.2.2.1 hxj.2.2.2)
    have h2 : (kj.1 : ℝ) < (ki.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hxj.2.2.1 hxi.2.2.2)
    have hk1 : ki.1 < kj.1 + 1 := Nat.cast_lt.mp (by exact_mod_cast h1)
    have hk2 : kj.1 < ki.1 + 1 := Nat.cast_lt.mp (by exact_mod_cast h2)
    exact hne (Prod.ext rfl (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hk1) (Nat.lt_succ_iff.mp hk2))))
  · simp only [truncCell, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, Set.mem_setOf_eq] at hxi hxj
    linarith [hxi.2.1, hxj.2.1]
  · simp only [truncCell, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, Set.mem_setOf_eq] at hxi hxj
    linarith [hxi.2.1, hxj.2.1]
  · simp only [truncCell, ↓reduceIte, Set.mem_inter_iff, Set.mem_setOf_eq] at hxi hxj
    have h1 : (ki.1 : ℝ) < (kj.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hxi.2.2.1 hxj.2.2.2)
    have h2 : (kj.1 : ℝ) < (ki.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hxj.2.2.1 hxi.2.2.2)
    have hk1 : ki.1 < kj.1 + 1 := Nat.cast_lt.mp (by exact_mod_cast h1)
    have hk2 : kj.1 < ki.1 + 1 := Nat.cast_lt.mp (by exact_mod_cast h2)
    exact hne (Prod.ext rfl (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hk1) (Nat.lt_succ_iff.mp hk2))))

private noncomputable def truncSimpleFunc (A : Set ℝ) (m : ℕ) : SimpleFunc ℝ ℝ :=
  ∑ i : Bool × Fin (2 ^ m), (SimpleFunc.const ℝ (truncVal m i)).restrict (truncCell A m i)

private lemma simpleFunc_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → SimpleFunc α ℝ) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma truncSimpleFunc_apply {A : Set ℝ} (hA : MeasurableSet A) (m : ℕ) (x : ℝ) :
    truncSimpleFunc A m x =
      ∑ i : Bool × Fin (2 ^ m), (truncCell A m i).indicator (fun _ => truncVal m i) x := by
  unfold truncSimpleFunc
  rw [simpleFunc_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SimpleFunc.coe_restrict _ (truncCell_measurableSet hA m i)]
  rfl

private lemma abs_truncSimpleFunc_le {A : Set ℝ} (hA : MeasurableSet A) (m : ℕ) (x : ℝ) :
    |truncSimpleFunc A m x| ≤ |x| := by
  rw [truncSimpleFunc_apply hA]
  by_cases h : ∃ i : Bool × Fin (2 ^ m), x ∈ truncCell A m i
  · rcases h with ⟨i₀, hi₀⟩
    have heval : (∑ i : Bool × Fin (2 ^ m), (truncCell A m i).indicator (fun _ => truncVal m i) x) =
        truncVal m i₀ := by
      rw [Finset.sum_eq_single i₀]
      · exact Set.indicator_of_mem hi₀ _
      · intro i _ hine
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (truncCell_pairwise_disjoint A m hine.symm) hi₀) _
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    rw [heval]
    rcases i₀ with ⟨b, k⟩
    cases b
    · simp only [truncCell, truncVal, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff,
        Set.mem_setOf_eq] at hi₀ ⊢
      rw [abs_neg, abs_of_nonneg (by positivity), abs_of_neg hi₀.2.1]
      exact hi₀.2.2.1
    · simp only [truncCell, truncVal, ↓reduceIte, Set.mem_inter_iff, Set.mem_setOf_eq] at hi₀ ⊢
      rw [abs_of_nonneg (by positivity), abs_of_nonneg hi₀.2.1]
      exact hi₀.2.2.1
  · push Not at h
    have heval : (∑ i : Bool × Fin (2 ^ m), (truncCell A m i).indicator (fun _ => truncVal m i) x) = 0 :=
      Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (h i) _
    rw [heval, abs_zero]
    exact abs_nonneg x

private lemma truncSimpleFunc_sub_le {A : Set ℝ} (hA : MeasurableSet A)
    (hAsub : A ⊆ {x : ℝ | |x| < 1}) (m : ℕ) {x : ℝ} (hxA : x ∈ A) :
    |truncSimpleFunc A m x - x| ≤ 1 / (2 : ℝ) ^ m := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hxlt : |x| < 1 := hAsub hxA
  set k₀ : ℕ := ⌊|x| * (2 : ℝ) ^ m⌋₊
  have hk₀_lt : k₀ < 2 ^ m := by
    have hlt : |x| * (2 : ℝ) ^ m < ((2 ^ m : ℕ) : ℝ) := by
      push_cast; linarith [mul_lt_mul_of_pos_right hxlt hpos]
    exact (Nat.floor_lt (by positivity)).mpr hlt
  let i₀ : Bool × Fin (2 ^ m) := (decide (0 ≤ x), ⟨k₀, hk₀_lt⟩)
  have hi₀ : x ∈ truncCell A m i₀ := by
    have hfl_le : (k₀ : ℝ) ≤ |x| * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
    have hfl_lt : |x| * (2 : ℝ) ^ m < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one (|x| * (2 : ℝ) ^ m)
    by_cases h0 : 0 ≤ x
    · have hfl1 : (k₀ : ℝ) ≤ x * (2 : ℝ) ^ m := by rwa [abs_of_nonneg h0] at hfl_le
      have hfl2 : x * (2 : ℝ) ^ m < (k₀ : ℝ) + 1 := by rwa [abs_of_nonneg h0] at hfl_lt
      have hd : decide (0 ≤ x) = true := decide_eq_true h0
      unfold truncCell
      dsimp only [i₀]
      rw [if_pos hd]
      exact ⟨hxA, h0, (div_le_iff₀ hpos).mpr hfl1, (lt_div_iff₀ hpos).mpr hfl2⟩
    · have hneg : x < 0 := lt_of_not_ge h0
      have hfl1 : (k₀ : ℝ) ≤ (-x) * (2 : ℝ) ^ m := by rwa [abs_of_neg hneg] at hfl_le
      have hfl2 : (-x) * (2 : ℝ) ^ m < (k₀ : ℝ) + 1 := by rwa [abs_of_neg hneg] at hfl_lt
      have hd : decide (0 ≤ x) = false := decide_eq_false h0
      unfold truncCell
      dsimp only [i₀]
      rw [if_neg (by simp [hd])]
      exact ⟨hxA, hneg, (div_le_iff₀ hpos).mpr hfl1, (lt_div_iff₀ hpos).mpr hfl2⟩
  rw [truncSimpleFunc_apply hA]
  have heval : (∑ i : Bool × Fin (2 ^ m), (truncCell A m i).indicator (fun _ => truncVal m i) x) =
      truncVal m i₀ := by
    rw [Finset.sum_eq_single i₀]
    · exact Set.indicator_of_mem hi₀ _
    · intro i _ hine
      exact Set.indicator_of_notMem
        (Set.disjoint_left.mp (truncCell_pairwise_disjoint A m hine.symm) hi₀) _
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  rw [heval]
  by_cases h0 : 0 ≤ x
  · simp only [i₀, h0, decide_true, truncCell, truncVal, ↓reduceIte, Set.mem_inter_iff,
      Set.mem_setOf_eq] at hi₀ ⊢
    have h1 := hi₀.2.2.1
    have h2 : x < (k₀ : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by
      linarith [hi₀.2.2.2, add_div (k₀ : ℝ) 1 ((2 : ℝ) ^ m)]
    rw [abs_le]; constructor <;> linarith
  · have hneg : x < 0 := lt_of_not_ge h0
    simp only [i₀, h0, decide_false, truncCell, truncVal, Bool.false_eq_true, ↓reduceIte,
      Set.mem_inter_iff, Set.mem_setOf_eq] at hi₀ ⊢
    have h1 := hi₀.2.2.1
    have h2 : -x < (k₀ : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by
      linarith [hi₀.2.2.2, add_div (k₀ : ℝ) 1 ((2 : ℝ) ^ m)]
    rw [abs_le]; constructor <;> linarith

private lemma compensated_band_sq_integral_le
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    {A : Set ℝ} (hA : MeasurableSet A) (hAsub : A ⊆ {x : ℝ | |x| < 1})
    (hAfin : ν A < ⊤) (K : ℝ≥0)
    (hDL2 : MemLp (fun ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (K : ℝ) ×ˢ A), z.2 ∂(N.N ω)) -
        (K : ℝ) * (∫ x in A, x ∂ν)) 2 P) :
    ∫ ω, ((∫ z in (Set.Ioc (0 : ℝ) (K : ℝ) ×ˢ A), z.2 ∂(N.N ω)) -
        (K : ℝ) * (∫ x in A, x ∂ν)) ^ 2 ∂P ≤
      (K : ℝ) * ∫ x in A, x ^ 2 ∂ν := by
  let I : Set ℝ := Set.Ioc (0 : ℝ) (K : ℝ)
  let W : Set (ℝ × ℝ) := I ×ˢ A
  have hW : MeasurableSet W := measurableSet_Ioc.prod hA
  have hWfin : LevyStochCalc.Poisson.referenceIntensity ν W ≠ ⊤ :=
    referenceIntensity_Ioc_prod_ne_top ν K hAfin
  let D : Ω → ℝ := fun ω => (∫ z in W, z.2 ∂(N.N ω)) - (K : ℝ) * (∫ x in A, x ∂ν)
  let Xm : ℕ → Ω → ℝ := fun m ω => ∫ z in W, truncSimpleFunc A m z.2 ∂(N.N ω)
  let μm : ℕ → ℝ := fun m => (K : ℝ) * ∫ x in A, truncSimpleFunc A m x ∂ν
  let Ym : ℕ → Ω → ℝ := fun m ω => Xm m ω - μm m
  haveI : IsFiniteMeasure (ν.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  have hν_sq_int : Integrable (fun x : ℝ => x ^ 2) (ν.restrict A) :=
    Integrable.mono' (integrable_const 1) (measurable_id.pow_const 2).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem hA] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg x)]
        have h1 : |x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) (hAsub hx).le 2
        simpa [sq_abs] using h1)
  have hXm_eq_sum : ∀ m : ℕ, ∀ᵐ ω ∂P,
      Xm m ω = ∑ i : Bool × Fin (2 ^ m),
        truncVal m i * (N.N ω (I ×ˢ truncCell A m i)).toReal := by
    intro m
    filter_upwards [N.integer_valued hW hWfin] with ω ⟨nW, hnW⟩
    haveI : IsFiniteMeasure ((N.N ω).restrict W) :=
      ⟨by rw [Measure.restrict_apply_univ, hnW]; exact (ENNReal.natCast_ne_top nW).lt_top⟩
    have hind_int : ∀ i ∈ (Finset.univ : Finset (Bool × Fin (2 ^ m))),
        Integrable (fun z : ℝ × ℝ =>
          (truncCell A m i).indicator (fun _ => truncVal m i) z.2) ((N.N ω).restrict W) :=
      fun i _ => by
        have heq : (fun z : ℝ × ℝ => (truncCell A m i).indicator (fun _ => truncVal m i) z.2) =
            ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' truncCell A m i).indicator (fun _ => truncVal m i) := by
          funext z; by_cases hz : z.2 ∈ truncCell A m i <;> simp [hz]
        rw [heq]
        exact (integrable_const _).indicator ((truncCell_measurableSet hA m i).preimage measurable_snd)
    have hfun : (fun z : ℝ × ℝ => truncSimpleFunc A m z.2) =
        fun z : ℝ × ℝ => ∑ i : Bool × Fin (2 ^ m),
          (truncCell A m i).indicator (fun _ => truncVal m i) z.2 := by
      funext z; exact truncSimpleFunc_apply hA m z.2
    change ∫ z in W, truncSimpleFunc A m z.2 ∂(N.N ω) = _
    rw [hfun, integral_finset_sum _ hind_int]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hkm : MeasurableSet ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' truncCell A m i) :=
      (truncCell_measurableSet hA m i).preimage measurable_snd
    have heq : (fun z : ℝ × ℝ => (truncCell A m i).indicator (fun _ => truncVal m i) z.2) =
        ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' truncCell A m i).indicator (fun _ => truncVal m i) := by
      funext z; by_cases hz : z.2 ∈ truncCell A m i <;> simp [hz]
    rw [heq, integral_indicator_const _ hkm, Measure.real, Measure.restrict_apply hkm]
    have hinter : ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' truncCell A m i) ∩ W = I ×ˢ truncCell A m i := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, W]
      refine ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, ?_⟩⟩
      unfold truncCell at h
      split_ifs at h <;> exact h.2.1
    rw [hinter, smul_eq_mul, mul_comm]
  have hXm_int_mean : ∀ m : ℕ, Integrable (Xm m) P ∧ ∫ ω, Xm m ω ∂P = μm m := by
    intro m
    let Sm : Ω → ℝ := fun ω => ∑ i : Bool × Fin (2 ^ m),
      truncVal m i * (N.N ω (I ×ˢ truncCell A m i)).toReal
    have hterm : ∀ i : Bool × Fin (2 ^ m),
        Integrable (fun ω => truncVal m i * (N.N ω (I ×ˢ truncCell A m i)).toReal) P ∧
          ∫ ω, truncVal m i * (N.N ω (I ×ˢ truncCell A m i)).toReal ∂P =
            (K : ℝ) * (truncVal m i * (ν (truncCell A m i)).toReal) := fun i => by
      have hci := truncCell_measurableSet hA m i
      have hci_sub : truncCell A m i ⊆ A := by
        intro x hx; unfold truncCell at hx; split_ifs at hx <;> exact hx.1
      have hci_fin : ν (truncCell A m i) < ⊤ := lt_of_le_of_lt (measure_mono hci_sub) hAfin
      obtain ⟨hint, hmean⟩ := prm_count_int_and_mean N K hci hci_fin
      refine ⟨hint.const_mul _, ?_⟩
      rw [integral_const_mul, hmean]; ring
    have hSm_int : Integrable Sm P := integrable_finset_sum _ fun i _ => (hterm i).1
    have hSm_mean : ∫ ω, Sm ω ∂P = μm m := by
      rw [integral_finset_sum _ fun i _ => (hterm i).1]
      have hsum : ∑ i : Bool × Fin (2 ^ m), ∫ ω, truncVal m i * (N.N ω (I ×ˢ truncCell A m i)).toReal ∂P =
          (K : ℝ) * ∑ i : Bool × Fin (2 ^ m), truncVal m i * (ν (truncCell A m i)).toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (hterm i).2
      rw [hsum]
      unfold μm
      congr 1
      have hfun : (fun x : ℝ => truncSimpleFunc A m x) =
          fun x : ℝ => ∑ i : Bool × Fin (2 ^ m), (truncCell A m i).indicator (fun _ => truncVal m i) x := by
        funext x; exact truncSimpleFunc_apply hA m x
      have hind_int : ∀ i ∈ (Finset.univ : Finset (Bool × Fin (2 ^ m))),
          Integrable ((truncCell A m i).indicator (fun _ => truncVal m i)) (ν.restrict A) :=
        fun i _ => (integrable_const _).indicator (truncCell_measurableSet hA m i)
      rw [hfun, integral_finset_sum _ hind_int]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hci := truncCell_measurableSet hA m i
      have hci_sub : truncCell A m i ⊆ A := by
        intro x hx; unfold truncCell at hx; split_ifs at hx <;> exact hx.1
      rw [integral_indicator_const _ hci, Measure.real, Measure.restrict_apply hci,
        Set.inter_eq_left.mpr hci_sub, smul_eq_mul, mul_comm]
    refine ⟨hSm_int.congr ((hXm_eq_sum m).mono fun _ h => h.symm), ?_⟩
    rw [integral_congr_ae (hXm_eq_sum m), hSm_mean]
  have hXm_sq_int : ∀ m : ℕ, Integrable (fun ω => (Xm m ω) ^ 2) P := by
    intro m
    have hcamp :=
      Kyprianou.Ch02.prmSimpleMarkRawCampbellSecondMomentV1 P ν N A hA hAfin (truncSimpleFunc A m) K
    -- Also show `Xm m` is `MemLp 2` directly from `hXm_eq_sum`? Even simpler: `∫ Xm^2` is finite?
    -- No: `prmSimpleMarkRawCampbellSecondMomentV1` gives the exact integral; prove `Integrable (Xm m ^ 2)` via `Sm`!
    -- Wait: `Sm` is a finite sum of `truncVal * N(I × cell)`, and `N(I × cell)` has finite 2nd moment from Campbell!
    have hcell_sq : ∀ i : Bool × Fin (2 ^ m), Integrable (fun ω => ((N.N ω (I ×ˢ truncCell A m i)).toReal) ^ 2) P := by
      intro i
      have hci := truncCell_measurableSet hA m i
      have hci_sub : truncCell A m i ⊆ A := by
        intro x hx; unfold truncCell at hx; split_ifs at hx <;> exact hx.1
      have hci_fin : ν (truncCell A m i) < ⊤ := lt_of_le_of_lt (measure_mono hci_sub) hAfin
      let S := I ×ˢ truncCell A m i
      have hS : MeasurableSet S := measurableSet_Ioc.prod hci
      have hSfin : LevyStochCalc.Poisson.referenceIntensity ν S ≠ ⊤ :=
        referenceIntensity_Ioc_prod_ne_top ν K hci_fin
      let μ : ℝ≥0 := (LevyStochCalc.Poisson.referenceIntensity ν S).toNNReal
      have hN_meas : Measurable (fun ω => N.N ω S) := N.measurable_eval hS
      have hcast_meas : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
      have hlaw : P.map (fun ω => N.N ω S) =
          (ProbabilityTheory.poissonMeasure μ).map (fun n : ℕ => (n : ℝ≥0∞)) :=
        N.poisson_law hS hSfin
      have hsq_meas : Measurable (fun r : ℝ≥0∞ => (r.toReal) ^ 2) :=
        ENNReal.measurable_toReal.pow_const 2
      have hpois_sq : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (ProbabilityTheory.poissonMeasure μ) := by
        rw [ProbabilityTheory.integrable_poissonMeasure_iff]
        have hsum1 : Summable (fun n : ℕ => Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (n.factorial : ℝ) * (n : ℝ)) :=
          (hasSum_poisson_first μ).summable
        have hsum2 : Summable (fun n : ℕ => Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (n.factorial : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))) := by
          rw [← summable_nat_add_iff 2]
          have hterm : (fun n : ℕ =>
              Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ) *
                (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) =
              fun n : ℕ => (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ 2) * ((μ : ℝ) ^ n / (n.factorial : ℝ)) := by
            funext n
            rw [Nat.factorial_succ, Nat.factorial_succ]
            push_cast
            have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
            have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
            field_simp
            ring
          rw [hterm]
          exact (NormedSpace.expSeries_div_hasSum_exp (μ : ℝ)).summable.mul_left _
        exact (hsum2.add hsum1).congr fun n => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
      change Integrable ((fun r : ℝ≥0∞ => (r.toReal) ^ 2) ∘ fun ω => N.N ω S) P
      rw [← integrable_map_measure hsq_meas.aestronglyMeasurable hN_meas.aemeasurable, hlaw,
        integrable_map_measure hsq_meas.aestronglyMeasurable hcast_meas.aemeasurable]
      simpa only [Function.comp_def, ENNReal.toReal_natCast] using hpois_sq
    have hSm_L2 : MemLp (fun ω => ∑ i : Bool × Fin (2 ^ m),
        truncVal m i * (N.N ω (I ×ˢ truncCell A m i)).toReal) 2 P := by
      refine memLp_finset_sum _ fun i _ => ?_
      have hci := truncCell_measurableSet hA m i
      have hm_i : Measurable (fun ω => (N.N ω (I ×ˢ truncCell A m i)).toReal) :=
        ENNReal.measurable_toReal.comp (N.measurable_eval (measurableSet_Ioc.prod hci))
      have hL2_i : MemLp (fun ω => (N.N ω (I ×ˢ truncCell A m i)).toReal) 2 P :=
        (memLp_two_iff_integrable_sq hm_i.aestronglyMeasurable).mpr (hcell_sq i)
      exact hL2_i.const_mul (truncVal m i)
    have hXm_L2 : MemLp (Xm m) 2 P := hSm_L2.ae_eq ((hXm_eq_sum m).mono fun _ h => h.symm)
    exact hXm_L2.integrable_sq
  have hYm_sq_bound : ∀ m : ℕ, ∫ ω, (Ym m ω) ^ 2 ∂P ≤ (K : ℝ) * ∫ x in A, x ^ 2 ∂ν := by
    intro m
    have hcamp :=
      Kyprianou.Ch02.prmSimpleMarkRawCampbellSecondMomentV1 P ν N A hA hAfin (truncSimpleFunc A m) K
    have hexp : (fun ω => (Ym m ω) ^ 2) =
        fun ω => ((Xm m ω) ^ 2 - (2 * μm m) * Xm m ω) + (μm m) ^ 2 := by
      funext ω; unfold Ym; ring
    have hXm_int := (hXm_int_mean m).1
    have hXm_mean := (hXm_int_mean m).2
    have hsub_int : Integrable (fun ω => (Xm m ω) ^ 2 - (2 * μm m) * Xm m ω) P :=
      (hXm_sq_int m).sub (hXm_int.const_mul _)
    have h1 : ∫ ω, (Ym m ω) ^ 2 ∂P = (K : ℝ) * ∫ x in A, (truncSimpleFunc A m x) ^ 2 ∂ν := by
      rw [hexp, integral_add hsub_int (integrable_const _),
        integral_sub (hXm_sq_int m) (hXm_int.const_mul _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      change (∫ ω, (∫ z in W, truncSimpleFunc A m z.2 ∂(N.N ω)) ^ 2 ∂P) -
          2 * μm m * (∫ ω, Xm m ω ∂P) + (μm m) ^ 2 = _
      rw [hcamp, hXm_mean]
      dsimp only [μm]
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
    have happrox_sq_int : Integrable (fun x : ℝ => (truncSimpleFunc A m x) ^ 2) (ν.restrict A) :=
      Integrable.mono' hν_sq_int
        ((truncSimpleFunc A m).measurable.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have := pow_le_pow_left₀ (abs_nonneg _) (abs_truncSimpleFunc_le hA m x) 2
          simpa [sq_abs] using this)
    exact integral_mono happrox_sq_int hν_sq_int fun x => by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_truncSimpleFunc_le hA m x) 2
      simpa [sq_abs] using this
  -- Pointwise a.e. convergence `Ym m ω → D ω`
  have hμm_tendsto : Tendsto μm atTop (𝓝 ((K : ℝ) * ∫ x in A, x ∂ν)) := by
    refine Tendsto.const_mul (K : ℝ) ?_
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (truncSimpleFunc A m).measurable.aestronglyMeasurable)
      (integrable_const 1)
      (fun m => by
        filter_upwards [ae_restrict_mem hA] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_truncSimpleFunc_le hA m x).trans (hAsub hx).le)
      ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨N₀ + 1, fun m hm => ?_⟩
    have hdist := truncSimpleFunc_sub_le hA hAsub m hx
    have hlt : 1 / (2 : ℝ) ^ m < ε := by
      have h1 : 1 / ε < (m : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (Nat.le_succ N₀).trans hm)
      have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      have h3 : 1 / ε < (2 : ℝ) ^ m := lt_trans h1 h2
      rw [div_lt_iff₀ hε] at h3
      rw [div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hdist) hlt
  have hYm_tendsto_ae : ∀ᵐ ω ∂P, Tendsto (fun m => Ym m ω) atTop (𝓝 (D ω)) := by
    filter_upwards [N.integer_valued hW hWfin] with ω ⟨nW, hnW⟩
    haveI : IsFiniteMeasure ((N.N ω).restrict W) :=
      ⟨by rw [Measure.restrict_apply_univ, hnW]; exact (ENNReal.natCast_ne_top nW).lt_top⟩
    have hXm_tendsto : Tendsto (fun m => Xm m ω) atTop (𝓝 (∫ z in W, z.2 ∂(N.N ω))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun m => ((truncSimpleFunc A m).measurable.comp measurable_snd).aestronglyMeasurable)
        (integrable_const 1)
        (fun m => by
          filter_upwards [ae_restrict_mem hW] with z hz
          rw [Real.norm_eq_abs]
          exact (abs_truncSimpleFunc_le hA m z.2).trans (hAsub hz.2).le)
        ?_
      filter_upwards [ae_restrict_mem hW] with z hz
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
      refine ⟨N₀ + 1, fun m hm => ?_⟩
      have hdist := truncSimpleFunc_sub_le hA hAsub m hz.2
      have hlt : 1 / (2 : ℝ) ^ m < ε := by
        have h1 : 1 / ε < (m : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (Nat.le_succ N₀).trans hm)
        have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
        have h3 : 1 / ε < (2 : ℝ) ^ m := lt_trans h1 h2
        rw [div_lt_iff₀ hε] at h3
        rw [div_lt_iff₀ (by positivity)]
        linarith
      exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hdist) hlt
    exact hXm_tendsto.sub hμm_tendsto
  -- Apply Fatou's lemma (`lintegral_liminf_le`) on `(Ym m)^2`
  have hYm_meas : ∀ m : ℕ, Measurable (fun ω =>
      (∑ i : Bool × Fin (2 ^ m), truncVal m i * (N.N ω (I ×ˢ truncCell A m i)).toReal) - μm m) :=
    fun m => (Finset.measurable_sum Finset.univ fun i _ =>
      measurable_const.mul (ENNReal.measurable_toReal.comp
        (N.measurable_eval (measurableSet_Ioc.prod (truncCell_measurableSet hA m i))))).sub measurable_const
  let Zm : ℕ → Ω → ℝ := fun m ω =>
    (∑ i : Bool × Fin (2 ^ m), truncVal m i * (N.N ω (I ×ˢ truncCell A m i)).toReal) - μm m
  have hZm_ae : ∀ m, Zm m =ᵐ[P] Ym m := fun m => by
    filter_upwards [hXm_eq_sum m] with ω hω
    dsimp only [Zm, Ym]
    rw [hω]
  have hZm_tendsto_ae : ∀ᵐ ω ∂P, Tendsto (fun m => Zm m ω) atTop (𝓝 (D ω)) := by
    have hall : ∀ᵐ ω ∂P, ∀ m, Zm m ω = Ym m ω := ae_all_iff.mpr hZm_ae
    filter_upwards [hall, hYm_tendsto_ae] with ω h1 h2
    simpa [h1] using h2
  have hfatou : ∫⁻ ω, liminf (fun m => ENNReal.ofReal ((Zm m ω) ^ 2)) atTop ∂P ≤
      liminf (fun m => ∫⁻ ω, ENNReal.ofReal ((Zm m ω) ^ 2) ∂P) atTop :=
    MeasureTheory.lintegral_liminf_le fun m => ENNReal.measurable_ofReal.comp ((hYm_meas m).pow_const 2)
  have hpoint : (fun ω => ENNReal.ofReal ((D ω) ^ 2)) =ᵐ[P]
      fun ω => liminf (fun m => ENNReal.ofReal ((Zm m ω) ^ 2)) atTop := by
    filter_upwards [hZm_tendsto_ae] with ω hω
    have ht : Tendsto (fun m => ENNReal.ofReal ((Zm m ω) ^ 2)) atTop (𝓝 (ENNReal.ofReal ((D ω) ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)
    exact ht.liminf_eq.symm
  have hZm_sq_int : ∀ m : ℕ, Integrable (fun ω => (Zm m ω) ^ 2) P := fun m => by
    have hYm_sq_int : Integrable (fun ω => (Ym m ω) ^ 2) P := by
      have hexp : (fun ω => (Ym m ω) ^ 2) =
          fun ω => (Xm m ω) ^ 2 - (2 * μm m) * Xm m ω + (μm m) ^ 2 := by
        funext ω; unfold Ym; ring
      rw [hexp]
      exact ((hXm_sq_int m).sub ((hXm_int_mean m).1.const_mul _)).add (integrable_const _)
    exact hYm_sq_int.congr (by filter_upwards [hZm_ae m] with ω hω; rw [hω])
  have hbound_l : ∀ m : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((Zm m ω) ^ 2) ∂P ≤ ENNReal.ofReal ((K : ℝ) * ∫ x in A, x ^ 2 ∂ν) := fun m => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hZm_sq_int m) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    have heq : ∫ ω, (Zm m ω) ^ 2 ∂P = ∫ ω, (Ym m ω) ^ 2 ∂P :=
      integral_congr_ae (by filter_upwards [hZm_ae m] with ω hω; rw [hω])
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (hYm_sq_bound m)
  have hlim_le : liminf (fun m => ∫⁻ ω, ENNReal.ofReal ((Zm m ω) ^ 2) ∂P) atTop ≤
      ENNReal.ofReal ((K : ℝ) * ∫ x in A, x ^ 2 ∂ν) :=
    Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hbound_l).frequently
  have hD_sq_int : Integrable (fun ω => (D ω) ^ 2) P := hDL2.integrable_sq
  have hofReal_le : ENNReal.ofReal (∫ ω, (D ω) ^ 2 ∂P) ≤ ENNReal.ofReal ((K : ℝ) * ∫ x in A, x ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hD_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      lintegral_congr_ae hpoint]
    exact hfatou.trans hlim_le
  have hRHS_nn : 0 ≤ (K : ℝ) * ∫ x in A, x ^ 2 ∂ν :=
    mul_nonneg K.coe_nonneg (integral_nonneg fun _ => sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp hofReal_le


end CompensatedSmallJumpLimitHelpers

namespace SmallJumpCoreHelpers

private lemma memLp_two_and_sq_integral_le_of_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hlint : ∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂P ≤ ENNReal.ofReal C) :
    MemLp g 2 P ∧ ∫ ω, (g ω) ^ 2 ∂P ≤ C := by
  have hfin_sq : HasFiniteIntegral (fun ω => (g ω) ^ 2) P := by
    rw [HasFiniteIntegral]
    have heq : (fun ω => ‖(g ω) ^ 2‖ₑ) = (fun ω => ENNReal.ofReal ((g ω) ^ 2)) := by
      funext ω
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint_sq : Integrable (fun ω => (g ω) ^ 2) P :=
    ⟨(hg.pow_const 2).aestronglyMeasurable, hfin_sq⟩
  have hmem2 : MemLp g 2 P :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hint_sq
  have hint_le : ∫ ω, (g ω) ^ 2 ∂P ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hg.pow_const 2).aestronglyMeasurable]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    rwa [ENNReal.toReal_ofReal hC] at h1
  exact ⟨hmem2, hint_le⟩

end SmallJumpCoreHelpers

namespace L2Front49

/-- Ambient measurability of the compensated band. -/
private lemma band_ambient_measurable
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (t : ℝ≥0) :
    Measurable (Kyprianou.compensatedSmallJumpBand P ν N ε t) := by
  have hB : MeasurableSet {x : ℝ | ε ≤ |x| ∧ |x| < 1} :=
    CompensatedSmallJumpLimitHelpers.band_measurableSet ε 1
  have hR : MeasurableSet (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ε ≤ |x| ∧ |x| < 1}) :=
    measurableSet_Ioc.prod hB
  have hraw : Measurable (fun ω =>
      ∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ε ≤ |x| ∧ |x| < 1}), z.2 ∂(N.N ω)) :=
    Kyprianou.Ch02.prmMarkedIntegralMeasurableAmbientV1 P ν N _ hR
  have hconst : Measurable (fun _ : Ω =>
      (t : ℝ) * (∫ x in {x : ℝ | ε ≤ |x| ∧ |x| < 1}, x ∂ν)) :=
    measurable_const
  change Measurable (fun ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ε ≤ |x| ∧ |x| < 1}), z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in {x : ℝ | ε ≤ |x| ∧ |x| < 1}, x ∂ν))
  exact hraw.sub hconst


/-- Ambient measurability of the cutoff band `{x | |x| < c}` for `c > 0`. -/
private lemma abs_lt_measurableSet {c : ℝ} (hc : 0 < c) :
    MeasurableSet {x : ℝ | |x| < c} :=
  continuous_abs.measurable (measurableSet_Iio : MeasurableSet (Set.Iio c))
end L2Front49

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ)
    (M : ℝ≥0 → Ω → ℝ)
    (hzero : M 0 = fun _ => 0)
    (huniform :
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ))
    (hadapt : MeasureTheory.StronglyAdapted ℱ M)
    (hband : ∀ ε : ℝ, 0 < ε → ε < 1 →
      MeasureTheory.Martingale
        (Kyprianou.compensatedSmallJumpBand P levyMeasure N ε) ℱ P ∧
      ∀ t : ℝ≥0,
        MemLp (Kyprianou.compensatedSmallJumpBand P levyMeasure N ε t) 2 P) :
    MeasureTheory.Martingale M ℱ P ∧
    ∀ t : ℝ≥0,
      MemLp (M t) 2 P := by
  -- ============ Step 0: measurability ============
  have hX_meas : ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (t : ℝ≥0),
      Measurable (Kyprianou.compensatedSmallJumpBand P levyMeasure N ε t) :=
    fun ε hε hε1 t => L2Front49.band_ambient_measurable P levyMeasure N ε hε hε1 t
  have hM_meas : ∀ t : ℝ≥0, Measurable (M t) := by
    intro t
    have hle : (ℱ t) ≤ (inferInstance : MeasurableSpace Ω) := fun s hs => ℱ.le t s hs
    exact ((hadapt t).mono hle).measurable
  have hM_aemeas : ∀ t : ℝ≥0, AEMeasurable (M t) P := fun t =>
    (hM_meas t).aemeasurable
  -- ============ Step 1: one scale sequence per integer window ============
  have hseq : ∀ j : ℕ, ∃ (e : ℕ → ℝ),
      StrictAnti e ∧ (∀ n, 0 < e n ∧ e n < 1) ∧ Tendsto e Filter.atTop (nhds 0) ∧
      (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
        |Kyprianou.compensatedSmallJumpBand P levyMeasure N (e n) t ω - M t ω| < δ) := by
    intro j
    obtain ⟨e, hanti, hbound, hlim, hconv⟩ := huniform ((j : ℝ≥0) + 1) (by positivity)
    exact ⟨e, hanti, hbound, hlim, hconv⟩
  obtain ⟨ee : ℕ → ℕ → ℝ, hee⟩ : ∃ (ee : ℕ → ℕ → ℝ), ∀ j : ℕ,
      StrictAnti (ee j) ∧ (∀ n, 0 < ee j n ∧ ee j n < 1) ∧
      Tendsto (ee j) Filter.atTop (nhds 0) ∧
      (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℝ≥0, t ≤ (j : ℝ≥0) + 1 →
        |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω| < δ) := by
    refine ⟨fun j => Classical.choose (hseq j), fun j => Classical.choose_spec (hseq j)⟩
  -- ============ Step 2: band data of the window j ============
  have hB_meas : ∀ (j r : ℕ), MeasurableSet {x : ℝ | ee j r ≤ |x| ∧ |x| < 1} := fun j r =>
    CompensatedSmallJumpLimitHelpers.band_measurableSet (ee j r) 1
  have hB_fin : ∀ (j r : ℕ), levyMeasure {x : ℝ | ee j r ≤ |x| ∧ |x| < 1} < ⊤ := fun j r =>
    CompensatedSmallJumpLimitHelpers.band_measure_lt_top hlevyMeasure ((hee j).2.1 r).1 1
  have hB_props : ∀ (j r : ℕ),
      Integrable (fun x : ℝ => x) (levyMeasure.restrict {x : ℝ | ee j r ≤ |x| ∧ |x| < 1}) ∧
      MemLp (fun x : ℝ => x) 2 (levyMeasure.restrict {x : ℝ | ee j r ≤ |x| ∧ |x| < 1}) := fun j r =>
    CompensatedSmallJumpLimitHelpers.band_integrable_and_memLp hlevyMeasure
      ((hee j).2.1 r).1 le_rfl
  have hX_mart : ∀ (j r : ℕ), MeasureTheory.Martingale
      (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j r)) ℱ P := fun j r =>
    (hband (ee j r) ((hee j).2.1 r).1 ((hee j).2.1 r).2).1
  have hX_L2 : ∀ (j r : ℕ) (t : ℝ≥0),
      MemLp (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j r) t) 2 P := fun j r t =>
    (hband (ee j r) ((hee j).2.1 r).1 ((hee j).2.1 r).2).2 t
  -- ============ Step 3: the shell identity ============
  have hshell : ∀ (j n m : ℕ) (hnm : n ≤ m) (t : ℝ≥0) (ω : Ω),
      N.N ω (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < 1}) ≠ ⊤ →
      Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j m) t ω -
        Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω =
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}), z.2 ∂(N.N ω)) -
        (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ∂levyMeasure) := by
    intro j n m hnm t ω hfin
    have hε_le : ee j m ≤ ee j n := (hee j).1.antitone hnm
    have hAnm_meas : MeasurableSet {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} :=
      CompensatedSmallJumpLimitHelpers.band_measurableSet (ee j m) (ee j n)
    have hAnm_fin : levyMeasure {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} < ⊤ :=
      CompensatedSmallJumpLimitHelpers.band_measure_lt_top hlevyMeasure ((hee j).2.1 m).1 (ee j n)
    have hAnm_props :
        Integrable (fun x : ℝ => x) (levyMeasure.restrict {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}) ∧
        MemLp (fun x : ℝ => x) 2 (levyMeasure.restrict {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}) :=
      CompensatedSmallJumpLimitHelpers.band_integrable_and_memLp hlevyMeasure
        ((hee j).2.1 m).1 ((hee j).2.1 n).2.le
    have hunion_set : {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} ∪ {x : ℝ | ee j n ≤ |x| ∧ |x| < 1} =
        {x : ℝ | ee j m ≤ |x| ∧ |x| < 1} := by
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans ((hee j).2.1 n).2⟩
        · exact ⟨hε_le.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hlt : |x| < ee j n
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨le_of_not_gt hlt, h2⟩
    have hdisj_set : Disjoint {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}
        {x : ℝ | ee j n ≤ |x| ∧ |x| < 1} :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => not_le_of_gt hx1.2 hx2.1
    have hdet : ∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < 1}, x ∂levyMeasure =
        (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ∂levyMeasure) +
        (∫ x in {x : ℝ | ee j n ≤ |x| ∧ |x| < 1}, x ∂levyMeasure) := by
      rw [← hunion_set]
      exact setIntegral_union hdisj_set (hB_meas j n) hAnm_props.1 (hB_props j n).1
    have hprod_union : (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}) ∪
        (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j n ≤ |x| ∧ |x| < 1}) =
        Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < 1} := by
      rw [← Set.prod_union, hunion_set]
    have hprod_disj : Disjoint (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n})
        (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j n ≤ |x| ∧ |x| < 1}) :=
      Set.disjoint_left.mpr fun z hz1 hz2 => Set.disjoint_left.mp hdisj_set hz1.2 hz2.2
    have hfin_A : N.N ω (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono_right (fun _ hx => hunion_set ▸ Or.inl hx)))
        hfin.lt_top
    have hfin_B : N.N ω (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j n ≤ |x| ∧ |x| < 1}) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono_right (fun _ hx => hunion_set ▸ Or.inr hx)))
        hfin.lt_top
    haveI : IsFiniteMeasure ((N.N ω).restrict
        (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n})) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin_A⟩
    haveI : IsFiniteMeasure ((N.N ω).restrict
        (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j n ≤ |x| ∧ |x| < 1})) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin_B⟩
    have hint_A : IntegrableOn (fun z : ℝ × ℝ => z.2)
        (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}) (N.N ω) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (continuous_snd.measurable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hAnm_meas)] with z hz
      exact (hz.2.2.trans ((hee j).2.1 n).2).le
    have hint_B : IntegrableOn (fun z : ℝ × ℝ => z.2)
        (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j n ≤ |x| ∧ |x| < 1}) (N.N ω) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (continuous_snd.measurable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (hB_meas j n))] with z hz
      exact hz.2.2.le
    have hraw : ∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < 1}), z.2 ∂(N.N ω) =
        (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}), z.2 ∂(N.N ω)) +
        (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j n ≤ |x| ∧ |x| < 1}), z.2 ∂(N.N ω)) := by
      rw [← hprod_union]
      exact setIntegral_union hprod_disj (measurableSet_Ioc.prod (hB_meas j n)) hint_A hint_B
    change (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < 1}), z.2 ∂(N.N ω)) -
        (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < 1}, x ∂levyMeasure) -
        ((∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j n ≤ |x| ∧ |x| < 1}), z.2 ∂(N.N ω)) -
        (t : ℝ) * (∫ x in {x : ℝ | ee j n ≤ |x| ∧ |x| < 1}, x ∂levyMeasure)) = _
    rw [hraw, hdet]
    ring
  -- ============ Step 4: the compensated shell is L2 with a bounded second moment ============
  have hshell_L2 : ∀ (j n m : ℕ) (t : ℝ≥0),
      MemLp (fun ω =>
        (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}), z.2 ∂(N.N ω)) -
          (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ∂levyMeasure)) 2 P := by
    intro j n m t
    have hAnm_meas : MeasurableSet {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} :=
      CompensatedSmallJumpLimitHelpers.band_measurableSet (ee j m) (ee j n)
    have hAnm_fin : levyMeasure {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} < ⊤ :=
      CompensatedSmallJumpLimitHelpers.band_measure_lt_top hlevyMeasure ((hee j).2.1 m).1 (ee j n)
    have hAnm_props :
        Integrable (fun x : ℝ => x) (levyMeasure.restrict {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}) ∧
        MemLp (fun x : ℝ => x) 2 (levyMeasure.restrict {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}) :=
      CompensatedSmallJumpLimitHelpers.band_integrable_and_memLp hlevyMeasure
        ((hee j).2.1 m).1 ((hee j).2.1 n).2.le
    obtain ⟨_, _, _, hL2⟩ :=
      Kyprianou.compensatedGeneralRegionMartingaleCh02V3_clean P levyMeasure N
        {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} hAnm_meas hAnm_fin hAnm_props.1
    exact hL2 hAnm_props.2 t
  have hshell_mom : ∀ (j n m : ℕ) (t : ℝ≥0),
      (∫ ω, ((∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}), z.2 ∂(N.N ω)) -
        (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ∂levyMeasure)) ^ 2 ∂P)
        ≤ (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ^ 2 ∂levyMeasure) := by
    intro j n m t
    have hAnm_meas : MeasurableSet {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} :=
      CompensatedSmallJumpLimitHelpers.band_measurableSet (ee j m) (ee j n)
    have hAnm_fin : levyMeasure {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} < ⊤ :=
      CompensatedSmallJumpLimitHelpers.band_measure_lt_top hlevyMeasure ((hee j).2.1 m).1 (ee j n)
    have hAnm_sub : {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} ⊆ {x : ℝ | |x| < 1} := fun _ hx =>
      hx.2.trans ((hee j).2.1 n).2
    exact CompensatedSmallJumpLimitHelpers.compensated_band_sq_integral_le P levyMeasure N
      hAnm_meas hAnm_sub hAnm_fin t (hshell_L2 j n m t)
  have hshell_sq_le : ∀ (j n m : ℕ),
      (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ^ 2 ∂levyMeasure)
        ≤ ∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure := by
    intro j n m
    have hsub : {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n} ⊆ {x : ℝ | |x| < ee j n} := fun _ hx => hx.2
    have hsubU : {x : ℝ | |x| < ee j n} ⊆ {x : ℝ | |x| < 1} := fun _ hx => hx.trans ((hee j).2.1 n).2
    have hsq_int : Integrable (fun x : ℝ => x ^ 2)
        (levyMeasure.restrict {x : ℝ | |x| < ee j n}) :=
      MeasureTheory.IntegrableOn.mono_set
        (CompensatedSmallJumpLimitHelpers.levy_sq_integrable_unit hlevyMeasure) hsubU
    exact (setIntegral_mono_set hsq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub))
  -- ============ Step 5: the L2 mass of the shrinking cutoff tends to zero ============
  have hbeta_tendsto : ∀ (j : ℕ),
      Tendsto (fun n => ∫ x in {x : ℝ | |x| < 1},
        ({x : ℝ | |x| < ee j n}).indicator (fun y => y ^ 2) x ∂levyMeasure)
        Filter.atTop (nhds 0) := by
    intro j
    have hS_meas : ∀ n, MeasurableSet {x : ℝ | |x| < ee j n} := fun n =>
      L2Front49.abs_lt_measurableSet ((hee j).2.1 n).1
    have h0 : (0 : ℝ) = ∫ _ in {x : ℝ | |x| < 1}, (0 : ℝ) ∂levyMeasure := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => x ^ 2)
      (fun n => ((measurable_id.pow_const 2).indicator (hS_meas n)).aestronglyMeasurable)
      (CompensatedSmallJumpLimitHelpers.levy_sq_integrable_unit hlevyMeasure)
      (fun n => Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ {x : ℝ | |x| < ee j n}
        · simp [hx, Real.norm_of_nonneg (sq_nonneg x)]
        · simp [hx, sq_nonneg x])
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx0 : x = 0
    · subst hx0
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n hn => ?_
      have hmem0 : (0 : ℝ) ∈ {x : ℝ | |x| < ee j n} := by simp [((hee j).2.1 n).1]
      rw [Set.indicator_of_mem hmem0]
      norm_num
    · have habs : 0 < |x| := abs_pos.mpr hx0
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
        ((hee j).2.2.1.eventually (Iic_mem_nhds habs))
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn => ?_
      have hnot : x ∉ {x : ℝ | |x| < ee j n} := by
        intro hmem
        exact not_lt_of_ge (hK n hn) hmem
      simp [hnot]
  -- ============ Step 6: the tail L2 bound ============
  have htail : ∀ (j : ℕ) (t : ℝ≥0) (ht : t ≤ (j : ℝ≥0) + 1) (n : ℕ),
      MemLp (fun ω => M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) 2 P ∧
      (∫ ω, (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 ∂P)
        ≤ (t : ℝ) * (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure) := by
    intro j t ht n
    have hbd_m : ∀ m ≥ n,
        ∫⁻ ω, ENNReal.ofReal
          ((Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j m) t ω -
              Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2) ∂P ≤
          ENNReal.ofReal ((t : ℝ) * (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure)) := by
      intro m hnm
      have hae : ∀ᵐ ω ∂P,
          Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j m) t ω -
              Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω =
          (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}), z.2 ∂(N.N ω)) -
            (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ∂levyMeasure) := by
        have hSfin := CompensatedSmallJumpLimitHelpers.referenceIntensity_Ioc_prod_ne_top
          levyMeasure t (hB_fin j m)
        filter_upwards [N.integer_valued (measurableSet_Ioc.prod (hB_meas j m)) hSfin] with ω ⟨c, hc⟩
        have hfin_ω : N.N ω (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < 1}) ≠ ⊤ := by
          simp [hc]
        exact hshell j n m hnm t ω hfin_ω
      have hsq_int_D : Integrable (fun ω =>
          ((∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}), z.2 ∂(N.N ω)) -
            (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ∂levyMeasure)) ^ 2) P :=
        (memLp_two_iff_integrable_sq (hshell_L2 j n m t).aestronglyMeasurable).mp (hshell_L2 j n m t)
      have hlint_D : ∫⁻ ω, ENNReal.ofReal
          ((Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j m) t ω -
              Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2) ∂P ≤
          ENNReal.ofReal ((t : ℝ) * (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure)) := by
        have hae_eq : (fun ω => ENNReal.ofReal
            ((Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j m) t ω -
                Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2)) =ᵐ[P]
            (fun ω => ENNReal.ofReal
              (((∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}), z.2 ∂(N.N ω)) -
                (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ∂levyMeasure)) ^ 2)) := by
          filter_upwards [hae] with ω hω
          rw [hω]
        rw [lintegral_congr_ae hae_eq]
        rw [← ofReal_integral_eq_lintegral_ofReal hsq_int_D
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        have hle : (∫ ω, ((∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}), z.2 ∂(N.N ω)) -
            (t : ℝ) * (∫ x in {x : ℝ | ee j m ≤ |x| ∧ |x| < ee j n}, x ∂levyMeasure)) ^ 2 ∂P) ≤
            (t : ℝ) * (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure) :=
          (hshell_mom j n m t).trans
            (mul_le_mul_of_nonneg_left (hshell_sq_le j n m) t.coe_nonneg)
        exact ENNReal.ofReal_le_ofReal hle
      exact hlint_D
    have hae_lim : ∀ᵐ ω ∂P,
        ENNReal.ofReal
            ((M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2) =
          Filter.liminf (fun m => ENNReal.ofReal
            ((Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j (n + m)) t ω -
              Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2)) atTop := by
      have hconv : ∀ᵐ ω ∂P,
          Tendsto (fun m => Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j m) t ω)
            atTop (nhds (M t ω)) := by
        have hconv_j := (hee j).2.2.2
        filter_upwards [hconv_j] with ω hω
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨n₀, hn₀⟩ := hω δ hδ
        refine ⟨n₀, fun m hm => ?_⟩
        have h := hn₀ m hm t ht
        simpa [Real.dist_eq] using h
      filter_upwards [hconv] with ω hω
      have hshift : Tendsto (fun m =>
          Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j (n + m)) t ω)
          atTop (nhds (M t ω)) :=
        hω.comp ((tendsto_add_atTop_nat n).congr (fun m => Nat.add_comm m n))
      have hsq : Tendsto (fun m => ENNReal.ofReal
            ((Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j (n + m)) t ω -
              Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2)) atTop
          (nhds (ENNReal.ofReal
            ((M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((hshift.sub tendsto_const_nhds).pow 2))
      exact hsq.liminf_eq.symm
    have hlint_tail : ∫⁻ ω, ENNReal.ofReal
        ((M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2) ∂P ≤
        ENNReal.ofReal ((t : ℝ) * (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure)) := by
      rw [lintegral_congr_ae hae_lim]
      refine (lintegral_liminf_le fun m =>
        ENNReal.continuous_ofReal.measurable.comp
          (((hX_meas (ee j (n + m)) ((hee j).2.1 (n + m)).1 ((hee j).2.1 (n + m)).2 t).sub
            (hX_meas (ee j n) ((hee j).2.1 n).1 ((hee j).2.1 n).2 t)).pow_const 2)).trans ?_
      exact liminf_le_of_frequently_le'
        (Filter.Eventually.frequently
          (Filter.Eventually.of_forall fun m => hbd_m (n + m) (Nat.le_add_right n m)))
    have hg : Measurable
        (fun ω => M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) :=
      (hM_meas t).sub
        (hX_meas (ee j n) ((hee j).2.1 n).1 ((hee j).2.1 n).2 t)
    obtain ⟨hmem, hint⟩ := SmallJumpCoreHelpers.memLp_two_and_sq_integral_le_of_lintegral_le P hg
      (C := (t : ℝ) * (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure)) (by positivity) hlint_tail
    exact ⟨hmem, hint⟩
  -- ============ Step 7: the L2 bound for the uniform limit ============
  have hM_L2 : ∀ t : ℝ≥0, MemLp (M t) 2 P := by
    intro t
    obtain ⟨j, hj⟩ : ∃ j : ℕ, t ≤ (j : ℝ≥0) + 1 := by
      refine ⟨Nat.floor t, ?_⟩
      have h2 : t < (↑(Nat.floor t) : ℝ≥0) + 1 := Nat.lt_floor_add_one t
      exact le_of_lt h2
    have h1 := (htail j t hj 0).1.add (hX_L2 j 0 t)
    have heq : (fun ω => M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j 0) t ω) +
        Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j 0) t = M t := by
      funext ω; simp [Pi.add_apply]
    rwa [heq] at h1
  -- ============ Step 8: the cutoff L2 mass tends to zero ============
  have hbeta_eq : ∀ (j n : ℕ),
      (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure)
        = ∫ x in {x : ℝ | |x| < 1}, ({x : ℝ | |x| < ee j n}).indicator (fun y => y ^ 2) x ∂levyMeasure := by
    intro j n
    have hS_meas : MeasurableSet {x : ℝ | |x| < ee j n} :=
      L2Front49.abs_lt_measurableSet ((hee j).2.1 n).1
    have hsubU : {x : ℝ | |x| < ee j n} ⊆ {x : ℝ | |x| < 1} := by
      intro x hx
      have hlt : ee j n < 1 := ((hee j).2.1 n).2
      exact hx.trans hlt
    have hinterU : {x : ℝ | |x| < ee j n} ∩ {x : ℝ | |x| < 1} = {x : ℝ | |x| < ee j n} :=
      Set.Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx, hsubU hx⟩)
    have hinterV : {x : ℝ | |x| < 1} ∩ {x : ℝ | |x| < ee j n} = {x : ℝ | |x| < ee j n} :=
      Set.Subset.antisymm (fun _ hx => hx.2) (fun x hx => ⟨hsubU hx, hx⟩)
    rw [integral_indicator hS_meas, Measure.restrict_restrict hS_meas]
    first
    | rw [hinterU]
    | rw [hinterV]
  have hbeta : ∀ (j : ℕ),
      Tendsto (fun n => ∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure) Filter.atTop (nhds 0) := by
    intro j
    simp only [hbeta_eq j]
    exact hbeta_tendsto j
  -- ============ Step 9: L1 convergence of the band family to M ============
  have hL1_conv : ∀ (j : ℕ) (t : ℝ≥0) (ht : t ≤ (j : ℝ≥0) + 1),
      Tendsto (fun n => ∫ ω, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω| ∂P)
        atTop (nhds 0) := by
    intro j t ht
    rw [Metric.tendsto_atTop]
    intro η hη
    let δ : ℝ := η / 2
    have hδ : 0 < δ := by positivity
    have hgeom : Tendsto (fun n : ℕ => ((t : ℝ) * (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure)) / (4 * δ))
        atTop (𝓝 0) := by
      have h1 := (hbeta j).const_mul (t : ℝ)
      have h2 := h1.div_const (4 * δ)
      simpa [div_eq_mul_inv] using h2
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hgeom.eventually (gt_mem_nhds hδ))
    refine ⟨N₁, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnonneg : 0 ≤ ∫ ω, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω| ∂P :=
      integral_nonneg fun _ => abs_nonneg _
    rw [abs_of_nonneg hnonneg]
    have hpt : ∀ ω, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω|
        ≤ δ + (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 / (4 * δ) := by
      intro ω
      have hsq : 0 ≤ (|M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω| - 2 * δ) ^ 2 :=
        sq_nonneg _
      have habs : |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω|
          = |M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω| := abs_sub_comm _ _
      have hsq2 : |M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω| ^ 2
          = (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 := sq_abs _
      have h4δ : 0 < 4 * δ := by positivity
      rw [habs]
      have hmul : (4 * δ) * |M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω|
          ≤ (4 * δ) * δ + (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 := by
        nlinarith
      have hdiv := (div_le_div_of_nonneg_right hmul h4δ.le)
      have h4δne : 4 * δ ≠ 0 := h4δ.ne'
      calc
        |M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω|
            = (4 * δ) * |M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω| / (4 * δ) := by
              field_simp [h4δne]
        _ ≤ ((4 * δ) * δ + (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2) / (4 * δ) := hdiv
        _ = δ + (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 / (4 * δ) := by
              rw [add_div]; field_simp [h4δne]
    have hint_lhs : Integrable (fun ω =>
        |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω|) P :=
      (((hX_L2 j n t).integrable (by norm_num)).sub ((hM_L2 t).integrable (by norm_num))).abs
    have hint_sq : Integrable (fun ω =>
        (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2) P :=
      (memLp_two_iff_integrable_sq (htail j t ht n).1.aestronglyMeasurable).mp (htail j t ht n).1
    have hint_rhs : Integrable (fun ω => δ +
        (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 / (4 * δ)) P :=
      (integrable_const δ).add (hint_sq.div_const (4 * δ))
    have hint_le : ∫ ω, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω| ∂P ≤
        δ + (∫ ω, (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 ∂P) / (4 * δ) := by
      calc
        ∫ ω, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω - M t ω| ∂P
            ≤ ∫ ω, (δ + (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 / (4 * δ)) ∂P :=
          integral_mono hint_lhs hint_rhs hpt
        _ = (∫ _ : Ω, δ ∂P) + ∫ ω, (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 / (4 * δ) ∂P :=
          integral_add (integrable_const δ) (hint_sq.div_const (4 * δ))
        _ = δ + (∫ ω, (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 ∂P) / (4 * δ) := by
          rw [integral_const, probReal_univ, one_smul, integral_div]
    have h4δ : 0 < 4 * δ := by positivity
    have hbd2 : (∫ ω, (M t ω - Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω) ^ 2 ∂P) / (4 * δ) ≤
        ((t : ℝ) * (∫ x in {x : ℝ | |x| < ee j n}, x ^ 2 ∂levyMeasure)) / (4 * δ) :=
      div_le_div_of_nonneg_right (htail j t ht n).2 h4δ.le
    have hlt := hN₁ n hn
    have h2δ : δ + δ = η := by dsimp [δ]; ring
    linarith
  -- ============ Step 10: the martingale property ============
  have hM_mart : MeasureTheory.Martingale M ℱ P := by
    refine ⟨hadapt, fun s t hst => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, t ≤ (j : ℝ≥0) + 1 := by
      refine ⟨Nat.floor t, ?_⟩
      have h2 : t < (↑(Nat.floor t) : ℝ≥0) + 1 := Nat.lt_floor_add_one t
      exact le_of_lt h2
    have hst' : s ≤ (j : ℝ≥0) + 1 := le_trans hst hj
    have hMt_int : Integrable (M t) P := (hM_L2 t).integrable (by norm_num)
    have hMs_int : Integrable (M s) P := (hM_L2 s).integrable (by norm_num)
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hMt_int
      (fun E _ _ => hMs_int.integrableOn) ?_ (hadapt s).aestronglyMeasurable
    intro E hE _
    have hE_amb : MeasurableSet E := ℱ.le s E hE
    have hX_seteq : ∀ n, ∫ ω in E,
        Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) s ω ∂P =
        ∫ ω in E, Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t ω ∂P := by
      intro n
      have hce := (hX_mart j n).2 s t hst
      have h1 : ∫ ω in E, Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) s ω ∂P
          = ∫ ω in E, P[Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) t | ℱ s] ω ∂P :=
        setIntegral_congr_ae hE_amb (hce.symm.mono fun _ h _ => h)
      rw [h1, setIntegral_condExp (ℱ.le s) ((hX_L2 j n t).integrable (by norm_num)) hE]
    have ht_lim : ∀ (r : ℝ≥0) (hr : r ≤ (j : ℝ≥0) + 1),
        Tendsto (fun n => ∫ ω in E,
          Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω ∂P) atTop
          (nhds (∫ ω in E, M r ω ∂P)) := by
      intro r hr
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      have hL1 := hL1_conv j r hr
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL1 ε' hε'
      refine ⟨N₁, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hdiff : (∫ ω in E, Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω ∂P) -
          (∫ ω in E, M r ω ∂P) =
          ∫ ω in E, (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω - M r ω) ∂P :=
        (integral_sub ((hX_L2 j n r).integrable (by norm_num)).integrableOn
          ((hM_L2 r).integrable (by norm_num)).integrableOn).symm
      rw [hdiff]
      have h1 : |∫ ω in E, (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω - M r ω) ∂P|
          ≤ ∫ ω in E, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω - M r ω| ∂P := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun ω => Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω - M r ω)
      have h2 : ∫ ω in E, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω - M r ω| ∂P
          ≤ ∫ ω, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω - M r ω| ∂P :=
        setIntegral_le_integral (((hX_L2 j n r).integrable (by norm_num)).sub
          ((hM_L2 r).integrable (by norm_num))).abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      have h3 : |∫ ω, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω - M r ω| ∂P - 0| < ε' := by
        simpa [Real.dist_eq] using hN₁ n hn
      have h4 : ∫ ω, |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ee j n) r ω - M r ω| ∂P < ε' := by
        rwa [sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h3
      exact lt_of_le_of_lt (h1.trans h2) h4
    have ht_s := ht_lim s hst'
    have ht_t := ht_lim t hj
    simp_rw [hX_seteq] at ht_s
    exact tendsto_nhds_unique ht_s ht_t
  refine ⟨hM_mart, hM_L2⟩

end
