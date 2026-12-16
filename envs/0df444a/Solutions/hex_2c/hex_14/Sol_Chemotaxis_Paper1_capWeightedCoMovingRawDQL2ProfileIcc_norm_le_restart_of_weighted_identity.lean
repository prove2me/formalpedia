-- Prove2me | solution 1 for Chemotaxis.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_of_weighted_identity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:44:42.888683+00:00
-- url     : https://prove2.me/submissions/e4801afa-3c83-480a-abb8-90f3d64ca5ad

import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_96.hex_61.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveRestartDQ
import Definitions.hex_5f.hex_ae.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQHistory
import Definitions.hex_b1.hex_fe.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIccProfile
import Definitions.hex_c6.hex_06.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQPDEOneStep
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib
import Theorems.hex_2b.hex_a0.Thm_Chemotaxis_Paper1_capWeight_genuineFluxDifference_rawSpatialDQ_l2_bounded
import Theorems.hex_d4.hex_f5.Thm_Chemotaxis_Paper1_exists_capWeightedMovingHeat_rawDQL2_le_const_add_invSqrt
import Theorems.hex_6d.hex_dd.Thm_Chemotaxis_Paper1_matched_fourPoint_quotient_abs_le

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The native Bochner estimate for a whole-line `L²` Duhamel history. -/
theorem wholeLineRealL2_intervalIntegral_norm_le
    {a b : ℝ} (hab : a ≤ b) {Z : ℝ → WholeLineRealL2} :
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, ‖Z s‖ := by
  exact intervalIntegral.norm_integral_le_integral_norm hab
/-- A pointwise scalar majorant for the `L²` norm controls the Bochner
Duhamel history.  All integrability hypotheses are explicit, so this lemma
cannot silently use Mathlib's convention that a non-integrable integral is
zero. -/
theorem wholeLineRealL2_intervalIntegral_norm_le_of_majorant
    {a b : ℝ} (hab : a ≤ b) {Z : ℝ → WholeLineRealL2} {g : ℝ → ℝ}
    (hZ : IntervalIntegrable Z volume a b)
    (hg : IntervalIntegrable g volume a b)
    (hmajor : ∀ s ∈ Set.Icc a b, ‖Z s‖ ≤ g s) :
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, g s := by
  calc
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, ‖Z s‖ :=
      wholeLineRealL2_intervalIntegral_norm_le hab
    _ ≤ ∫ s in a..b, g s :=
      intervalIntegral.integral_mono_on hab hZ.norm hg hmajor
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineRealL2Section_coe_ae
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    (((wholeLineRealL2Section g hg_meas hg2 s : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] g s) := by
  exact wholeLineRealL2OfSqIntegrable_coe_ae
    (g s) (hg_meas s) (hg2 s)
theorem wholeLineRealL2Section_norm_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s‖ ^ 2 = ∫ x : ℝ, g s x ^ 2 := by
  exact wholeLineRealL2OfSqIntegrable_norm_sq
    (g s) (hg_meas s) (hg2 s)
/-- The squared distance between two canonical `L²` sections is the concrete
square integral of the difference of their representatives. -/
theorem wholeLineRealL2Section_norm_sub_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s t : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s -
        wholeLineRealL2Section g hg_meas hg2 t‖ ^ 2 =
      ∫ x : ℝ, (g s x - g t x) ^ 2 := by
  let Zs := wholeLineRealL2Section g hg_meas hg2 s
  let Zt := wholeLineRealL2Section g hg_meas hg2 t
  have hrep :
      (((Zs - Zt : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => g s x - g t x) := by
    filter_upwards [
      Lp.coeFn_sub Zs Zt,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 s,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 t]
      with x hsub hs ht
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hs, ht]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zs - Zt) (Zs - Zt) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zs, Zt, pow_two] using hinner.symm
/-- Scalar `L²` convergence of the representatives gives continuity of the
canonical `L²` section.  This is the deterministic replacement for choosing
an unrelated `L²` witness at each time. -/
theorem wholeLineRealL2Section_continuous_of_integral_sub_sq_tendsto_zero
    {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (hlim : ∀ t, Tendsto
      (fun s => ∫ x : ℝ, (g s x - g t x) ^ 2)
      (nhds t) (nhds 0)) :
    Continuous (wholeLineRealL2Section g hg_meas hg2) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hlim t)
  have hsqrt0 : Tendsto
      (fun s => Real.sqrt (∫ x : ℝ, (g s x - g t x) ^ 2))
      (nhds t) (nhds 0) := by
    have hsimpa := hsqrt
    simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
  refine hsqrt0.congr' (Eventually.of_forall fun s => ?_)
  rw [← wholeLineRealL2Section_norm_sub_sq g hg_meas hg2]
  exact Real.sqrt_sq (norm_nonneg _)
/-- A Bochner integral in the whole-line `L²` space agrees almost everywhere
with the pointwise scalar integral of any representative, provided only local
product integrability on finite-measure spatial windows.  No global spatial
`L¹` hypothesis is imposed. -/
theorem wholeLineRealL2_integral_coe_ae_of_local_prod_integrable
    {ι : Type*} [MeasurableSpace ι]
    {μ : Measure ι} [SigmaFinite μ]
    {Z : ι → WholeLineRealL2} {g : ι → ℝ → ℝ}
    (hZint : Integrable Z μ)
    (hrep : ∀ᵐ s ∂μ,
      (((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g s))
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ι × ℝ => A.indicator (g z.1) z.2)
        (μ.prod volume)) :
    ((((∫ s, Z s ∂μ) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s, g s x ∂μ) := by
  let H : WholeLineRealL2 := ∫ s, Z s ∂μ
  let h : ℝ → ℝ := fun x => ∫ s, g s x ∂μ
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro A hA hAfin
    exact integrableOn_Lp_of_measure_ne_top H
      fact_one_le_two_ennreal.elim hAfin.ne
  · intro A hA hAfin
    have hprod := hlocal A hA hAfin
    have hxint : Integrable
        (fun x => ∫ s, A.indicator (g s) x ∂μ) volume :=
      hprod.integral_prod_right
    apply (integrable_indicator_iff hA).mp
    refine hxint.congr ?_
    filter_upwards with x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, integral_zero]
  · intro A hA hAfin
    let I : WholeLineRealL2 :=
      indicatorConstLp 2 hA hAfin.ne (1 : ℝ)
    have hinner_integral :
        (⟪I, H⟫ : ℝ) = ∫ s, (⟪I, Z s⟫ : ℝ) ∂μ := by
      dsimp only [H]
      exact ((innerSL ℝ I).integral_comp_comm hZint).symm
    have hinner_rep : ∀ᵐ s ∂μ,
        (⟪I, Z s⟫ : ℝ) = ∫ x in A, g s x := by
      filter_upwards [hrep] with s hs
      have hI := L2.inner_indicatorConstLp_one hA hAfin.ne (Z s)
      rw [show I = indicatorConstLp 2 hA hAfin.ne (1 : ℝ) by rfl]
      refine hI.trans (setIntegral_congr_ae hA ?_)
      filter_upwards [hs] with x hx
      exact fun _ => hx
    have hswap := integral_integral_swap
      (μ := μ) (ν := volume)
      (f := fun s x => A.indicator (g s) x)
      (hlocal A hA hAfin)
    have hswap' :
        (∫ s, ∫ x in A, g s x ∂volume ∂μ) =
          ∫ x in A, ∫ s, g s x ∂μ ∂volume := by
      calc
        (∫ s, ∫ x in A, g s x ∂volume ∂μ) =
            ∫ s, ∫ x, A.indicator (g s) x ∂volume ∂μ := by
          simp only [integral_indicator hA]
        _ = ∫ x, ∫ s, A.indicator (g s) x ∂μ ∂volume := hswap
        _ = ∫ x, A.indicator (fun x => ∫ s, g s x ∂μ) x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx]
          · simp only [Set.indicator_of_notMem hx, integral_zero]
        _ = ∫ x in A, ∫ s, g s x ∂μ ∂volume := by
          rw [integral_indicator hA]
    calc
      (∫ x in A, (H : ℝ → ℝ) x) = (⟪I, H⟫ : ℝ) :=
        (L2.inner_indicatorConstLp_one hA hAfin.ne H).symm
      _ = ∫ s, (⟪I, Z s⟫ : ℝ) ∂μ := hinner_integral
      _ = ∫ s, ∫ x in A, g s x ∂volume ∂μ :=
        integral_congr_ae hinner_rep
      _ = ∫ x in A, ∫ s, g s x ∂μ ∂volume := hswap'
      _ = ∫ x in A, h x ∂volume := by rfl
/-- Interval-integral specialization of the local Bochner/Fubini bridge. -/
theorem wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    {a b : ℝ} (hab : a ≤ b)
    {Z : ℝ → WholeLineRealL2} {g : ℝ → ℝ → ℝ}
    (hZint : IntervalIntegrable Z volume a b)
    (hrep : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g s))
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator (g z.1) z.2)
        ((volume.restrict (Set.Ioc a b)).prod volume)) :
    ((((∫ s in a..b, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in a..b, g s x) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  change
    ((((∫ s, Z s ∂(volume.restrict (Set.Ioc a b))) : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ s, g s x ∂(volume.restrict (Set.Ioc a b)))
  exact wholeLineRealL2_integral_coe_ae_of_local_prod_integrable
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hZint)
    hrep hlocal
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The constant-plus-gradient kernel is integrable on every forward time
interval. -/
theorem intervalIntegrable_const_add_mul_invSqrt_sub
    {t C0 C1 : ℝ} :
    IntervalIntegrable
      (fun s : ℝ => C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  exact intervalIntegrable_const.add
    (intervalIntegrable_invSqrt_sub.const_mul C1)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineLogisticSource_continuous
    (p : CMParams) {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (wholeLineLogisticSource p u) := by
  unfold wholeLineLogisticSource reactionFun
  exact hu.mul
    (continuous_const.sub
      ((Real.continuous_rpow_const (by linarith [p.hα])).comp hu))
theorem wholeLineCauchyShiftedReaction_continuous
    (p : CMParams) {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (wholeLineCauchyShiftedReaction p u) :=
  hu.add (wholeLineLogisticSource_continuous p hu)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenElliptic_deriv_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    deriv (frozenElliptic p (fun y => U (y + a))) x =
      deriv (frozenElliptic p U) (x + a) := by
  rw [frozenElliptic_comp_add_const_fun p hU hU0 a]
  exact deriv_comp_add_const (frozenElliptic p U) a x
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeat_conjugation_kernel_identity
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    Real.exp (eta * x) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y)) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hexponent :
      eta * x + -(x + c * t - y) ^ 2 / (4 * t) =
        (eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) + eta * y) := by
    field_simp [ht0]
    ring
  unfold weightedMovingHeatGrowth weightedMovingHeatMarkovKernel heatKernel
  calc
    Real.exp (eta * x) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + c * t - y) ^ 2 / (4 * t))) =
        (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp
            (eta * x + -(x + c * t - y) ^ 2 / (4 * t)) := by
      rw [Real.exp_add]
      ring
    _ = (1 / Real.sqrt (4 * Real.pi * t)) *
        Real.exp ((eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) +
            eta * y)) := by rw [hexponent]
    _ = Real.exp ((eta ^ 2 - c * eta) * t) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t)) *
            Real.exp (eta * y)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
 theorem sqrt_pi_mul_two_div_sqrt_four_pi_mul
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt (Real.pi * t) *
        (2 / Real.sqrt (4 * Real.pi * t)) = 1 := by
  have hpit : 0 < Real.pi * t := by positivity
  have hs : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr hpit
  have hs4 : Real.sqrt (4 * Real.pi * t) =
      2 * Real.sqrt (Real.pi * t) := by
    rw [show 4 * Real.pi * t = 4 * (Real.pi * t) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [hs4]
  field_simp [ne_of_gt hs]
theorem weightedMovingHeatGradientMarkovKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta c : ℝ) :
    Measurable
      (Function.uncurry
        (weightedMovingHeatGradientMarkovKernel eta c t)) := by
  unfold weightedMovingHeatGradientMarkovKernel Function.uncurry
  simp_rw [deriv_heatKernel ht]
  unfold heatKernel
  fun_prop
theorem weightedMovingHeatGradientMarkovKernel_nonneg
    (eta c t x y : ℝ) :
    0 ≤ weightedMovingHeatGradientMarkovKernel eta c t x y := by
  unfold weightedMovingHeatGradientMarkovKernel
  positivity
theorem weightedMovingHeatGradientMarkovKernel_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (weightedMovingHeatGradientMarkovKernel eta c t x) := by
  let a : ℝ := x + (c - 2 * eta) * t
  have h := heatKernel_deriv_abs_translated_integrable ht a
  refine (h.const_mul (Real.sqrt (Real.pi * t))).congr ?_
  exact Eventually.of_forall fun y => by
    unfold weightedMovingHeatGradientMarkovKernel
    change Real.sqrt (Real.pi * t) *
        |deriv (fun z : ℝ => heatKernel t (z - y)) a| =
      Real.sqrt (Real.pi * t) *
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|
    rw [deriv_heatKernel_translated_left ht a y]
    rw [deriv_heatKernel ht]
theorem weightedMovingHeatGradientMarkovKernel_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, weightedMovingHeatGradientMarkovKernel eta c t x y = 1 := by
  unfold weightedMovingHeatGradientMarkovKernel
  rw [integral_const_mul]
  have h := heatKernel_deriv_abs_integral_translated ht
    (x + (c - 2 * eta) * t)
  have heq :
      (fun y : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
      fun y : ℝ =>
        |deriv (fun z : ℝ => heatKernel t (z - y))
          (x + (c - 2 * eta) * t)| := by
    funext y
    rw [deriv_heatKernel_translated_left ht,
      deriv_heatKernel ht]
  rw [heq, h]
  exact sqrt_pi_mul_two_div_sqrt_four_pi_mul ht
theorem weightedMovingHeatGradientMarkovKernel_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable
      (fun x => weightedMovingHeatGradientMarkovKernel eta c t x y) := by
  let a : ℝ := y - (c - 2 * eta) * t
  have h := (heatKernel_deriv_abs_integrable ht).comp_add_right (-a)
  refine (h.const_mul (Real.sqrt (Real.pi * t))).congr ?_
  exact Eventually.of_forall fun x => by
    unfold weightedMovingHeatGradientMarkovKernel
    dsimp [a]
    ring_nf
theorem weightedMovingHeatGradientMarkovKernel_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, weightedMovingHeatGradientMarkovKernel eta c t x y = 1 := by
  let a : ℝ := y - (c - 2 * eta) * t
  have htranslate := integral_add_right_eq_self
    (μ := (volume : Measure ℝ))
    (fun x : ℝ => |deriv (fun z : ℝ => heatKernel t z) x|) (-a)
  have hbase := heatKernel_deriv_abs_integral ht
  unfold weightedMovingHeatGradientMarkovKernel
  rw [integral_const_mul]
  have heq :
      (fun x : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
      fun x : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z) (x + -a)| := by
    funext x
    congr 2
    dsimp [a]
    ring
  rw [heq, htranslate, hbase]
  exact sqrt_pi_mul_two_div_sqrt_four_pi_mul ht
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap is increasing in its spatial argument when `eta` is nonnegative. -/
theorem capWeight_monotone_space {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    Monotone (capWeight eta R) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (capWeight_hasDerivAt eta R z).differentiableAt
  · intro z
    rw [capWeight_deriv_eq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) heta)
        (capWeight_pos eta R z).le)
      (by positivity)
/-- Uniform logarithmic-Lipschitz estimate for the logistic cap. -/
theorem capWeight_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeight eta R x ≤
      Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
  rcases le_total x y with hxy | hyx
  · have hmono : capWeight eta R x ≤ capWeight eta R y :=
      capWeight_monotone_space heta R hxy
    have hexp : 1 ≤ Real.exp (2 * eta * |x - y|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _))
    calc
      capWeight eta R x ≤ capWeight eta R y := hmono
      _ ≤ Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
        nlinarith [capWeight_pos eta R y]
  · have hden :
        1 + Real.exp (2 * eta * (y - R)) ≤
          1 + Real.exp (2 * eta * (x - R)) := by
      gcongr
    have hdiv :
        Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (x - R))) ≤
          Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (y - R))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) hden
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    unfold capWeight
    calc
      Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (y - R))) := hdiv
      _ = Real.exp (2 * eta * (x - y)) *
          (Real.exp (2 * eta * y) /
            (1 + Real.exp (2 * eta * (y - R)))) := by
        rw [show Real.exp (2 * eta * x) =
            Real.exp (2 * eta * (x - y)) * Real.exp (2 * eta * y) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
/-- The square-root cap ratio is bounded by `exp (eta * |x-y|)`, uniformly
in the cap radius `R`. -/
theorem capWeightSqrtRatio_le_exp_abs
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeightSqrtRatio eta R x y ≤ Real.exp (eta * |x - y|) := by
  unfold capWeightSqrtRatio
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hcap := capWeight_le_exp_abs_mul heta R x y
    rw [div_le_iff₀ (capWeight_pos eta R y)]
    calc
      capWeight eta R x ≤
          Real.exp (2 * eta * |x - y|) * capWeight eta R y := hcap
      _ = Real.exp (eta * |x - y|) ^ 2 * capWeight eta R y := by
        rw [pow_two, ← Real.exp_add]
        congr 2
        ring
/-- Exponential tilting identity for the moving Gaussian kernel. -/
theorem weightedMovingHeat_tilt_kernel_identity
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth theta c t *
        weightedMovingHeatMarkovKernel theta c t x y := by
  have h := weightedMovingHeat_conjugation_kernel_identity
    ht theta c x y
  have hexp : Real.exp (theta * (x - y)) =
      Real.exp (-theta * y) * Real.exp (theta * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (theta * (x - y)) * heatKernel t (x + c * t - y) =
        Real.exp (-theta * y) *
          (Real.exp (theta * x) * heatKernel t (x + c * t - y)) := by
      rw [hexp]
      ring
    _ = Real.exp (-theta * y) *
        (weightedMovingHeatGrowth theta c t *
          (weightedMovingHeatMarkovKernel theta c t x y *
            Real.exp (theta * y))) := by rw [h]
    _ = weightedMovingHeatGrowth theta c t *
        weightedMovingHeatMarkovKernel theta c t x y := by
      calc
        Real.exp (-theta * y) *
            (weightedMovingHeatGrowth theta c t *
              (weightedMovingHeatMarkovKernel theta c t x y *
                Real.exp (theta * y))) =
            (Real.exp (-theta * y) * Real.exp (theta * y)) *
              (weightedMovingHeatGrowth theta c t *
                weightedMovingHeatMarkovKernel theta c t x y) := by ring
        _ = weightedMovingHeatGrowth theta c t *
            weightedMovingHeatMarkovKernel theta c t x y := by
          rw [show Real.exp (-theta * y) * Real.exp (theta * y) = 1 by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero]
          ring
theorem exp_mul_abs_le_add_exp
    {eta : ℝ} (_heta : 0 ≤ eta) (r : ℝ) :
    Real.exp (eta * |r|) ≤
      Real.exp (eta * r) + Real.exp (-eta * r) := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hr]
    have heq : eta * -r = -eta * r := by ring
    rw [heq]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)
theorem capHeatSchurMass_pos (eta c t : ℝ) :
    0 < capHeatSchurMass eta c t := by
  unfold capHeatSchurMass weightedMovingHeatGrowth
  positivity
theorem capHeatSchurEnvelope_measurable (eta c t : ℝ) :
    Measurable (Function.uncurry (capHeatSchurEnvelope eta c t)) := by
  exact
    (measurable_const.mul
      (weightedMovingHeatMarkovKernel_measurable eta c t)).add
    (measurable_const.mul
      (weightedMovingHeatMarkovKernel_measurable (-eta) c t))
theorem capHeatSchurEnvelope_nonneg
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    0 ≤ capHeatSchurEnvelope eta c t x y := by
  unfold capHeatSchurEnvelope
  exact add_nonneg
    (mul_nonneg (Real.exp_nonneg _)
      (weightedMovingHeatMarkovKernel_nonneg ht eta c x y))
    (mul_nonneg (Real.exp_nonneg _)
      (weightedMovingHeatMarkovKernel_nonneg ht (-eta) c x y))
theorem capHeatSchurEnvelope_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (capHeatSchurEnvelope eta c t x) := by
  exact
    ((weightedMovingHeatMarkovKernel_row_integrable ht eta c x).const_mul
        (weightedMovingHeatGrowth eta c t)).add
      ((weightedMovingHeatMarkovKernel_row_integrable ht (-eta) c x).const_mul
        (weightedMovingHeatGrowth (-eta) c t))
theorem capHeatSchurEnvelope_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable (fun x => capHeatSchurEnvelope eta c t x y) := by
  exact
    ((weightedMovingHeatMarkovKernel_col_integrable ht eta c y).const_mul
        (weightedMovingHeatGrowth eta c t)).add
      ((weightedMovingHeatMarkovKernel_col_integrable ht (-eta) c y).const_mul
        (weightedMovingHeatGrowth (-eta) c t))
theorem capHeatSchurEnvelope_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, capHeatSchurEnvelope eta c t x y =
      capHeatSchurMass eta c t := by
  unfold capHeatSchurEnvelope capHeatSchurMass
  rw [integral_add
      ((weightedMovingHeatMarkovKernel_row_integrable ht eta c x).const_mul _)
      ((weightedMovingHeatMarkovKernel_row_integrable ht (-eta) c x).const_mul _),
    integral_const_mul, integral_const_mul,
    weightedMovingHeatMarkovKernel_row_mass ht,
    weightedMovingHeatMarkovKernel_row_mass ht]
  ring
theorem capHeatSchurEnvelope_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, capHeatSchurEnvelope eta c t x y =
      capHeatSchurMass eta c t := by
  unfold capHeatSchurEnvelope capHeatSchurMass
  rw [integral_add
      ((weightedMovingHeatMarkovKernel_col_integrable ht eta c y).const_mul _)
      ((weightedMovingHeatMarkovKernel_col_integrable ht (-eta) c y).const_mul _),
    integral_const_mul, integral_const_mul,
    weightedMovingHeatMarkovKernel_col_mass ht,
    weightedMovingHeatMarkovKernel_col_mass ht]
  ring
/-- The cap-conjugated heat kernel is pointwise dominated by a kernel whose
row and column masses are independent of `R`. -/
theorem capWeightSqrtRatio_mul_movingHeat_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capWeightSqrtRatio eta R x y * heatKernel t (x + c * t - y) ≤
      capHeatSchurEnvelope eta c t x y := by
  have hheat : 0 ≤ heatKernel t (x + c * t - y) :=
    heatKernel_nonneg ht _
  calc
    capWeightSqrtRatio eta R x y * heatKernel t (x + c * t - y) ≤
        Real.exp (eta * |x - y|) * heatKernel t (x + c * t - y) :=
      mul_le_mul_of_nonneg_right
        (capWeightSqrtRatio_le_exp_abs heta R x y) hheat
    _ ≤ (Real.exp (eta * (x - y)) + Real.exp (-eta * (x - y))) *
        heatKernel t (x + c * t - y) :=
      mul_le_mul_of_nonneg_right (exp_mul_abs_le_add_exp heta (x - y)) hheat
    _ = capHeatSchurEnvelope eta c t x y := by
      rw [add_mul,
        weightedMovingHeat_tilt_kernel_identity ht eta c x y,
        weightedMovingHeat_tilt_kernel_identity ht (-eta) c x y]
      rfl
/-- Differentiating the tilted heat identity introduces the zero-order
conjugation term. -/
theorem weightedMovingHeat_tilt_deriv_kernel_identity
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) *
        deriv (fun z : ℝ => heatKernel t z) (x + c * t - y) =
      weightedMovingHeatGrowth theta c t *
        (deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  have htilt := weightedMovingHeat_tilt_kernel_identity
    ht theta c x y
  rw [deriv_heatKernel ht, deriv_heatKernel ht]
  calc
    Real.exp (theta * (x - y)) *
        (-( (x + c * t - y) / (2 * t)) *
          heatKernel t (x + c * t - y)) =
      (-( (x + c * t - y) / (2 * t))) *
        (Real.exp (theta * (x - y)) *
          heatKernel t (x + c * t - y)) := by ring
    _ = (-( (x + c * t - y) / (2 * t))) *
        (weightedMovingHeatGrowth theta c t *
          weightedMovingHeatMarkovKernel theta c t x y) := by rw [htilt]
    _ = weightedMovingHeatGrowth theta c t *
        (-( (x + (c - 2 * theta) * t - y) / (2 * t)) *
            heatKernel t (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)) := by
      unfold weightedMovingHeatMarkovKernel
      field_simp [ne_of_gt ht]
      ring
/-- Absolute-value consequence of the differentiated tilt identity. -/
theorem weightedMovingHeat_tilt_deriv_abs_le
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          |theta| * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  have hid := weightedMovingHeat_tilt_deriv_kernel_identity
    ht theta c x y
  have hgrowth : 0 ≤ weightedMovingHeatGrowth theta c t :=
    Real.exp_nonneg _
  have hheat : 0 ≤ heatKernel t
      (x + (c - 2 * theta) * t - y) := heatKernel_nonneg ht _
  calc
    Real.exp (theta * (x - y)) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| =
      |Real.exp (theta * (x - y)) *
        deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ = weightedMovingHeatGrowth theta c t *
        |deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)| := by
        rw [hid, abs_mul, abs_of_nonneg hgrowth]
    _ ≤ weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          |theta| * heatKernel t (x + (c - 2 * theta) * t - y)) := by
      apply mul_le_mul_of_nonneg_left _ hgrowth
      calc
        |deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)| ≤
            |deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * theta) * t - y)| +
            |theta * heatKernel t
              (x + (c - 2 * theta) * t - y)| := abs_sub _ _
        _ = |deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * theta) * t - y)| +
            |theta| * heatKernel t
              (x + (c - 2 * theta) * t - y) := by
          rw [abs_mul, abs_of_nonneg hheat]
theorem weightedMovingHeatGradientMarkovKernel_div_sqrt
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    weightedMovingHeatGradientMarkovKernel theta c t x y /
        Real.sqrt (Real.pi * t) =
      |deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * theta) * t - y)| := by
  unfold weightedMovingHeatGradientMarkovKernel
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * t))]
theorem tiltedHeatGradientSchurKernel_eq
    {t : ℝ} (ht : 0 < t) (theta rho c x y : ℝ) :
    tiltedHeatGradientSchurKernel theta rho c t x y =
      weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          rho * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  unfold tiltedHeatGradientSchurKernel weightedMovingHeatMarkovKernel
  rw [weightedMovingHeatGradientMarkovKernel_div_sqrt ht]
theorem tiltedHeatGradientSchurKernel_measurable
    {t : ℝ} (ht : 0 < t) (theta rho c : ℝ) :
    Measurable
      (Function.uncurry (tiltedHeatGradientSchurKernel theta rho c t)) := by
  unfold tiltedHeatGradientSchurKernel Function.uncurry
  have hgrad := weightedMovingHeatGradientMarkovKernel_measurable ht theta c
  have hheat := weightedMovingHeatMarkovKernel_measurable theta c t
  exact measurable_const.mul
    ((hgrad.div_const _).add (measurable_const.mul hheat))
theorem tiltedHeatGradientSchurKernel_nonneg
    {t : ℝ} (ht : 0 < t) {rho : ℝ} (hrho : 0 ≤ rho)
    (theta c x y : ℝ) :
    0 ≤ tiltedHeatGradientSchurKernel theta rho c t x y := by
  unfold tiltedHeatGradientSchurKernel
  exact mul_nonneg (Real.exp_nonneg _)
    (add_nonneg
      (div_nonneg
        (weightedMovingHeatGradientMarkovKernel_nonneg theta c t x y)
        (Real.sqrt_nonneg _))
      (mul_nonneg hrho
        (weightedMovingHeatMarkovKernel_nonneg ht theta c x y)))
theorem tiltedHeatGradientSchurKernel_row_integrable
    {t : ℝ} (ht : 0 < t) (theta rho c x : ℝ) :
    Integrable (tiltedHeatGradientSchurKernel theta rho c t x) := by
  unfold tiltedHeatGradientSchurKernel
  exact
    (((weightedMovingHeatGradientMarkovKernel_row_integrable ht theta c x).div_const _).add
      ((weightedMovingHeatMarkovKernel_row_integrable ht theta c x).const_mul rho)).const_mul _
theorem tiltedHeatGradientSchurKernel_col_integrable
    {t : ℝ} (ht : 0 < t) (theta rho c y : ℝ) :
    Integrable (fun x => tiltedHeatGradientSchurKernel theta rho c t x y) := by
  unfold tiltedHeatGradientSchurKernel
  exact
    (((weightedMovingHeatGradientMarkovKernel_col_integrable ht theta c y).div_const _).add
      ((weightedMovingHeatMarkovKernel_col_integrable ht theta c y).const_mul rho)).const_mul _
theorem tiltedHeatGradientSchurKernel_row_mass
    {t : ℝ} (ht : 0 < t) (theta rho c x : ℝ) :
    ∫ y : ℝ, tiltedHeatGradientSchurKernel theta rho c t x y =
      tiltedHeatGradientSchurMass theta rho c t := by
  have hgrad :=
    (weightedMovingHeatGradientMarkovKernel_row_integrable ht theta c x).div_const
      (Real.sqrt (Real.pi * t))
  have hheat :=
    (weightedMovingHeatMarkovKernel_row_integrable ht theta c x).const_mul rho
  unfold tiltedHeatGradientSchurKernel tiltedHeatGradientSchurMass
  rw [integral_const_mul, integral_add hgrad hheat,
    integral_div, integral_const_mul,
    weightedMovingHeatGradientMarkovKernel_row_mass ht,
    weightedMovingHeatMarkovKernel_row_mass ht]
  ring
theorem tiltedHeatGradientSchurKernel_col_mass
    {t : ℝ} (ht : 0 < t) (theta rho c y : ℝ) :
    ∫ x : ℝ, tiltedHeatGradientSchurKernel theta rho c t x y =
      tiltedHeatGradientSchurMass theta rho c t := by
  have hgrad :=
    (weightedMovingHeatGradientMarkovKernel_col_integrable ht theta c y).div_const
      (Real.sqrt (Real.pi * t))
  have hheat :=
    (weightedMovingHeatMarkovKernel_col_integrable ht theta c y).const_mul rho
  unfold tiltedHeatGradientSchurKernel tiltedHeatGradientSchurMass
  rw [integral_const_mul, integral_add hgrad hheat,
    integral_div, integral_const_mul,
    weightedMovingHeatGradientMarkovKernel_col_mass ht,
    weightedMovingHeatMarkovKernel_col_mass ht]
  ring
theorem tiltedHeatGradientSchurMass_pos
    {t : ℝ} (ht : 0 < t) {rho : ℝ} (hrho : 0 ≤ rho)
    (theta c : ℝ) :
    0 < tiltedHeatGradientSchurMass theta rho c t := by
  unfold tiltedHeatGradientSchurMass weightedMovingHeatGrowth
  have hs : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  positivity
theorem capHeatGradientSchurMass_pos
    {t : ℝ} (ht : 0 < t) {eta : ℝ} (heta : 0 ≤ eta) (c : ℝ) :
    0 < capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurMass
  exact add_pos
    (tiltedHeatGradientSchurMass_pos ht heta eta c)
    (tiltedHeatGradientSchurMass_pos ht heta (-eta) c)
theorem capHeatGradientSchurEnvelope_measurable
    {t : ℝ} (ht : 0 < t) (eta c : ℝ) :
    Measurable
      (Function.uncurry (capHeatGradientSchurEnvelope eta c t)) :=
  (tiltedHeatGradientSchurKernel_measurable ht eta eta c).add
    (tiltedHeatGradientSchurKernel_measurable ht (-eta) eta c)
theorem capHeatGradientSchurEnvelope_nonneg
    {t : ℝ} (ht : 0 < t) {eta : ℝ} (heta : 0 ≤ eta)
    (c x y : ℝ) :
    0 ≤ capHeatGradientSchurEnvelope eta c t x y := by
  unfold capHeatGradientSchurEnvelope
  exact add_nonneg
    (tiltedHeatGradientSchurKernel_nonneg ht heta eta c x y)
    (tiltedHeatGradientSchurKernel_nonneg ht heta (-eta) c x y)
theorem capHeatGradientSchurEnvelope_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (capHeatGradientSchurEnvelope eta c t x) :=
  (tiltedHeatGradientSchurKernel_row_integrable ht eta eta c x).add
    (tiltedHeatGradientSchurKernel_row_integrable ht (-eta) eta c x)
theorem capHeatGradientSchurEnvelope_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable (fun x => capHeatGradientSchurEnvelope eta c t x y) :=
  (tiltedHeatGradientSchurKernel_col_integrable ht eta eta c y).add
    (tiltedHeatGradientSchurKernel_col_integrable ht (-eta) eta c y)
theorem capHeatGradientSchurEnvelope_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, capHeatGradientSchurEnvelope eta c t x y =
      capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurEnvelope capHeatGradientSchurMass
  rw [integral_add
      (tiltedHeatGradientSchurKernel_row_integrable ht eta eta c x)
      (tiltedHeatGradientSchurKernel_row_integrable ht (-eta) eta c x),
    tiltedHeatGradientSchurKernel_row_mass ht,
    tiltedHeatGradientSchurKernel_row_mass ht]
theorem capHeatGradientSchurEnvelope_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, capHeatGradientSchurEnvelope eta c t x y =
      capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurEnvelope capHeatGradientSchurMass
  rw [integral_add
      (tiltedHeatGradientSchurKernel_col_integrable ht eta eta c y)
      (tiltedHeatGradientSchurKernel_col_integrable ht (-eta) eta c y),
    tiltedHeatGradientSchurKernel_col_mass ht,
    tiltedHeatGradientSchurKernel_col_mass ht]
/-- R-uniform pointwise envelope for the cap-conjugated moving heat
gradient.  The `eta * heat` terms are essential: they are the zero-order
terms produced by differentiating the exponential tilts. -/
theorem capWeightSqrtRatio_mul_movingHeatGradient_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capWeightSqrtRatio eta R x y *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      capHeatGradientSchurEnvelope eta c t x y := by
  have hderiv : 0 ≤
      |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
    abs_nonneg _
  calc
    capWeightSqrtRatio eta R x y *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      Real.exp (eta * |x - y|) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
      mul_le_mul_of_nonneg_right
        (capWeightSqrtRatio_le_exp_abs heta R x y) hderiv
    _ ≤ (Real.exp (eta * (x - y)) + Real.exp (-eta * (x - y))) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
      mul_le_mul_of_nonneg_right (exp_mul_abs_le_add_exp heta (x - y)) hderiv
    _ = Real.exp (eta * (x - y)) *
          |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| +
        Real.exp (-eta * (x - y)) *
          |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| := by ring
    _ ≤ tiltedHeatGradientSchurKernel eta eta c t x y +
        tiltedHeatGradientSchurKernel (-eta) eta c t x y := by
      apply add_le_add
      · calc
          Real.exp (eta * (x - y)) *
              |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
            weightedMovingHeatGrowth eta c t *
              (|deriv (fun z : ℝ => heatKernel t z)
                  (x + (c - 2 * eta) * t - y)| +
                |eta| * heatKernel t
                  (x + (c - 2 * eta) * t - y)) :=
            weightedMovingHeat_tilt_deriv_abs_le ht eta c x y
          _ = tiltedHeatGradientSchurKernel eta eta c t x y := by
            rw [tiltedHeatGradientSchurKernel_eq ht, abs_of_nonneg heta]
      · calc
          Real.exp (-eta * (x - y)) *
              |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
            weightedMovingHeatGrowth (-eta) c t *
              (|deriv (fun z : ℝ => heatKernel t z)
                  (x + (c - 2 * (-eta)) * t - y)| +
                |-eta| * heatKernel t
                  (x + (c - 2 * (-eta)) * t - y)) :=
            weightedMovingHeat_tilt_deriv_abs_le ht (-eta) c x y
          _ = tiltedHeatGradientSchurKernel (-eta) eta c t x y := by
            rw [tiltedHeatGradientSchurKernel_eq ht, abs_neg,
              abs_of_nonneg heta]
    _ = capHeatGradientSchurEnvelope eta c t x y := rfl
 theorem capWeightSqrt_div_continuous (eta R : ℝ) :
    Continuous (fun z : ℝ × ℝ =>
      capWeightSqrt eta R z.1 / capWeightSqrt eta R z.2) := by
  apply Continuous.div₀
  · exact (capWeightSqrt_continuous eta R).comp continuous_fst
  · exact (capWeightSqrt_continuous eta R).comp continuous_snd
  · intro z
    exact ne_of_gt (capWeightSqrt_pos eta R z.2)
theorem capMovingHeatKernel_measurable (eta R c t : ℝ) :
    Measurable (Function.uncurry (capMovingHeatKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hheat : Measurable (fun z : ℝ × ℝ =>
      heatKernel t (z.1 + c * t - z.2)) := by
    unfold heatKernel
    fun_prop
  exact hratio.mul hheat
theorem capMovingHeatKernel_nonneg
    {t : ℝ} (ht : 0 < t) (eta R c x y : ℝ) :
    0 ≤ capMovingHeatKernel eta R c t x y := by
  unfold capMovingHeatKernel
  exact mul_nonneg
    (div_nonneg (capWeightSqrt_pos eta R x).le
      (capWeightSqrt_pos eta R y).le)
    (heatKernel_nonneg ht _)
theorem capMovingHeatKernel_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capMovingHeatKernel eta R c t x y ≤
      capHeatSchurEnvelope eta c t x y := by
  unfold capMovingHeatKernel
  rw [← show capWeightSqrtRatio eta R x y =
      capWeightSqrt eta R x / capWeightSqrt eta R y by
    unfold capWeightSqrtRatio capWeightSqrt
    rw [Real.sqrt_div (capWeight_pos eta R x).le]]
  exact capWeightSqrtRatio_mul_movingHeat_le_envelope heta ht R c x y
theorem capMovingHeatGradientKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) :
    Measurable
      (Function.uncurry (capMovingHeatGradientKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hderiv : Measurable (fun z : ℝ × ℝ =>
      deriv (fun w : ℝ => heatKernel t w) (z.1 + c * t - z.2)) := by
    simp_rw [deriv_heatKernel ht]
    unfold heatKernel
    fun_prop
  exact hratio.mul hderiv
theorem capMovingHeatGradientAbsKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) :
    Measurable
      (Function.uncurry (capMovingHeatGradientAbsKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hderiv : Measurable (fun z : ℝ × ℝ =>
      |deriv (fun w : ℝ => heatKernel t w) (z.1 + c * t - z.2)|) := by
    simp_rw [deriv_heatKernel ht]
    unfold heatKernel
    fun_prop
  exact hratio.mul hderiv
theorem capMovingHeatGradientAbsKernel_nonneg
    (eta R c t x y : ℝ) :
    0 ≤ capMovingHeatGradientAbsKernel eta R c t x y := by
  unfold capMovingHeatGradientAbsKernel
  exact mul_nonneg
    (div_nonneg (capWeightSqrt_pos eta R x).le
      (capWeightSqrt_pos eta R y).le)
    (abs_nonneg _)
theorem capMovingHeatGradientKernel_abs
    (eta R c t x y : ℝ) :
    |capMovingHeatGradientKernel eta R c t x y| =
      capMovingHeatGradientAbsKernel eta R c t x y := by
  unfold capMovingHeatGradientKernel capMovingHeatGradientAbsKernel
  rw [abs_mul, abs_of_nonneg (div_nonneg
    (capWeightSqrt_pos eta R x).le (capWeightSqrt_pos eta R y).le)]
theorem capMovingHeatGradientAbsKernel_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capMovingHeatGradientAbsKernel eta R c t x y ≤
      capHeatGradientSchurEnvelope eta c t x y := by
  unfold capMovingHeatGradientAbsKernel
  rw [← show capWeightSqrtRatio eta R x y =
      capWeightSqrt eta R x / capWeightSqrt eta R y by
    unfold capWeightSqrtRatio capWeightSqrt
    rw [Real.sqrt_div (capWeight_pos eta R x).le]]
  exact capWeightSqrtRatio_mul_movingHeatGradient_le_envelope
    heta ht R c x y
theorem capWeightSqrt_mul_movingFrameHeatOp_eq
    {t : ℝ} (_ht : 0 < t) (eta R c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    capWeightSqrt eta R x * movingFrameHeatOp c t f x =
      Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
  unfold movingFrameHeatOp wholeLineCauchyHeatOp
    modifiedSemigroup heatSemigroup
  rw [show capWeightSqrt eta R x *
      (Real.exp (-t) * ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) =
    Real.exp (-t) * (capWeightSqrt eta R x *
      ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) by ring]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold capMovingHeatKernel
  field_simp [ne_of_gt (capWeightSqrt_pos eta R y)]
theorem capWeightSqrt_mul_movingFrameHeatGradOp_eq
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    capWeightSqrt eta R x * movingFrameHeatGradOp c t f x =
      Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
  unfold movingFrameHeatGradOp wholeLineCauchyHeatGradOp
  rw [← integral_const_mul]
  calc
    (∫ y : ℝ, capWeightSqrt eta R x *
        (Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) (x + c * t) * f y))) =
      ∫ y : ℝ, Real.exp (-t) *
        (capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y)) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [deriv_heatKernel_translated_left ht]
        unfold capMovingHeatGradientKernel
        rw [deriv_heatKernel ht]
        field_simp [ne_of_gt (capWeightSqrt_pos eta R y)]
    _ = Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
      rw [integral_const_mul]
/-- Actual moving heat operator estimate in the cap-weighted raw space. -/
theorem capWeight_movingFrameHeatOp_l2_bounded
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |movingFrameHeatOp c t f x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatOp c t f x| ^ 2) ≤
        (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  have hq_meas : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hq_sq : Integrable (fun y => q y ^ 2) := by
    refine hcap.congr (Eventually.of_forall fun y => ?_)
    change capWeight eta R y * |f y| ^ 2 =
      (capWeightSqrt eta R y * f y) ^ 2
    exact (capWeightSqrt_mul_sq_eq eta R y (f y)).symm
  have hk := absKernel_l2_contraction_of_dominated_envelope
    (capMovingHeatKernel eta R c t) (capMovingHeatKernel eta R c t)
    (capHeatSchurEnvelope eta c t) q (capHeatSchurMass eta c t)
    (capHeatSchurMass_pos eta c t).le
    (capMovingHeatKernel_measurable eta R c t)
    (capMovingHeatKernel_measurable eta R c t)
    (capMovingHeatKernel_nonneg ht eta R c)
    (fun x y => abs_of_nonneg (capMovingHeatKernel_nonneg ht eta R c x y))
    (capMovingHeatKernel_le_envelope heta ht R c)
    (capHeatSchurEnvelope_measurable eta c t)
    (capHeatSchurEnvelope_nonneg ht eta c)
    (capHeatSchurEnvelope_row_integrable ht eta c)
    (capHeatSchurEnvelope_row_mass ht eta c)
    (capHeatSchurEnvelope_col_integrable ht eta c)
    (capHeatSchurEnvelope_col_mass ht eta c)
    hq_meas hq_sq
  let S : ℝ → ℝ := fun x =>
    ∫ y : ℝ, capMovingHeatKernel eta R c t x y * q y
  have hpoint : ∀ x, capWeight eta R x *
      |movingFrameHeatOp c t f x| ^ 2 =
        Real.exp (-t) ^ 2 * S x ^ 2 := by
    intro x
    rw [← capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatOp c t f x),
      capWeightSqrt_mul_movingFrameHeatOp_eq ht]
    dsimp [S, q]
    ring
  have hout : Integrable (fun x => capWeight eta R x *
      |movingFrameHeatOp c t f x| ^ 2) := by
    refine (hk.1.const_mul (Real.exp (-t) ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    change Real.exp (-t) ^ 2 * S x ^ 2 =
      capWeight eta R x * |movingFrameHeatOp c t f x| ^ 2
    exact (hpoint x).symm
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatOp c t f x| ^ 2) =
      Real.exp (-t) ^ 2 * ∫ x : ℝ, S x ^ 2 := by
        simp_rw [hpoint]
        rw [integral_const_mul]
    _ ≤ Real.exp (-t) ^ 2 *
        (capHeatSchurMass eta c t ^ 2 * ∫ y : ℝ, q y ^ 2) :=
      mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)
    _ = (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
        ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
      have hqeq : (∫ y : ℝ, q y ^ 2) =
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
        apply integral_congr_ae
        filter_upwards with y
        exact capWeightSqrt_mul_sq_eq eta R y (f y)
      rw [hqeq]
      ring
/-- Actual moving heat-gradient estimate in the cap-weighted raw space. -/
theorem capWeight_movingFrameHeatGradOp_l2_bounded
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |movingFrameHeatGradOp c t f x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatGradOp c t f x| ^ 2) ≤
        (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  have hq_meas : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hq_sq : Integrable (fun y => q y ^ 2) := by
    refine hcap.congr (Eventually.of_forall fun y => ?_)
    change capWeight eta R y * |f y| ^ 2 =
      (capWeightSqrt eta R y * f y) ^ 2
    exact (capWeightSqrt_mul_sq_eq eta R y (f y)).symm
  have hk := absKernel_l2_contraction_of_dominated_envelope
    (capMovingHeatGradientKernel eta R c t)
    (capMovingHeatGradientAbsKernel eta R c t)
    (capHeatGradientSchurEnvelope eta c t) q
    (capHeatGradientSchurMass eta c t)
    (capHeatGradientSchurMass_pos ht heta c).le
    (capMovingHeatGradientKernel_measurable ht eta R c)
    (capMovingHeatGradientAbsKernel_measurable ht eta R c)
    (capMovingHeatGradientAbsKernel_nonneg eta R c t)
    (capMovingHeatGradientKernel_abs eta R c t)
    (capMovingHeatGradientAbsKernel_le_envelope heta ht R c)
    (capHeatGradientSchurEnvelope_measurable ht eta c)
    (capHeatGradientSchurEnvelope_nonneg ht heta c)
    (capHeatGradientSchurEnvelope_row_integrable ht eta c)
    (capHeatGradientSchurEnvelope_row_mass ht eta c)
    (capHeatGradientSchurEnvelope_col_integrable ht eta c)
    (capHeatGradientSchurEnvelope_col_mass ht eta c)
    hq_meas hq_sq
  let S : ℝ → ℝ := fun x =>
    ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y * q y
  have hpoint : ∀ x, capWeight eta R x *
      |movingFrameHeatGradOp c t f x| ^ 2 =
        Real.exp (-t) ^ 2 * S x ^ 2 := by
    intro x
    rw [← capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatGradOp c t f x),
      capWeightSqrt_mul_movingFrameHeatGradOp_eq ht]
    dsimp [S, q]
    ring
  have hout : Integrable (fun x => capWeight eta R x *
      |movingFrameHeatGradOp c t f x| ^ 2) := by
    refine (hk.1.const_mul (Real.exp (-t) ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    change Real.exp (-t) ^ 2 * S x ^ 2 =
      capWeight eta R x * |movingFrameHeatGradOp c t f x| ^ 2
    exact (hpoint x).symm
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatGradOp c t f x| ^ 2) =
      Real.exp (-t) ^ 2 * ∫ x : ℝ, S x ^ 2 := by
        simp_rw [hpoint]
        rw [integral_const_mul]
    _ ≤ Real.exp (-t) ^ 2 *
        (capHeatGradientSchurMass eta c t ^ 2 * ∫ y : ℝ, q y ^ 2) :=
      mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)
    _ = (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
        ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
      have hqeq : (∫ y : ℝ, q y ^ 2) =
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
        apply integral_congr_ae
        filter_upwards with y
        exact capWeightSqrt_mul_sq_eq eta R y (f y)
      rw [hqeq]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Arbitrary spatial translation version of the same heat-convolution
identity. -/
theorem wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatOp t f (x + d) =
      wholeLineCauchyHeatOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
  congr 1
  let g : ℝ → ℝ := fun y => heatKernel t (x + d - y) * f y
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, heatKernel t (x + d - y) * f y) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  congr 2
  ring
/-- Arbitrary spatial translation also commutes with the kernel-gradient
operator. -/
theorem wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatGradOp t f (x + d) =
      wholeLineCauchyHeatGradOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatGradOp
  let g : ℝ → ℝ := fun y => Real.exp (-t) *
    (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, Real.exp (-t) *
      (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  rw [deriv_heatKernel_translated_left_global,
    deriv_heatKernel_translated_left_global]
  congr 2
  ring_nf
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
 theorem capWeighted_raw_difference_sq_integrable
    {eta R : ℝ} {u₂ u₁ : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
      (capWeightSqrt eta R x * (u₂ x - u₁ x)) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  exact (capWeightSqrt_mul_sq_eq eta R x (u₂ x - u₁ x)).symm
 theorem capWeighted_raw_difference_sq_integral_eq
    {eta R : ℝ} {u₂ u₁ : ℝ → ℝ} :
    (∫ x : ℝ, (capWeightSqrt eta R x * (u₂ x - u₁ x)) ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x =>
    capWeightSqrt_mul_sq_eq eta R x (u₂ x - u₁ x)
/-- A general cap-weighted Lipschitz multiplication estimate.  Keeping this
atom separate lets the physical and shifted reactions share the same
integrability proof. -/
theorem capWeighted_lipschitz_difference_l2_bounded
    {eta R L : ℝ} (hL : 0 ≤ L)
    {u₂ u₁ F₂ F₁ : ℝ → ℝ}
    (hF₂ : Continuous F₂) (hF₁ : Continuous F₁)
    (hpoint : ∀ x, |F₂ x - F₁ x| ≤ L * |u₂ x - u₁ x|)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
        (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2) ∧
      (∫ x : ℝ,
          (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2) ≤
        L ^ 2 * ∫ x : ℝ,
          capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  let q : ℝ → ℝ := fun x =>
    capWeightSqrt eta R x * (u₂ x - u₁ x)
  have hq : Integrable (fun x => q x ^ 2) := by
    simpa only [q] using capWeighted_raw_difference_sq_integrable hclose
  have hpoint' : ∀ x,
      |capWeightSqrt eta R x * (F₂ x - F₁ x)| ≤ L * |q x| := by
    intro x
    have hw : 0 ≤ capWeightSqrt eta R x :=
      (capWeightSqrt_pos eta R x).le
    rw [abs_mul, abs_of_nonneg hw]
    dsimp [q]
    rw [abs_mul, abs_of_nonneg hw]
    calc
      capWeightSqrt eta R x * |F₂ x - F₁ x| ≤
          capWeightSqrt eta R x * (L * |u₂ x - u₁ x|) :=
        mul_le_mul_of_nonneg_left (hpoint x) hw
      _ = L * (capWeightSqrt eta R x * |u₂ x - u₁ x|) := by ring
  have hpoint_sq : ∀ x,
      (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2 ≤
        L ^ 2 * q x ^ 2 := by
    intro x
    have hs := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hL (abs_nonneg _))).2 (hpoint' x)
    simpa [sq_abs, mul_pow] using hs
  have hdom : Integrable (fun x => L ^ 2 * q x ^ 2) :=
    hq.const_mul _
  have hout_cont : Continuous (fun x =>
      capWeightSqrt eta R x * (F₂ x - F₁ x)) :=
    (capWeightSqrt_continuous eta R).mul (hF₂.sub hF₁)
  have hout : Integrable (fun x =>
      (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2) := by
    refine Integrable.mono' hdom
      (hout_cont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ,
        (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2) ≤
        ∫ x : ℝ, L ^ 2 * q x ^ 2 :=
      integral_mono hout hdom hpoint_sq
    _ = L ^ 2 * ∫ x : ℝ, q x ^ 2 := by rw [integral_const_mul]
    _ = L ^ 2 * ∫ x : ℝ,
        capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
      rw [show (∫ x : ℝ, q x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 by
        simpa only [q] using
          (capWeighted_raw_difference_sq_integral_eq
            (eta := eta) (R := R) (u₂ := u₂) (u₁ := u₁))]
/-- The shifted reaction source used by the Henry restart is cap-weighted
`L²` bounded.  Its constant is independent of `R`. -/
theorem capWeighted_shiftedReaction_difference_l2_bounded
    (p : CMParams) {M eta R : ℝ} (hM : 0 ≤ M)
    {u₂ u₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
        capWeightedShiftedReactionDifference p eta R u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ,
          capWeightedShiftedReactionDifference p eta R u₂ u₁ x ^ 2) ≤
        (1 + reactionLip p.α M) ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  have hL : 0 ≤ 1 + reactionLip p.α M := by
    linarith [reactionLip_nonneg p.hα hM]
  have hpoint : ∀ x,
      |wholeLineCauchyShiftedReaction p u₂ x -
          wholeLineCauchyShiftedReaction p u₁ x| ≤
        (1 + reactionLip p.α M) * |u₂ x - u₁ x| := by
    intro x
    have hr := reaction_increment_abs_le p.hα hM
      (hu₁_mem x) (hu₂_mem x)
    have hsplit :
        wholeLineCauchyShiftedReaction p u₂ x -
            wholeLineCauchyShiftedReaction p u₁ x =
          (u₂ x - u₁ x) +
            (reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x)) := by
      simp only [wholeLineCauchyShiftedReaction, wholeLineLogisticSource]
      ring
    rw [hsplit]
    calc
      |(u₂ x - u₁ x) +
          (reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x))| ≤
          |u₂ x - u₁ x| +
            |reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x)| :=
        abs_add_le _ _
      _ ≤ |u₂ x - u₁ x| +
          reactionLip p.α M * |u₂ x - u₁ x| :=
        add_le_add le_rfl hr
      _ = (1 + reactionLip p.α M) * |u₂ x - u₁ x| := by ring
  have hcore := capWeighted_lipschitz_difference_l2_bounded hL
    (u₂ := u₂) (u₁ := u₁)
    (F₂ := wholeLineCauchyShiftedReaction p u₂)
    (F₁ := wholeLineCauchyShiftedReaction p u₁)
    (wholeLineCauchyShiftedReaction_continuous p hu₂.1)
    (wholeLineCauchyShiftedReaction_continuous p hu₁.1)
    hpoint hclose
  simpa only [capWeightedShiftedReactionDifference] using hcore
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem fourProfileReactionDerivativeLip_nonneg
    {alpha M : ℝ} (halpha : 1 ≤ alpha) (hM : 0 ≤ M) :
    0 ≤ fourProfileReactionDerivativeLip alpha M := by
  unfold fourProfileReactionDerivativeLip
  exact mul_nonneg (by linarith) (rpowLip_nonneg halpha hM)
theorem reaction_matched_fourPoint_quotient_abs_le
    {alpha M DU h a2 b2 a1 b1 : ℝ}
    (halpha : 1 ≤ alpha) (hM : 0 ≤ M) (hDU : 0 ≤ DU)
    (hh : h ≠ 0)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hbase_quot : |(b2 - b1) / h| ≤ DU) :
    |((reactionFun alpha a2 - reactionFun alpha b2) -
          (reactionFun alpha a1 - reactionFun alpha b1)) / h| ≤
      (reactionLip alpha M + fourProfileReactionDerivativeLip alpha M * M) *
          |((a2 - b2) - (a1 - b1)) / h| +
        fourProfileReactionDerivativeLip alpha M * DU * |a1 - b1| := by
  let f' : ℝ → ℝ := fun z => 1 - (alpha + 1) * z ^ alpha
  have hder : ∀ z ∈ Set.Icc (0 : ℝ) M,
      HasDerivAt (reactionFun alpha) (f' z) z := by
    intro z hz
    have hzpow := mul_rpow_sub_one alpha halpha hz.1
    refine (reactionFun_hasDerivAt alpha halpha z).congr_deriv ?_
    dsimp [f']
    rw [hzpow]
    ring
  have hder_bound : ∀ z ∈ Set.Icc (0 : ℝ) M,
      |f' z| ≤ reactionLip alpha M := by
    intro z hz
    have hza_nonneg : 0 ≤ z ^ alpha := Real.rpow_nonneg hz.1 alpha
    have hza_le : z ^ alpha ≤ M ^ alpha :=
      Real.rpow_le_rpow hz.1 hz.2 (by linarith)
    have hcoef : 0 ≤ alpha + 1 := by linarith
    dsimp [f']
    unfold reactionLip
    rw [abs_le]
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hza_le hcoef
      linarith
    · nlinarith [mul_nonneg hcoef hza_nonneg]
  have hpLip := rpow_m_lipschitz_on_Icc
    (m := alpha) (M := M) halpha hM
  have hpLip_real : ∀ z ∈ Set.Icc (0 : ℝ) M,
      ∀ w ∈ Set.Icc (0 : ℝ) M,
        |z ^ alpha - w ^ alpha| ≤ rpowLip alpha M * |z - w| := by
    intro z hz w hw
    have hp := hpLip.dist_le_mul z hz w hw
    rw [Real.coe_toNNReal _ (rpowLip_nonneg halpha hM)] at hp
    simpa [Real.dist_eq] using hp
  have hder_lip : ∀ z ∈ Set.Icc (0 : ℝ) M,
      ∀ w ∈ Set.Icc (0 : ℝ) M,
        |f' z - f' w| ≤
          fourProfileReactionDerivativeLip alpha M * |z - w| := by
    intro z hz w hw
    have hp := hpLip_real z hz w hw
    have hcoef : 0 ≤ alpha + 1 := by linarith
    dsimp [f']
    rw [show (1 - (alpha + 1) * z ^ alpha) -
        (1 - (alpha + 1) * w ^ alpha) =
          -(alpha + 1) * (z ^ alpha - w ^ alpha) by ring,
      abs_mul, abs_neg, abs_of_nonneg hcoef]
    unfold fourProfileReactionDerivativeLip
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hp hcoef
  exact matched_fourPoint_quotient_abs_le
    hM (reactionLip_nonneg halpha hM)
    (fourProfileReactionDerivativeLip_nonneg halpha hM) hDU hh
    ha2 hb2 ha1 hb1 hder hder_bound hder_lip hbase_quot
/-- Two-term cap-weighted `L²` lift. -/
theorem capWeighted_twoTerm_l2_bounded
    {eta R Cq C0 : ℝ} (hCq : 0 ≤ Cq) (hC0 : 0 ≤ C0)
    {q d out : ℝ → ℝ}
    (hout_cont : Continuous out)
    (hq : Integrable (fun x => capWeight eta R x * |q x| ^ 2))
    (hd : Integrable (fun x => capWeight eta R x * |d x| ^ 2))
    (hpoint : ∀ x, |out x| ≤ Cq * |q x| + C0 * |d x|) :
    Integrable (fun x => (capWeightSqrt eta R x * out x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) ≤
        2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
  let qw : ℝ → ℝ := fun x => capWeightSqrt eta R x * q x
  let dw : ℝ → ℝ := fun x => capWeightSqrt eta R x * d x
  let ow : ℝ → ℝ := fun x => capWeightSqrt eta R x * out x
  have hqw : Integrable (fun x => qw x ^ 2) := by
    refine hq.congr (Eventually.of_forall fun x => ?_)
    dsimp [qw]
    exact (capWeightSqrt_mul_sq_eq eta R x (q x)).symm
  have hdw : Integrable (fun x => dw x ^ 2) := by
    refine hd.congr (Eventually.of_forall fun x => ?_)
    dsimp [dw]
    exact (capWeightSqrt_mul_sq_eq eta R x (d x)).symm
  have how_cont : Continuous ow := by
    dsimp [ow]
    exact (capWeightSqrt_continuous eta R).mul hout_cont
  have hpoint_w : ∀ x,
      |ow x| ≤ Cq * |qw x| + C0 * |dw x| := by
    intro x
    have hw : 0 ≤ capWeightSqrt eta R x :=
      (capWeightSqrt_pos eta R x).le
    dsimp [ow, qw, dw]
    rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg hw,
      abs_mul, abs_of_nonneg hw]
    calc
      capWeightSqrt eta R x * |out x| ≤
          capWeightSqrt eta R x * (Cq * |q x| + C0 * |d x|) :=
        mul_le_mul_of_nonneg_left (hpoint x) hw
      _ = Cq * (capWeightSqrt eta R x * |q x|) +
          C0 * (capWeightSqrt eta R x * |d x|) := by ring
  have hpoint_sq : ∀ x, ow x ^ 2 ≤
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
    intro x
    have hrhs : 0 ≤ Cq * |qw x| + C0 * |dw x| :=
      add_nonneg (mul_nonneg hCq (abs_nonneg _))
        (mul_nonneg hC0 (abs_nonneg _))
    have hs := (sq_le_sq₀ (abs_nonneg _) hrhs).2 (hpoint_w x)
    calc
      ow x ^ 2 = |ow x| ^ 2 := (sq_abs _).symm
      _ ≤ (Cq * |qw x| + C0 * |dw x|) ^ 2 := hs
      _ ≤ 2 * ((Cq * |qw x|) ^ 2 + (C0 * |dw x|) ^ 2) := add_sq_le
      _ = 2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        ring
  have hdom : Integrable (fun x =>
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
    (hqw.const_mul (2 * Cq ^ 2)).add (hdw.const_mul (2 * C0 ^ 2))
  have how : Integrable (fun x => ow x ^ 2) := by
    refine Integrable.mono' hdom (how_cont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  have hqw_eq : (∫ x : ℝ, qw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |q x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (q x)
  have hdw_eq : (∫ x : ℝ, dw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |d x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨by simpa only [ow] using how, ?_⟩
  calc
    (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) =
        ∫ x : ℝ, ow x ^ 2 := by rfl
    _ ≤ ∫ x : ℝ,
        (2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
      integral_mono how hdom hpoint_sq
    _ = 2 * Cq ^ 2 * (∫ x : ℝ, qw x ^ 2) +
          2 * C0 ^ 2 * (∫ x : ℝ, dw x ^ 2) := by
      rw [integral_add (hqw.const_mul _) (hdw.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = 2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
      rw [hqw_eq, hdw_eq]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
 theorem capWeightedMovingHeat_measurable
    {eta R c t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) :
    AEStronglyMeasurable
      (fun x => capWeightSqrt eta R x *
        movingFrameHeatOp c t f x) volume := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  let J : ℝ × ℝ → ℝ := fun z =>
    capMovingHeatKernel eta R c t z.1 z.2 * q z.2
  have hq : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hJ : AEStronglyMeasurable J (volume.prod volume) := by
    exact ((capMovingHeatKernel_measurable eta R c t).aestronglyMeasurable.mul
      (hq.comp measurable_snd).aestronglyMeasurable)
  have hint : AEStronglyMeasurable
      (fun x : ℝ => ∫ y : ℝ, J (x, y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume) (f := J) hJ
  have hscaled : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-t) * ∫ y : ℝ, J (x, y)) volume :=
    hint.const_mul _
  refine hscaled.congr (Eventually.of_forall fun x => ?_)
  change (Real.exp (-t) * ∫ y : ℝ,
      capMovingHeatKernel eta R c t x y *
        (capWeightSqrt eta R y * f y)) =
    capWeightSqrt eta R x * movingFrameHeatOp c t f x
  rw [capWeightSqrt_mul_movingFrameHeatOp_eq ht]
 theorem capWeightedMovingHeatGradient_measurable
    {eta R c t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) :
    AEStronglyMeasurable
      (fun x => capWeightSqrt eta R x *
        movingFrameHeatGradOp c t f x) volume := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  let J : ℝ × ℝ → ℝ := fun z =>
    capMovingHeatGradientKernel eta R c t z.1 z.2 * q z.2
  have hq : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hJ : AEStronglyMeasurable J (volume.prod volume) := by
    exact
      ((capMovingHeatGradientKernel_measurable ht eta R c).aestronglyMeasurable.mul
        (hq.comp measurable_snd).aestronglyMeasurable)
  have hint : AEStronglyMeasurable
      (fun x : ℝ => ∫ y : ℝ, J (x, y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume) (f := J) hJ
  have hscaled : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-t) * ∫ y : ℝ, J (x, y)) volume :=
    hint.const_mul _
  refine hscaled.congr (Eventually.of_forall fun x => ?_)
  change (Real.exp (-t) * ∫ y : ℝ,
      capMovingHeatGradientKernel eta R c t x y *
        (capWeightSqrt eta R y * f y)) =
    capWeightSqrt eta R x * movingFrameHeatGradOp c t f x
  rw [capWeightSqrt_mul_movingFrameHeatGradOp_eq ht]
/-- A cap-weighted moving heat slice has an honest `L²` representative.
The norm estimate is linear in an input energy radius `B`, and its constant
is independent of the cap radius `R`. -/
theorem exists_capWeightedMovingHeatL2
    {eta t B : ℝ} (heta : 0 ≤ eta) (ht : 0 < t) (hB : 0 ≤ B)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2))
    (henergy : (∫ y : ℝ, capWeight eta R y * |f y| ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => capWeightSqrt eta R x *
          movingFrameHeatOp c t f x) ∧
      ‖Z‖ ≤ Real.exp (-t) * capHeatSchurMass eta c t * B := by
  have hop := capWeight_movingFrameHeatOp_l2_bounded
    heta ht R c hf hcap
  let g : ℝ → ℝ := fun x => capWeightSqrt eta R x *
    movingFrameHeatOp c t f x
  have hg_sq : Integrable (fun x => g x ^ 2) := by
    refine hop.1.congr (Eventually.of_forall fun x => ?_)
    dsimp [g]
    exact (capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatOp c t f x)).symm
  have hg_meas : AEStronglyMeasurable g volume :=
    capWeightedMovingHeat_measurable ht hf
  let Z := wholeLineRealL2OfSqIntegrable g hg_meas hg_sq
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae g hg_meas hg_sq, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, g x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq g hg_meas hg_sq
  have hint_eq : (∫ x : ℝ, g x ^ 2) =
      ∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatOp c t f x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x
        (movingFrameHeatOp c t f x)
  have hA : 0 ≤ Real.exp (-t) * capHeatSchurMass eta c t :=
    mul_nonneg (Real.exp_nonneg _) (capHeatSchurMass_pos eta c t).le
  have hsq : ‖Z‖ ^ 2 ≤
      (Real.exp (-t) * capHeatSchurMass eta c t * B) ^ 2 := by
    rw [hnormsq, hint_eq]
    calc
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatOp c t f x| ^ 2) ≤
          (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
            ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := hop.2
      _ ≤ (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
      _ = (Real.exp (-t) * capHeatSchurMass eta c t * B) ^ 2 := by ring
  nlinarith [norm_nonneg Z, mul_nonneg hA hB]
/-- Gradient analogue of `exists_capWeightedMovingHeatL2`.  Its Schur mass
contains the integrable `t⁻¹˲` singularity and is independent of `R`. -/
theorem exists_capWeightedMovingHeatGradientL2
    {eta t B : ℝ} (heta : 0 ≤ eta) (ht : 0 < t) (hB : 0 ≤ B)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2))
    (henergy : (∫ y : ℝ, capWeight eta R y * |f y| ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => capWeightSqrt eta R x *
          movingFrameHeatGradOp c t f x) ∧
      ‖Z‖ ≤ Real.exp (-t) * capHeatGradientSchurMass eta c t * B := by
  have hop := capWeight_movingFrameHeatGradOp_l2_bounded
    heta ht R c hf hcap
  let g : ℝ → ℝ := fun x => capWeightSqrt eta R x *
    movingFrameHeatGradOp c t f x
  have hg_sq : Integrable (fun x => g x ^ 2) := by
    refine hop.1.congr (Eventually.of_forall fun x => ?_)
    dsimp [g]
    exact (capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatGradOp c t f x)).symm
  have hg_meas : AEStronglyMeasurable g volume :=
    capWeightedMovingHeatGradient_measurable ht hf
  let Z := wholeLineRealL2OfSqIntegrable g hg_meas hg_sq
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae g hg_meas hg_sq, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, g x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq g hg_meas hg_sq
  have hint_eq : (∫ x : ℝ, g x ^ 2) =
      ∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatGradOp c t f x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x
        (movingFrameHeatGradOp c t f x)
  have hA : 0 ≤ Real.exp (-t) * capHeatGradientSchurMass eta c t :=
    mul_nonneg (Real.exp_nonneg _)
      (capHeatGradientSchurMass_pos ht heta c).le
  have hsq : ‖Z‖ ^ 2 ≤
      (Real.exp (-t) * capHeatGradientSchurMass eta c t * B) ^ 2 := by
    rw [hnormsq, hint_eq]
    calc
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatGradOp c t f x| ^ 2) ≤
          (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
            ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := hop.2
      _ ≤ (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
      _ = (Real.exp (-t) * capHeatGradientSchurMass eta c t * B) ^ 2 := by ring
  nlinarith [norm_nonneg Z, mul_nonneg hA hB]
theorem weightedMovingHeatGrowth_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    weightedMovingHeatGrowth eta c tau ≤ capMildGrowthBound eta c T := by
  unfold weightedMovingHeatGrowth capMildGrowthBound
  apply Real.exp_le_exp.mpr
  have hcoef : eta ^ 2 - c * eta ≤ eta ^ 2 + |c| * eta := by
    have hc : -c * eta ≤ |c| * eta :=
      mul_le_mul_of_nonneg_right (neg_le_abs c) heta
    linarith
  have hA : 0 ≤ eta ^ 2 + |c| * eta := by positivity
  exact (mul_le_mul_of_nonneg_right hcoef htau).trans
    (mul_le_mul_of_nonneg_left htauT hA)
theorem weightedMovingHeatGrowth_neg_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    weightedMovingHeatGrowth (-eta) c tau ≤
      capMildGrowthBound eta c T := by
  unfold weightedMovingHeatGrowth capMildGrowthBound
  apply Real.exp_le_exp.mpr
  have hcoef : (-eta) ^ 2 - c * (-eta) ≤
      eta ^ 2 + |c| * eta := by
    have hc : c * eta ≤ |c| * eta :=
      mul_le_mul_of_nonneg_right (le_abs_self c) heta
    nlinarith
  have hA : 0 ≤ eta ^ 2 + |c| * eta := by positivity
  exact (mul_le_mul_of_nonneg_right hcoef htau).trans
    (mul_le_mul_of_nonneg_left htauT hA)
/-- Uniform finite-window bound for the value-semigroup Schur mass. -/
theorem capHeatSchurMass_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    capHeatSchurMass eta c tau ≤ 2 * capMildGrowthBound eta c T := by
  unfold capHeatSchurMass
  linarith [weightedMovingHeatGrowth_le_capMildGrowthBound
      (c := c) heta htau htauT,
    weightedMovingHeatGrowth_neg_le_capMildGrowthBound
      (c := c) heta htau htauT]
/-- Uniform finite-window bound for the gradient-semigroup Schur mass,
split into its regular and inverse-square-root parts. -/
theorem capHeatGradientSchurMass_le_capMildKernel
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 < tau)
    (htauT : tau ≤ T) :
    capHeatGradientSchurMass eta c tau ≤
      2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            tau ^ (-(1 / 2 : ℝ)) := by
  let G : ℝ := capMildGrowthBound eta c T
  let b : ℝ := 1 / Real.sqrt (Real.pi * tau) + eta
  have hG₂ := weightedMovingHeatGrowth_le_capMildGrowthBound
    (c := c) heta htau.le htauT
  have hG₁ := weightedMovingHeatGrowth_neg_le_capMildGrowthBound
    (c := c) heta htau.le htauT
  have hb : 0 ≤ b := by
    dsimp [b]
    exact add_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) heta
  have hraw : capHeatGradientSchurMass eta c tau ≤ 2 * G * b := by
    unfold capHeatGradientSchurMass tiltedHeatGradientSchurMass
    dsimp only [G, b] at hG₂ hG₁ ⊢
    calc
      weightedMovingHeatGrowth eta c tau *
            (1 / Real.sqrt (Real.pi * tau) + eta) +
          weightedMovingHeatGrowth (-eta) c tau *
            (1 / Real.sqrt (Real.pi * tau) + eta) ≤
          capMildGrowthBound eta c T *
              (1 / Real.sqrt (Real.pi * tau) + eta) +
            capMildGrowthBound eta c T *
              (1 / Real.sqrt (Real.pi * tau) + eta) :=
        add_le_add (mul_le_mul_of_nonneg_right hG₂ hb)
          (mul_le_mul_of_nonneg_right hG₁ hb)
      _ = 2 * capMildGrowthBound eta c T *
          (1 / Real.sqrt (Real.pi * tau) + eta) := by ring
  have hs : 0 < Real.sqrt (Real.pi * tau) :=
    Real.sqrt_pos.mpr (by positivity)
  have hs4 : Real.sqrt (4 * Real.pi * tau) =
      2 * Real.sqrt (Real.pi * tau) := by
    rw [show 4 * Real.pi * tau = 4 * (Real.pi * tau) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hinv : 1 / Real.sqrt (Real.pi * tau) =
      (2 / Real.sqrt (4 * Real.pi)) *
        tau ^ (-(1 / 2 : ℝ)) := by
    calc
      1 / Real.sqrt (Real.pi * tau) =
          2 / Real.sqrt (4 * Real.pi * tau) := by
        rw [hs4]
        field_simp [ne_of_gt hs]
      _ = (2 / Real.sqrt (4 * Real.pi)) *
          tau ^ (-(1 / 2 : ℝ)) :=
        two_div_sqrt_four_pi_mul_eq_rpow_cauchy htau
  calc
    capHeatGradientSchurMass eta c tau ≤ 2 * G * b := hraw
    _ = 2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            tau ^ (-(1 / 2 : ℝ)) := by
      dsimp only [G, b]
      rw [hinv]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Scalar heat convolution preserves pointwise differences of BUC inputs.
This is stated at the scalar operator level to avoid the duplicate additive
instances carried by the reducible BUC submodule abbreviation. -/
theorem wholeLineCauchyHeatOp_sub_buc
    {t : ℝ} (ht : 0 < t) (u₂ u₁ : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyHeatOp t (fun y => u₂.1 y - u₁.1 y) x =
      wholeLineCauchyHeatOp t u₂.1 x -
        wholeLineCauchyHeatOp t u₁.1 x := by
  let D : WholeLineBUC := ⟨u₂.1 - u₁.1, u₂.2.sub u₁.2⟩
  have hconv := kernelConvVal_sub
    (wholeLineModifiedHeatKernel_continuous ht)
    (wholeLineModifiedHeatKernel_integrable ht) u₂.1 u₁.1 x
  have hD := kernelConvVal_wholeLineModifiedHeatKernel_eq ht D x
  have h₂ := kernelConvVal_wholeLineModifiedHeatKernel_eq ht u₂ x
  have h₁ := kernelConvVal_wholeLineModifiedHeatKernel_eq ht u₁ x
  rw [hD, h₂, h₁] at hconv
  exact hconv
/-- Scalar heat-gradient convolution preserves pointwise differences of BUC
inputs. -/
theorem wholeLineCauchyHeatGradOp_sub_buc
    {t : ℝ} (ht : 0 < t) (u₂ u₁ : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyHeatGradOp t (fun y => u₂.1 y - u₁.1 y) x =
      wholeLineCauchyHeatGradOp t u₂.1 x -
        wholeLineCauchyHeatGradOp t u₁.1 x := by
  let D : WholeLineBUC := ⟨u₂.1 - u₁.1, u₂.2.sub u₁.2⟩
  have hconv := kernelConvVal_sub
    (wholeLineModifiedHeatGradientKernel_continuous ht)
    (wholeLineModifiedHeatGradientKernel_integrable ht) u₂.1 u₁.1 x
  have hD := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht D x
  have h₂ := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht u₂ x
  have h₁ := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht u₁ x
  rw [hD, h₂, h₁] at hconv
  exact hconv
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The moving-frame heat operator commutes with a spatial translation. -/
theorem movingFrameHeatOp_eval_shift_eq_input_shift
    (c t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    movingFrameHeatOp c t f (x + d) =
      movingFrameHeatOp c t (fun y => f (y + d)) x := by
  unfold movingFrameHeatOp
  rw [show x + d + c * t = (x + c * t) + d by ring]
  exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    t d f (x + c * t)
/-- The moving-frame heat-gradient operator commutes with the same spatial
translation. -/
theorem movingFrameHeatGradOp_eval_shift_eq_input_shift
    (c t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    movingFrameHeatGradOp c t f (x + d) =
      movingFrameHeatGradOp c t (fun y => f (y + d)) x := by
  unfold movingFrameHeatGradOp
  rw [show x + d + c * t = (x + c * t) + d by ring]
  exact wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    t d f (x + c * t)
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem spatialDifferenceQuotient_movingFrameHeatOp_buc
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 x := by
  have hlin :
      wholeLineCauchyHeatBUC t ht
          (wholeLineBUCSpatialDifferenceQuotientCLM h u) =
        h⁻¹ • (wholeLineCauchyHeatBUC t ht
            (wholeLineBUCTranslate h u) -
          wholeLineCauchyHeatBUC t ht u) := by
    rw [← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply]
    change wholeLineCauchyHeatBUCCLM t ht
        (h⁻¹ • (wholeLineBUCTranslate h u - u)) = _
    rw [map_smul]
    exact congrArg (fun z : WholeLineBUC => h⁻¹ • z)
      (map_sub (wholeLineCauchyHeatBUCCLM t ht)
        (wholeLineBUCTranslate h u) u)
  have hlinval :
      wholeLineCauchyHeatOp t
          (wholeLineBUCSpatialDifferenceQuotientCLM h u).1
          (x + c * t) =
        h⁻¹ * (wholeLineCauchyHeatOp t
            (wholeLineBUCTranslate h u).1 (x + c * t) -
          wholeLineCauchyHeatOp t u.1 (x + c * t)) := by
    simpa only [wholeLineCauchyHeatBUC_apply,
      Submodule.coe_smul, Submodule.coe_sub,
      BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      congrArg (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  change spatialDifferenceQuotient h
      (movingFrameHeatOp c t u.1) x = _
  rw [spatialDifferenceQuotient,
    movingFrameHeatOp_eval_shift_eq_input_shift]
  change
    (wholeLineCauchyHeatOp t (wholeLineBUCTranslate h u).1
          (x + c * t) -
        wholeLineCauchyHeatOp t u.1 (x + c * t)) / h = _
  rw [div_eq_mul_inv]
  simpa [movingFrameHeatOp, mul_comm] using hlinval.symm
theorem spatialDifferenceQuotient_movingFrameHeatGradOp_buc
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 x := by
  have hlin :
      wholeLineCauchyHeatGradientBUC t ht
          (wholeLineBUCSpatialDifferenceQuotientCLM h u) =
        h⁻¹ • (wholeLineCauchyHeatGradientBUC t ht
            (wholeLineBUCTranslate h u) -
          wholeLineCauchyHeatGradientBUC t ht u) := by
    rw [← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply]
    change wholeLineCauchyHeatGradientBUCCLM t ht
        (h⁻¹ • (wholeLineBUCTranslate h u - u)) = _
    rw [map_smul]
    exact congrArg (fun z : WholeLineBUC => h⁻¹ • z)
      (map_sub (wholeLineCauchyHeatGradientBUCCLM t ht)
        (wholeLineBUCTranslate h u) u)
  have hlinval :
      wholeLineCauchyHeatGradOp t
          (wholeLineBUCSpatialDifferenceQuotientCLM h u).1
          (x + c * t) =
        h⁻¹ * (wholeLineCauchyHeatGradOp t
            (wholeLineBUCTranslate h u).1 (x + c * t) -
          wholeLineCauchyHeatGradOp t u.1 (x + c * t)) := by
    simpa only [wholeLineCauchyHeatGradientBUC_apply,
      Submodule.coe_smul, Submodule.coe_sub,
      BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      congrArg (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  change spatialDifferenceQuotient h
      (movingFrameHeatGradOp c t u.1) x = _
  rw [spatialDifferenceQuotient,
    movingFrameHeatGradOp_eval_shift_eq_input_shift]
  change
    (wholeLineCauchyHeatGradOp t (wholeLineBUCTranslate h u).1
          (x + c * t) -
        wholeLineCauchyHeatGradOp t u.1 (x + c * t)) / h = _
  rw [div_eq_mul_inv]
  simpa [movingFrameHeatGradOp, mul_comm] using hlinval.symm
theorem spatialDifferenceQuotient_movingFrameHeatOp
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (spatialDifferenceQuotient h u.1) x := by
  simpa only [wholeLineBUCSpatialDifferenceQuotientCLM_coe] using
    spatialDifferenceQuotient_movingFrameHeatOp_buc
      ht c h u x
theorem spatialDifferenceQuotient_movingFrameHeatGradOp
    {t : ℝ} (ht : 0 < t) (c h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    spatialDifferenceQuotient h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (spatialDifferenceQuotient h u.1) x := by
  simpa only [wholeLineBUCSpatialDifferenceQuotientCLM_coe] using
    spatialDifferenceQuotient_movingFrameHeatGradOp_buc
      ht c h u x
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
 def wholeLineBUCSpatialCutoff
    (n : ℕ) (F : WholeLineBUC) (x : ℝ) : ℝ :=
  (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator F.1 x
 theorem wholeLineBUCSpatialCutoff_aestronglyMeasurable
    (n : ℕ) (F : WholeLineBUC) :
    AEStronglyMeasurable (wholeLineBUCSpatialCutoff n F) volume := by
  exact F.1.continuous.aestronglyMeasurable.indicator measurableSet_Icc
 theorem wholeLineBUCSpatialCutoff_sq_integrable
    (n : ℕ) (F : WholeLineBUC) :
    Integrable (fun x : ℝ => wholeLineBUCSpatialCutoff n F x ^ 2) volume := by
  let A : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)
  have hbase : IntegrableOn (fun x : ℝ => F.1 x ^ 2) A volume := by
    refine Measure.integrableOn_of_bounded
      (s := A) (μ := volume) (f := fun x : ℝ => F.1 x ^ 2)
      (M := ‖F‖ ^ 2) ?_ ?_ ?_
    · simp [A, Real.volume_Icc]
    · exact F.1.continuous.pow 2 |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sq]
      exact sq_le_sq.mpr (by
        simpa only [abs_of_nonneg (norm_nonneg F)] using
          WholeLineBUC.abs_apply_le_norm F x)
  have hi := hbase.integrable_indicator measurableSet_Icc
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only [wholeLineBUCSpatialCutoff, Set.indicator_apply]
  split_ifs <;> simp
 theorem wholeLineBUCSpatialCutoff_sub_sq_integral_eq
    (n : ℕ) (F G : WholeLineBUC) :
    (∫ x : ℝ, (wholeLineBUCSpatialCutoff n F x -
        wholeLineBUCSpatialCutoff n G x) ^ 2) =
      ∫ x in Set.Icc (-(n : ℝ)) (n : ℝ), (F.1 x - G.1 x) ^ 2 := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [wholeLineBUCSpatialCutoff, Set.indicator_apply]
    split_ifs <;> simp
 theorem wholeLineBUCSpatialCutoff_sub_sq_integral_le
    (n : ℕ) (F G : WholeLineBUC) :
    (∫ x : ℝ, (wholeLineBUCSpatialCutoff n F x -
        wholeLineBUCSpatialCutoff n G x) ^ 2) ≤
      (2 * n : ℝ) * ‖F - G‖ ^ 2 := by
  rw [wholeLineBUCSpatialCutoff_sub_sq_integral_eq]
  have hcont : AEStronglyMeasurable (fun x : ℝ => (F.1 x - G.1 x) ^ 2) volume :=
    (F.1.continuous.sub G.1.continuous).pow 2 |>.aestronglyMeasurable
  have hfun : IntegrableOn (fun x : ℝ => (F.1 x - G.1 x) ^ 2)
      (Set.Icc (-(n : ℝ)) (n : ℝ)) volume := by
    refine Measure.integrableOn_of_bounded
      (s := Set.Icc (-(n : ℝ)) (n : ℝ)) (μ := volume)
      (f := fun x : ℝ => (F.1 x - G.1 x) ^ 2)
      (M := ‖F - G‖ ^ 2) ?_ hcont ?_
    · simp [Real.volume_Icc]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      have hpoint : |F.1 x - G.1 x| ≤ ‖F - G‖ := by
        exact WholeLineBUC.abs_apply_le_norm (F - G) x
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hpoint
  have hconst : IntegrableOn (fun _x : ℝ => ‖F - G‖ ^ 2)
      (Set.Icc (-(n : ℝ)) (n : ℝ)) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  calc
    (∫ x in Set.Icc (-(n : ℝ)) (n : ℝ), (F.1 x - G.1 x) ^ 2) ≤
        ∫ _x in Set.Icc (-(n : ℝ)) (n : ℝ), ‖F - G‖ ^ 2 := by
      apply setIntegral_mono_on hfun hconst
      · exact measurableSet_Icc
      · intro x hx
        have hpoint : |F.1 x - G.1 x| ≤ ‖F - G‖ := by
          exact WholeLineBUC.abs_apply_le_norm (F - G) x
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hpoint
    _ = (2 * n : ℝ) * ‖F - G‖ ^ 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [ENNReal.toReal_ofReal (by linarith :
        (0 : ℝ) ≤ (n : ℝ) - -(n : ℝ))]
      simp only [smul_eq_mul]
      ring
 theorem wholeLineBUC_norm_sub_eq_dist (F G : WholeLineBUC) :
    ‖F - G‖ = dist F G := by
  change ‖(F - G).1‖ = dist F.1 G.1
  change ‖F.1 - G.1‖ = dist F.1 G.1
  exact (dist_eq_norm F.1 G.1).symm
 theorem wholeLineRealL2Section_cutoff_continuous
    (n : ℕ) {F : ℝ → WholeLineBUC} (hF : Continuous F) :
    Continuous (wholeLineRealL2Section
      (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
      (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
      (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s))) := by
  apply wholeLineRealL2Section_continuous_of_integral_sub_sq_tendsto_zero
  intro t
  apply squeeze_zero
  · intro s
    exact integral_nonneg fun _x => sq_nonneg _
  · intro s
    exact wholeLineBUCSpatialCutoff_sub_sq_integral_le n (F s) (F t)
  · have hnorm : Tendsto (fun s => ‖F s - F t‖)
        (nhds t) (nhds 0) := by
      simpa only [wholeLineBUC_norm_sub_eq_dist, dist_self] using
        (hF.continuousAt.dist
          (continuousAt_const : ContinuousAt (fun _s : ℝ => F t) t))
    have hsq : Tendsto (fun s => ‖F s - F t‖ ^ 2)
        (nhds t) (nhds 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hnorm.pow 2
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hsq : Tendsto
        (fun s => (2 * n : ℝ) * ‖F s - F t‖ ^ 2)
        (nhds t) (nhds ((2 * n : ℝ) * 0)))
 theorem wholeLineBUCSpatialCutoff_eventually_eq
    (F : WholeLineBUC) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, wholeLineBUCSpatialCutoff n F x = F.1 x := by
  rcases exists_nat_ge |x| with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxabs : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := by
    exact ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hxabs⟩
  exact Set.indicator_of_mem hx _
 theorem wholeLineRealL2OfSqIntegrable_norm_sub_sq
    (f g : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x : ℝ => f x ^ 2) volume)
    (hg2 : Integrable (fun x : ℝ => g x ^ 2) volume) :
    ‖wholeLineRealL2OfSqIntegrable f hf_meas hf2 -
        wholeLineRealL2OfSqIntegrable g hg_meas hg2‖ ^ 2 =
      ∫ x : ℝ, (f x - g x) ^ 2 := by
  let Zf := wholeLineRealL2OfSqIntegrable f hf_meas hf2
  let Zg := wholeLineRealL2OfSqIntegrable g hg_meas hg2
  have hrep : (((Zf - Zg : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => f x - g x) := by
    filter_upwards [Lp.coeFn_sub Zf Zg,
      wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf2,
      wholeLineRealL2OfSqIntegrable_coe_ae g hg_meas hg2]
      with x hsub hf hg
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hf, hg]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zf - Zg) (Zf - Zg) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zf, Zg, pow_two] using hinner.symm
 theorem wholeLineRealL2Section_cutoff_tendsto
    {F : ℝ → WholeLineBUC}
    (hF2 : ∀ s, Integrable (fun x : ℝ => F s |>.1 x ^ 2) volume)
    (s : ℝ) :
    Tendsto
      (fun n => wholeLineRealL2Section
        (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s)
      atTop
      (nhds (wholeLineRealL2Section
        (fun s x => F s |>.1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2 s)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hint : Tendsto
      (fun n => ∫ x : ℝ,
        (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2)
      atTop (nhds 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun n x =>
        (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2)
      (f := fun _x : ℝ => 0)
      (fun x : ℝ => (F s).1 x ^ 2)
      (fun n => by
        exact (((wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s)).sub
          (F s).1.continuous.aestronglyMeasurable).pow 2))
      (hF2 s)
      (fun n => Eventually.of_forall fun x => by
        change |(wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2| ≤
          (F s).1 x ^ 2
        rw [abs_sq]
        by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
        · rw [wholeLineBUCSpatialCutoff, Set.indicator_of_mem hx]
          simpa using sq_nonneg ((F s).1 x)
        · rw [wholeLineBUCSpatialCutoff, Set.indicator_of_notMem hx]
          simp)
      (Eventually.of_forall fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [wholeLineBUCSpatialCutoff_eventually_eq (F s) x]
          with n hn
        rw [hn, sub_self, zero_pow (by norm_num : 2 ≠ 0)])
    simpa only [integral_zero] using hdom
  have hsq : Tendsto
      (fun n => ‖wholeLineRealL2Section
          (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => (F s).1 x)
          (fun s => (F s).1.continuous.aestronglyMeasurable)
          hF2 s‖ ^ 2) atTop (nhds 0) := by
    have heq : ∀ n,
        ‖wholeLineRealL2Section
            (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
            (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
            (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
          wholeLineRealL2Section
            (fun s x => (F s).1 x)
            (fun s => (F s).1.continuous.aestronglyMeasurable)
            hF2 s‖ ^ 2 =
          ∫ x : ℝ,
            (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2 := by
      intro n
      exact wholeLineRealL2OfSqIntegrable_norm_sub_sq
        _ _ _ _ _ _
    exact hint.congr' (Eventually.of_forall fun n => (heq n).symm)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hsqrt' : Tendsto
      (fun n => Real.sqrt (‖wholeLineRealL2Section
          (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => (F s).1 x)
          (fun s => (F s).1.continuous.aestronglyMeasurable)
          hF2 s‖ ^ 2)) atTop (nhds 0) := by
    have hsimpa := hsqrt; simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
  exact hsqrt'.congr' (Eventually.of_forall fun n => by
    rw [Real.sqrt_sq (norm_nonneg _)])
/-- A continuous BUC-valued history with square-integrable slices has a
canonical strongly measurable `L²(ℝ)` history.  No `L²` continuity in time is
assumed: compact spatial cutoffs provide measurable approximants. -/
theorem wholeLineRealL2Section_aestronglyMeasurable_of_continuous_buc
    {F : ℝ → WholeLineBUC} (hF : Continuous F)
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume) :
    AEStronglyMeasurable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) volume := by
  have hmeas : ∀ n, StronglyMeasurable
      (wholeLineRealL2Section
        (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s))) := fun n =>
    (wholeLineRealL2Section_cutoff_continuous n hF).stronglyMeasurable
  exact (stronglyMeasurable_of_tendsto atTop hmeas
    (tendsto_pi_nhds.2 fun s => wholeLineRealL2Section_cutoff_tendsto hF2 s)).aestronglyMeasurable
 theorem wholeLineRealL2Section_cutoff_continuousOn_Iio
    (n : ℕ) {F : ℝ → WholeLineBUC} {T : ℝ}
    (hF : ContinuousOn F (Set.Iio T)) :
    ContinuousOn (wholeLineRealL2Section
      (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
      (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
      (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)))
      (Set.Iio T) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hint : Tendsto
      (fun s => ∫ x : ℝ,
        (wholeLineBUCSpatialCutoff n (F s) x -
          wholeLineBUCSpatialCutoff n (F t) x) ^ 2)
      (nhdsWithin t (Set.Iio T)) (nhds 0) := by
    apply squeeze_zero
    · intro s
      exact integral_nonneg fun _x => sq_nonneg _
    · intro s
      exact wholeLineBUCSpatialCutoff_sub_sq_integral_le n (F s) (F t)
    · have hdist : Tendsto (fun s => dist (F s) (F t))
          (nhdsWithin t (Set.Iio T)) (nhds 0) := by
        simpa only [dist_self] using
          ((hF t ht).dist (continuousWithinAt_const :
            ContinuousWithinAt (fun _s : ℝ => F t) (Set.Iio T) t))
      have hnorm : Tendsto (fun s => ‖F s - F t‖)
          (nhdsWithin t (Set.Iio T)) (nhds 0) := by
        simpa only [wholeLineBUC_norm_sub_eq_dist] using hdist
      have hsq : Tendsto (fun s => ‖F s - F t‖ ^ 2)
          (nhdsWithin t (Set.Iio T)) (nhds 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hnorm.pow 2
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul hsq : Tendsto
          (fun s => (2 * n : ℝ) * ‖F s - F t‖ ^ 2)
          (nhdsWithin t (Set.Iio T)) (nhds ((2 * n : ℝ) * 0)))
  have hsq : Tendsto
      (fun s => ‖wholeLineRealL2Section
        (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) t‖ ^ 2)
      (nhdsWithin t (Set.Iio T)) (nhds 0) := by
    simpa only [wholeLineRealL2Section_norm_sub_sq] using hint
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hsqrt' : Tendsto
      (fun s => Real.sqrt (‖wholeLineRealL2Section
        (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) t‖ ^ 2))
      (nhdsWithin t (Set.Iio T)) (nhds 0) := by
    have hsimpa := hsqrt; simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
  exact hsqrt'.congr' (Eventually.of_forall fun s => by
    rw [Real.sqrt_sq (norm_nonneg _)])
/-- Local version for positive-lag Duhamel histories.  Continuity is needed
only before the terminal time; the terminal singular slice is not included
in the restricted measure. -/
theorem wholeLineRealL2Section_aestronglyMeasurableOn_Iio_of_continuousOn_buc
    {t : ℝ} {F : ℝ → WholeLineBUC} (hF : ContinuousOn F (Set.Iio t))
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume) :
    AEStronglyMeasurable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) (volume.restrict (Set.Iio t)) := by
  let Z : ℝ → WholeLineRealL2 := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable) hF2
  let Zn : ℕ → ℝ → WholeLineRealL2 := fun n => wholeLineRealL2Section
    (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
    (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
    (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s))
  have hmeas : ∀ n, AEStronglyMeasurable (Zn n)
      (volume.restrict (Set.Iio t)) := fun n =>
    (wholeLineRealL2Section_cutoff_continuousOn_Iio n hF).aestronglyMeasurable
      measurableSet_Iio
  have hlim : ∀ s, Tendsto (fun n => Zn n s) atTop (nhds (Z s)) := by
    intro s
    exact wholeLineRealL2Section_cutoff_tendsto hF2 s
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas
    (Eventually.of_forall hlim)
/-- Totalize a positive-lag `L²` history by zero at and after its terminal
time.  The result is globally strongly measurable, hence usable directly in
an interval integral. -/
theorem wholeLineRealL2Section_Iio_totalized_aestronglyMeasurable
    {t : ℝ} {F : ℝ → WholeLineBUC} (hF : ContinuousOn F (Set.Iio t))
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume) :
    AEStronglyMeasurable
      (fun s => if s < t then
        wholeLineRealL2Section
          (fun q x => (F q).1 x)
          (fun q => (F q).1.continuous.aestronglyMeasurable)
          hF2 s
        else 0) volume := by
  let Z : ℝ → WholeLineRealL2 := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable) hF2
  have hZIio : AEStronglyMeasurable Z (volume.restrict (Set.Iio t)) :=
    wholeLineRealL2Section_aestronglyMeasurableOn_Iio_of_continuousOn_buc hF hF2
  have hind : AEStronglyMeasurable ((Set.Iio t).indicator Z) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hZIio
  exact hind.congr (Eventually.of_forall fun s => by
    simp only [Set.indicator_apply, Set.mem_Iio]
    split_ifs <;> rfl)
/-- Interval-integrability of the totalized history from an explicit scalar
majorant. -/
theorem wholeLineRealL2Section_Iio_totalized_intervalIntegrable_of_majorant
    {t : ℝ} (ht : 0 ≤ t)
    {F : ℝ → WholeLineBUC} (hF : ContinuousOn F (Set.Iio t))
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume)
    {q : ℝ → ℝ} (hq_int : IntervalIntegrable q volume 0 t)
    (hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ q s)
    (hmajor : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t →
      ‖wholeLineRealL2Section
        (fun q x => (F q).1 x)
        (fun q => (F q).1.continuous.aestronglyMeasurable)
        hF2 s‖ ≤ q s) :
    IntervalIntegrable
      (fun s => if s < t then
        wholeLineRealL2Section
          (fun q x => (F q).1 x)
          (fun q => (F q).1.continuous.aestronglyMeasurable)
          hF2 s
        else 0) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hq_int ⊢
  apply Integrable.mono' hq_int
  · exact (wholeLineRealL2Section_Iio_totalized_aestronglyMeasurable
      hF hF2).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    split_ifs with hst
    · exact hmajor s hs hst
    · simpa using hq_nonneg s hs
/-- A Bochner-integrable BUC history is jointly locally integrable after
spatial restriction to any finite-measure set.  This is the concrete
product-integrability input needed by the canonical `L²` Fubini bridge. -/
theorem wholeLineBUCHistory_local_prod_integrable
    {μ : Measure ℝ} [SFinite μ]
    {F : ℝ → WholeLineBUC}
    (hFmeas : AEStronglyMeasurable F μ)
    (hFnorm : Integrable (fun s => ‖F s‖) μ)
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAfin : (volume : Measure ℝ) A < ⊤) :
    Integrable
      (fun z : ℝ × ℝ => A.indicator (F z.1).1 z.2)
      (μ.prod volume) := by
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  let raw : ℝ × ℝ → ℝ := fun z => (F z.1).1 z.2
  have hraw : AEStronglyMeasurable raw (μ.prod volume) := by
    have hamb : AEStronglyMeasurable
        (fun z : ℝ × ℝ => (F z.1).1) (μ.prod volume) :=
      wholeLineBUCSubmodule.subtypeL.continuous.comp_aestronglyMeasurable
        hFmeas.comp_fst
    exact continuous_eval.comp_aestronglyMeasurable
      (hamb.prodMk measurable_snd.aestronglyMeasurable)
  have hS : MeasurableSet S := hA.preimage measurable_snd
  have htarget : AEStronglyMeasurable
      (fun z : ℝ × ℝ => A.indicator (F z.1).1 z.2)
      (μ.prod volume) := by
    have hi := hraw.indicator hS
    refine hi.congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z.2 ∈ A
    · simp [S, raw, hz]
    · simp [S, raw, hz]
  let oneA : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have honeA : Integrable oneA volume := by
    exact (integrableOn_const hAfin.ne).integrable_indicator hA
  have hmajor : Integrable
      (fun z : ℝ × ℝ => ‖F z.1‖ * oneA z.2)
      (μ.prod volume) := hFnorm.mul_prod honeA
  refine Integrable.mono' hmajor htarget ?_
  exact Eventually.of_forall fun z => by
    by_cases hz : z.2 ∈ A
    · simp only [Set.indicator_of_mem hz, oneA, Real.norm_eq_abs, mul_one]
      exact WholeLineBUC.abs_apply_le_norm (F z.1) z.2
    · simp [oneA, hz]
/-- The Bochner integral of a canonical square-integrable BUC history has
the expected pointwise representative.  Only BUC-history integrability and
slice `L²` membership are used; no global spatial `L¹` assumption appears. -/
theorem wholeLineRealL2_intervalIntegral_coe_ae_of_buc_history
    {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → WholeLineBUC}
    (hFmeas : AEStronglyMeasurable F
      (volume.restrict (Set.Ioc a b)))
    (hFnorm : Integrable (fun s => ‖F s‖)
      (volume.restrict (Set.Ioc a b)))
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume)
    (hZint : IntervalIntegrable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) volume a b) :
    ((((∫ s in a..b, wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2 s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in a..b, (F s).1 x) := by
  apply wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    hab hZint
  · exact Eventually.of_forall fun s =>
      wholeLineRealL2Section_coe_ae
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2 s
  · intro A hA hAfin
    exact wholeLineBUCHistory_local_prod_integrable
      hFmeas hFnorm A hA hAfin
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capShiftedReactionSpatialDQSelfConst_nonneg
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ capShiftedReactionSpatialDQSelfConst p M := by
  unfold capShiftedReactionSpatialDQSelfConst
  have hr := reactionLip_nonneg p.hα hM
  have hd := fourProfileReactionDerivativeLip_nonneg p.hα hM
  positivity
theorem capShiftedReactionSpatialDQValueConst_nonneg
    (p : CMParams) {M eta DU : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (hDU : 0 ≤ DU) :
    0 ≤ capShiftedReactionSpatialDQValueConst p M eta DU := by
  unfold capShiftedReactionSpatialDQValueConst
  exact add_nonneg
    (mul_nonneg (capShiftedReactionSpatialDQSelfConst_nonneg p hM) heta)
    (mul_nonneg
      (fourProfileReactionDerivativeLip_nonneg p.hα hM) hDU)
/-- Matched four-profile difference quotient for the full shifted reaction.
The raw conjugated quotient is the self field; the wave quotient appears only
through its pointwise logarithmic-derivative bound. -/
theorem capWeight_wholeLineShiftedReactionDifference_spatialDQ_l2_bounded
    (p : CMParams) {M eta R h DU : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (hDU : 0 ≤ DU) (hh : h ≠ 0)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hU_quot : ∀ x, |spatialDifferenceQuotient h U x| ≤ DU)
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * (u x - U x) +
        spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2))
    (hvalue : Integrable (fun x => capWeight eta R x *
      |u x - U x| ^ 2)) :
    let LQ := capShiftedReactionSpatialDQSelfConst p M
    let CQ := capShiftedReactionSpatialDQValueConst p M eta DU
    Integrable (fun x => capWeight eta R x *
      |spatialDifferenceQuotient h
        (fun y => wholeLineCauchyShiftedReaction p u y -
          wholeLineCauchyShiftedReaction p U y) x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h
          (fun y => wholeLineCauchyShiftedReaction p u y -
            wholeLineCauchyShiftedReaction p U y) x| ^ 2) ≤
        2 * LQ ^ 2 *
          (∫ x : ℝ, capWeight eta R x *
            |eta * (u x - U x) +
              spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) +
        2 * CQ ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by
  dsimp only
  let w : ℝ → ℝ := fun x => u x - U x
  let q : ℝ → ℝ := fun x => eta * w x + spatialDifferenceQuotient h w x
  let out : ℝ → ℝ := spatialDifferenceQuotient h
    (fun y => wholeLineCauchyShiftedReaction p u y -
      wholeLineCauchyShiftedReaction p U y)
  let LQ : ℝ := capShiftedReactionSpatialDQSelfConst p M
  let CQ : ℝ := capShiftedReactionSpatialDQValueConst p M eta DU
  have hw_cont : Continuous w := hu.1.sub hU.1
  have hshift_cont_u : Continuous (wholeLineCauchyShiftedReaction p u) :=
    hu.1.add (wholeLineLogisticSource_continuous p hu.1)
  have hshift_cont_U : Continuous (wholeLineCauchyShiftedReaction p U) :=
    hU.1.add (wholeLineLogisticSource_continuous p hU.1)
  have hout_cont : Continuous out := by
    dsimp only [out, spatialDifferenceQuotient]
    exact ((((hshift_cont_u.sub hshift_cont_U).comp
      (continuous_id.add continuous_const)).sub
        (hshift_cont_u.sub hshift_cont_U))).div_const h
  have hLQ : 0 ≤ LQ := by
    exact capShiftedReactionSpatialDQSelfConst_nonneg p hM
  have hCQ : 0 ≤ CQ := by
    exact capShiftedReactionSpatialDQValueConst_nonneg p hM heta hDU
  have hpoint : ∀ x, |out x| ≤ LQ * |q x| + CQ * |w x| := by
    intro x
    let a2 := u (x + h)
    let b2 := U (x + h)
    let a1 := u x
    let b1 := U x
    let dw := ((a2 - b2) - (a1 - b1)) / h
    let rr := ((reactionFun p.α a2 - reactionFun p.α b2) -
      (reactionFun p.α a1 - reactionFun p.α b1)) / h
    have hbase : |(b2 - b1) / h| ≤ DU := by
      simpa only [b2, b1, spatialDifferenceQuotient] using hU_quot x
    have hrr := reaction_matched_fourPoint_quotient_abs_le
      p.hα hM hDU hh (hu_mem (x + h)) (hU_mem (x + h))
      (hu_mem x) (hU_mem x) hbase
    have hdw : dw = spatialDifferenceQuotient h w x := by
      dsimp only [dw, a2, b2, a1, b1, w, spatialDifferenceQuotient]
    have hqeq : q x = eta * w x + dw := by
      rw [hdw]
    have hdw_abs : |dw| ≤ |q x| + eta * |w x| := by
      have heq : dw = q x - eta * w x := by linarith [hqeq]
      rw [heq]
      calc
        |q x - eta * w x| ≤ |q x| + |eta * w x| := abs_sub _ _
        _ = |q x| + eta * |w x| := by
          rw [abs_mul, abs_of_nonneg heta]
    have hout_eq : out x = dw + rr := by
      dsimp only [out, spatialDifferenceQuotient, dw, rr, a2, b2, a1, b1,
        wholeLineCauchyShiftedReaction, wholeLineLogisticSource]
      ring
    have hrr' : |rr| ≤
        (reactionLip p.α M +
          fourProfileReactionDerivativeLip p.α M * M) * |dw| +
        fourProfileReactionDerivativeLip p.α M * DU * |w x| := by
      simpa only [rr, dw, a2, b2, a1, b1, w] using hrr
    rw [hout_eq]
    calc
      |dw + rr| ≤ |dw| + |rr| := abs_add_le _ _
      _ ≤ |dw| +
          ((reactionLip p.α M +
            fourProfileReactionDerivativeLip p.α M * M) * |dw| +
          fourProfileReactionDerivativeLip p.α M * DU * |w x|) :=
        add_le_add le_rfl hrr'
      _ = LQ * |dw| +
          fourProfileReactionDerivativeLip p.α M * DU * |w x| := by
        dsimp only [LQ, capShiftedReactionSpatialDQSelfConst]
        ring
      _ ≤ LQ * (|q x| + eta * |w x|) +
          fourProfileReactionDerivativeLip p.α M * DU * |w x| :=
        add_le_add (mul_le_mul_of_nonneg_left hdw_abs hLQ) le_rfl
      _ = LQ * |q x| + CQ * |w x| := by
        dsimp only [CQ, capShiftedReactionSpatialDQValueConst]
        ring
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) hLQ hCQ hout_cont
    (by simpa only [q, w] using hraw)
    (by simpa only [w] using hvalue) hpoint
  refine ⟨?_, ?_⟩
  · refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x (out x)
  · calc
      (∫ x : ℝ, capWeight eta R x * |out x| ^ 2) =
          ∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          (capWeightSqrt_mul_sq_eq eta R x (out x)).symm
      _ ≤ 2 * LQ ^ 2 *
          (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * CQ ^ 2 *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := hcore.2
      _ = _ := by rfl
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyFluxSourceTrajectory_eq_physical_of_strip
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M)
    (s : ℝ) :
    (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 =
      wholeLineChemotaxisFlux p
        (wholeLineBUCTrajectoryExtend hT U s).1 := by
  change wholeLineCauchyTruncatedFlux p M
      (wholeLineBUCTrajectoryExtend hT U s).1 = _
  apply wholeLineCauchyTruncatedFlux_eq_of_mem_Icc p hM
  intro x
  exact hstrip (Set.projIcc 0 T hT s) x
theorem wholeLineCauchyReactionSourceTrajectory_eq_physical_of_strip
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M)
    (s : ℝ) :
    (wholeLineCauchyReactionSourceTrajectory p hM hT U s).1 =
      wholeLineCauchyShiftedReaction p
        (wholeLineBUCTrajectoryExtend hT U s).1 := by
  change wholeLineCauchyTruncatedReaction p M
      (wholeLineBUCTrajectoryExtend hT U s).1 = _
  apply wholeLineCauchyTruncatedReaction_eq_of_mem_Icc p hM
  intro x
  exact hstrip (Set.projIcc 0 T hT s) x
theorem wholeLineCauchyCoMovingFluxSource_eq_physical_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingFluxSource p c hM hT U s =
      fun x => wholeLineChemotaxisFlux p
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s) := by
  funext x
  unfold wholeLineCauchyCoMovingFluxSource
  rw [wholeLineCauchyFluxSourceTrajectory_eq_physical_of_strip
    p hM hT U hstrip s]
theorem wholeLineCauchyCoMovingReactionSource_eq_physical_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingReactionSource p c hM hT U s =
      fun x => wholeLineCauchyShiftedReaction p
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s) := by
  funext x
  unfold wholeLineCauchyCoMovingReactionSource
  rw [wholeLineCauchyReactionSourceTrajectory_eq_physical_of_strip
    p hM hT U hstrip s]
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The conjugated raw quotient commutes with the moving value heat flow. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatOp_buc
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    eta * movingFrameHeatOp c t u.1 x +
        spatialDifferenceQuotient h
          (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (fun y => eta * u.1 y + spatialDifferenceQuotient h u.1 y) x := by
  rw [spatialDifferenceQuotient_movingFrameHeatOp ht c h u x]
  let q : WholeLineBUC := wholeLineBUCSpatialDifferenceQuotientCLM h u
  have hlin : wholeLineCauchyHeatBUC t ht (eta • u + q) =
      eta • wholeLineCauchyHeatBUC t ht u +
        wholeLineCauchyHeatBUC t ht q := by
    rw [← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply,
      ← wholeLineCauchyHeatBUCCLM_apply]
    exact (wholeLineCauchyHeatBUCCLM t ht).map_add (eta • u) q |>.trans
      (congrArg (fun z => z + wholeLineCauchyHeatBUCCLM t ht q)
        ((wholeLineCauchyHeatBUCCLM t ht).map_smul eta u))
  have hpoint := congrArg
    (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  have hq : q.1 = spatialDifferenceQuotient h u.1 := by
    exact wholeLineBUCSpatialDifferenceQuotientCLM_coe h u
  change eta * wholeLineCauchyHeatOp t u.1 (x + c * t) +
      wholeLineCauchyHeatOp t (spatialDifferenceQuotient h u.1)
        (x + c * t) = _
  have hsimpa := hpoint.symm; simp only [movingFrameHeatOp, wholeLineCauchyHeatBUC_apply,
    Submodule.coe_add, Submodule.coe_smul,
    BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
    Pi.add_apply, smul_eq_mul, q, hq] at hsimpa ⊢; exact hsimpa
/-- The conjugated raw quotient commutes with the moving heat-gradient
flow. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatGradOp_buc
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    eta * movingFrameHeatGradOp c t u.1 x +
        spatialDifferenceQuotient h
          (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (fun y => eta * u.1 y + spatialDifferenceQuotient h u.1 y) x := by
  rw [spatialDifferenceQuotient_movingFrameHeatGradOp ht c h u x]
  let q : WholeLineBUC := wholeLineBUCSpatialDifferenceQuotientCLM h u
  have hlin : wholeLineCauchyHeatGradientBUC t ht (eta • u + q) =
      eta • wholeLineCauchyHeatGradientBUC t ht u +
        wholeLineCauchyHeatGradientBUC t ht q := by
    rw [← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply,
      ← wholeLineCauchyHeatGradientBUCCLM_apply]
    exact (wholeLineCauchyHeatGradientBUCCLM t ht).map_add (eta • u) q |>.trans
      (congrArg (fun z => z + wholeLineCauchyHeatGradientBUCCLM t ht q)
        ((wholeLineCauchyHeatGradientBUCCLM t ht).map_smul eta u))
  have hpoint := congrArg
    (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  have hq : q.1 = spatialDifferenceQuotient h u.1 := by
    exact wholeLineBUCSpatialDifferenceQuotientCLM_coe h u
  change eta * wholeLineCauchyHeatGradOp t u.1 (x + c * t) +
      wholeLineCauchyHeatGradOp t (spatialDifferenceQuotient h u.1)
        (x + c * t) = _
  have hsimpa := hpoint.symm; simp only [movingFrameHeatGradOp,
    wholeLineCauchyHeatGradientBUC_apply,
    Submodule.coe_add, Submodule.coe_smul,
    BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
    Pi.add_apply, smul_eq_mul, q, hq] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightSqrtMulBUC_dist_le
    (eta R : ℝ) (heta : 0 ≤ eta) (u v : WholeLineBUC) :
    dist (capWeightSqrtMulBUC eta R heta u)
        (capWeightSqrtMulBUC eta R heta v) ≤
      Real.exp (eta * R) * dist u v := by
  change dist
      (capWeightSqrtMulBUC eta R heta u).1
      (capWeightSqrtMulBUC eta R heta v).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |capWeightSqrt eta R x * u.1 x -
      capWeightSqrt eta R x * v.1 x| ≤ _
  rw [← mul_sub, abs_mul]
  have hpoint : |u.1 x - v.1 x| ≤ dist u v := by
    change dist (u.1 x) (v.1 x) ≤ dist u.1 v.1
    exact BoundedContinuousFunction.dist_coe_le_dist x
  exact mul_le_mul
    (by
      rw [abs_of_pos (capWeightSqrt_pos eta R x)]
      exact capWeightSqrt_le_plateau eta R x)
    hpoint (abs_nonneg _) (Real.exp_pos _).le
theorem capWeightSqrtMulBUC_lipschitz
    (eta R : ℝ) (heta : 0 ≤ eta) :
    LipschitzWith (Real.toNNReal (Real.exp (eta * R)))
      (capWeightSqrtMulBUC eta R heta) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact capWeightSqrtMulBUC_dist_le eta R heta u v
theorem wholeLineBUCTranslate_lipschitz_prime
    (a : ℝ) :
    LipschitzWith 1 (wholeLineBUCTranslate a) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  simpa only [NNReal.coe_one, one_mul] using
    wholeLineBUCTranslate_dist_le_prime a u v
theorem wholeLineBUCPointwiseSub_dist_le
    (u₂ u₁ v₂ v₁ : WholeLineBUC) :
    dist (wholeLineBUCPointwiseSub u₂ u₁)
        (wholeLineBUCPointwiseSub v₂ v₁) ≤
      dist u₂ v₂ + dist u₁ v₁ := by
  change dist (wholeLineBUCPointwiseSub u₂ u₁).1
      (wholeLineBUCPointwiseSub v₂ v₁).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤ _
  calc
    |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤
        |u₂.1 x - v₂.1 x| + |u₁.1 x - v₁.1 x| := by
      rw [show (u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x) =
        (u₂.1 x - v₂.1 x) - (u₁.1 x - v₁.1 x) by ring]
      exact abs_sub _ _
    _ ≤ dist u₂ v₂ + dist u₁ v₁ := by
      apply add_le_add
      · change dist (u₂.1 x) (v₂.1 x) ≤ dist u₂.1 v₂.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
      · change dist (u₁.1 x) (v₁.1 x) ≤ dist u₁.1 v₁.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
theorem wholeLineBUCPointwiseSub_continuousOn
    {f g : ℝ → WholeLineBUC} {S : Set ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s => wholeLineBUCPointwiseSub (f s) (g s)) S := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  obtain ⟨δf, hδf, hfmod⟩ := (Metric.continuousWithinAt_iff.mp (hf s hs))
    (eps / 2) (by linarith)
  obtain ⟨δg, hδg, hgmod⟩ := (Metric.continuousWithinAt_iff.mp (hg s hs))
    (eps / 2) (by linarith)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro y hyS hys
  have hfy := hfmod hyS (lt_of_lt_of_le hys (min_le_left _ _))
  have hgy := hgmod hyS (lt_of_lt_of_le hys (min_le_right _ _))
  exact lt_of_le_of_lt
    (wholeLineBUCPointwiseSub_dist_le (f y) (g y) (f s) (g s))
    (by linarith)
theorem capWeightSqrtMulBUC_norm_le
    (eta R : ℝ) (heta : 0 ≤ eta) (u : WholeLineBUC) :
    ‖capWeightSqrtMulBUC eta R heta u‖ ≤
      Real.exp (eta * R) * ‖u‖ := by
  change ‖(capWeightSqrtMulBUC eta R heta u).1‖ ≤ _
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg u))).2
  intro x
  change |capWeightSqrt eta R x * u.1 x| ≤ Real.exp (eta * R) * ‖u‖
  rw [abs_mul]
  exact mul_le_mul
    (by
      rw [abs_of_pos (capWeightSqrt_pos eta R x)]
      exact capWeightSqrt_le_plateau eta R x)
    (WholeLineBUC.abs_apply_le_norm u x)
    (abs_nonneg _) (Real.exp_pos _).le
theorem wholeLineBUCTranslate_norm_le_prime
    (a : ℝ) (u : WholeLineBUC) :
    ‖wholeLineBUCTranslate a u‖ ≤ ‖u‖ := by
  change ‖(wholeLineBUCTranslate a u).1‖ ≤ ‖u.1‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg u.1)).2
  intro x
  exact WholeLineBUC.abs_apply_le_norm u (x + a)
theorem wholeLineBUCPointwiseSub_norm_le_dist
    (u v : WholeLineBUC) :
    ‖wholeLineBUCPointwiseSub u v‖ ≤ dist u v := by
  change ‖(wholeLineBUCPointwiseSub u v).1‖ ≤ dist u.1 v.1
  apply (BoundedContinuousFunction.norm_le dist_nonneg).2
  intro x
  change |u.1 x - v.1 x| ≤ dist u.1 v.1
  exact BoundedContinuousFunction.dist_coe_le_dist
    (f := u.1) (g := v.1) (x : ℝ)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem matchedFluxQuotientQSquareConstant_nonneg
    (p : CMParams) (M eta : ℝ) :
    0 ≤ matchedFluxQuotientQSquareConstant p M eta := by
  simp only [matchedFluxQuotientQSquareConstant]
  positivity
theorem matchedFluxQuotientWSquareConstant_nonneg
    (p : CMParams) (M Brel DU eta h : ℝ) :
    0 ≤ matchedFluxQuotientWSquareConstant p M Brel DU eta h := by
  simp only [matchedFluxQuotientWSquareConstant]
  positivity
theorem capWeightedFluxSquareConstant_nonneg
    (p : CMParams) (M eta : ℝ) :
    0 ≤ capWeightedFluxSquareConstant p M eta := by
  unfold capWeightedFluxSquareConstant
  positivity
/-- Continuity of the physical flux on a bounded physical strip. -/
theorem wholeLineChemotaxisFlux_continuous_of_Icc
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M) :
    Continuous (wholeLineChemotaxisFlux p u) := by
  unfold wholeLineChemotaxisFlux
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  exact (hu.1.rpow_const (fun _ => Or.inr hm0)).mul
    ((frozenElliptic_deriv_lipschitz_of_Icc
      p hM hu hu_mem).continuous)
/-- The conjugated raw spatial quotient of the genuine matched shifted
reaction is controlled by the same two perturbation energies as the flux
leg. -/
theorem capWeight_genuineShiftedReactionDifference_rawSpatialDQ_l2_bounded
    (p : CMParams) {M eta R h DU : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (hDU : 0 ≤ DU) (hh : h ≠ 0)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hU_quot : ∀ x, |spatialDifferenceQuotient h U x| ≤ DU)
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * (u x - U x) +
        spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2)) :
    let F := fun y => wholeLineCauchyShiftedReaction p u y -
      wholeLineCauchyShiftedReaction p U y
    Integrable (fun x => capWeight eta R x *
        |eta * F x + spatialDifferenceQuotient h F x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |eta * F x + spatialDifferenceQuotient h F x| ^ 2) ≤
        matchedShiftedReactionRawQSquareConstant p M *
          (∫ x : ℝ, capWeight eta R x *
            |eta * (u x - U x) +
              spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) +
        matchedShiftedReactionRawWSquareConstant p M eta DU *
          ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by
  dsimp only
  let w : ℝ → ℝ := fun x => u x - U x
  let q : ℝ → ℝ := fun x => eta * w x + spatialDifferenceQuotient h w x
  let F : ℝ → ℝ := fun y => wholeLineCauchyShiftedReaction p u y -
    wholeLineCauchyShiftedReaction p U y
  let D : ℝ → ℝ := spatialDifferenceQuotient h F
  let Fq : ℝ → ℝ := fun x => eta * F x + D x
  let IW : ℝ := ∫ x : ℝ, capWeight eta R x * |w x| ^ 2
  let IQ : ℝ := ∫ x : ℝ, capWeight eta R x * |q x| ^ 2
  let ID : ℝ := ∫ x : ℝ, capWeight eta R x * |D x| ^ 2
  let IF : ℝ := ∫ x : ℝ, capWeight eta R x * |F x| ^ 2
  let LQ : ℝ := capShiftedReactionSpatialDQSelfConst p M
  let CQ : ℝ := capShiftedReactionSpatialDQValueConst p M eta DU
  let LF : ℝ := 1 + reactionLip p.α M
  have hD := capWeight_wholeLineShiftedReactionDifference_spatialDQ_l2_bounded
    p hM heta hDU hh hu hU hu_mem hU_mem hU_quot hraw hW
  have hFbase := capWeighted_shiftedReaction_difference_l2_bounded
    p hM hu hU hu_mem hU_mem hW
  have hFint : Integrable (fun x => capWeight eta R x * |F x| ^ 2) := by
    simpa only [F, capWeightedShiftedReactionDifference,
      capWeightSqrt_mul_sq_eq] using hFbase.1
  have hF_cont : Continuous F :=
    (wholeLineCauchyShiftedReaction_continuous p hu.1).sub
      (wholeLineCauchyShiftedReaction_continuous p hU.1)
  have hD_cont : Continuous D := by
    dsimp only [D, spatialDifferenceQuotient]
    exact ((hF_cont.comp (continuous_id.add continuous_const)).sub
      hF_cont).div_const h
  have hFq_cont : Continuous Fq :=
    (hF_cont.const_mul eta).add hD_cont
  have hpoint : ∀ x, |Fq x| ≤ 1 * |D x| + eta * |F x| := by
    intro x
    dsimp only [Fq]
    calc
      |eta * F x + D x| ≤ |D x| + |eta * F x| := by
        simpa [add_comm] using abs_add_le (D x) (eta * F x)
      _ = 1 * |D x| + eta * |F x| := by
        rw [abs_mul, abs_of_nonneg heta]
        ring
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) (Cq := (1 : ℝ)) (C0 := eta)
    zero_le_one heta hFq_cont hD.1 hFint hpoint
  have hout : Integrable (fun x => capWeight eta R x * |Fq x| ^ 2) := by
    refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x (Fq x)
  refine ⟨by simpa only [Fq, F, D] using hout, ?_⟩
  have hD_le : ID ≤ 2 * LQ ^ 2 * IQ + 2 * CQ ^ 2 * IW := by
    simpa only [ID, D, LQ, IQ, q, CQ, IW, w] using hD.2
  have hF_le : IF ≤ LF ^ 2 * IW := by
    simpa only [IF, F, LF, IW, w,
      capWeightedShiftedReactionDifference, capWeightSqrt_mul_sq_eq]
      using hFbase.2
  calc
    (∫ x : ℝ, capWeight eta R x * |eta * F x + D x| ^ 2) =
        ∫ x : ℝ, (capWeightSqrt eta R x * Fq x) ^ 2 := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            change capWeight eta R x * |Fq x| ^ 2 =
              (capWeightSqrt eta R x * Fq x) ^ 2
            exact (capWeightSqrt_mul_sq_eq eta R x (Fq x)).symm
    _ ≤ 2 * 1 ^ 2 * ID + 2 * eta ^ 2 * IF := by
      simpa only [ID, IF] using hcore.2
    _ = 2 * ID + 2 * eta ^ 2 * IF := by ring
    _ ≤ 2 * (2 * LQ ^ 2 * IQ + 2 * CQ ^ 2 * IW) +
        2 * eta ^ 2 * (LF ^ 2 * IW) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hD_le (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hF_le
          (mul_nonneg (by norm_num) (sq_nonneg eta)))
    _ = matchedShiftedReactionRawQSquareConstant p M * IQ +
        matchedShiftedReactionRawWSquareConstant p M eta DU * IW := by
      dsimp only [matchedShiftedReactionRawQSquareConstant,
        matchedShiftedReactionRawWSquareConstant, LQ, CQ, LF]
      ring
    _ = _ := by rfl
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Value moving heat flow commutes with the raw quotient, in the named raw
interface. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatOp
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    rawSpatialDifferenceQuotient eta h
        (movingFrameHeatOp c t u.1) x =
      movingFrameHeatOp c t
        (rawSpatialDifferenceQuotient eta h u.1) x := by
  exact rawSpatialDifferenceQuotient_movingFrameHeatOp_buc
    ht c h eta u x
/-- Gradient moving heat flow commutes with the raw quotient. -/
theorem rawSpatialDifferenceQuotient_movingFrameHeatGradOp
    {t : ℝ} (ht : 0 < t) (c h eta : ℝ)
    (u : WholeLineBUC) (x : ℝ) :
    rawSpatialDifferenceQuotient eta h
        (movingFrameHeatGradOp c t u.1) x =
      movingFrameHeatGradOp c t
        (rawSpatialDifferenceQuotient eta h u.1) x := by
  exact rawSpatialDifferenceQuotient_movingFrameHeatGradOp_buc
    ht c h eta u x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A positive-lag moving heat-gradient slice of the genuine matched flux
raw source has an honest `WholeLineRealL2` representative. -/
theorem exists_capWeightedMovingHeatGradient_genuineFluxRawDQL2_le_kernel
    (p : CMParams) {M Brel DU eta R h c tau T X F : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    (htau : 0 < tau) (htauT : tau ≤ T) (hX : 0 ≤ X) (hF : 0 ≤ F)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hbase : ∀ x, |(U (x + h) - U x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        Brel * (theta * U (x + h) + (1 - theta) * U x))
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * (u x - U x) +
        spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2))
    (hraw_energy :
      (∫ x : ℝ, capWeight eta R x *
        |eta * (u x - U x) +
          spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) ≤ X ^ 2)
    (hW_energy :
      (∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2) ≤ F ^ 2) :
    let G := fun y => wholeLineChemotaxisFlux p u y -
      wholeLineChemotaxisFlux p U y
    let Fq := fun y => eta * G y + spatialDifferenceQuotient h G y
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatGradOp c tau Fq x) ∧
      ‖Z‖ ≤
        (2 * capMildGrowthBound eta c T * eta +
          (2 * capMildGrowthBound eta c T *
            (2 / Real.sqrt (4 * Real.pi))) *
              tau ^ (-(1 / 2 : ℝ))) *
          (Real.sqrt (matchedFluxRawQSquareConstant p M eta) * X +
            Real.sqrt
              (matchedFluxRawWSquareConstant p M Brel DU eta h) * F) := by
  dsimp only
  let G : ℝ → ℝ := fun y => wholeLineChemotaxisFlux p u y -
    wholeLineChemotaxisFlux p U y
  let Fq : ℝ → ℝ := fun y => eta * G y + spatialDifferenceQuotient h G y
  let CQ : ℝ := matchedFluxRawQSquareConstant p M eta
  let CW : ℝ := matchedFluxRawWSquareConstant p M Brel DU eta h
  let B : ℝ := Real.sqrt CQ * X + Real.sqrt CW * F
  have hCQ : 0 ≤ CQ := by
    dsimp only [CQ, matchedFluxRawQSquareConstant]
    exact mul_nonneg (by norm_num)
      (matchedFluxQuotientQSquareConstant_nonneg p M eta)
  have hCW : 0 ≤ CW := by
    dsimp only [CW, matchedFluxRawWSquareConstant]
    have hQ0 := matchedFluxQuotientQSquareConstant_nonneg p M eta
    have hW0 := matchedFluxQuotientWSquareConstant_nonneg
      p M Brel DU eta h
    have hC0 := capWeightedFluxSquareConstant_nonneg p M eta
    positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) hX)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hsource := capWeight_genuineFluxDifference_rawSpatialDQ_l2_bounded
    p hM hBrel hDU heta0 heta1 hh hu hU hu_mem hU_mem hUpos
      hbase hrelative hW hraw
  dsimp only at hsource
  have hsource_energy :
      (∫ x : ℝ, capWeight eta R x * |Fq x| ^ 2) ≤ B ^ 2 := by
    have hlinear :
        (∫ x : ℝ, capWeight eta R x * |Fq x| ^ 2) ≤
          CQ * X ^ 2 + CW * F ^ 2 := by
      calc
        (∫ x : ℝ, capWeight eta R x * |Fq x| ^ 2) ≤
            CQ *
                (∫ x : ℝ, capWeight eta R x *
                  |eta * (u x - U x) +
                    spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) +
              CW * ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by
          simpa only [Fq, G, CQ, CW] using hsource.2
        _ ≤ CQ * X ^ 2 + CW * F ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hraw_energy hCQ)
            (mul_le_mul_of_nonneg_left hW_energy hCW)
    calc
      (∫ x : ℝ, capWeight eta R x * |Fq x| ^ 2) ≤
          CQ * X ^ 2 + CW * F ^ 2 := hlinear
      _ = (Real.sqrt CQ * X) ^ 2 + (Real.sqrt CW * F) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCQ, Real.sq_sqrt hCW]
      _ ≤ (Real.sqrt CQ * X + Real.sqrt CW * F) ^ 2 := by
        nlinarith [mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg CQ) hX)
          (mul_nonneg (Real.sqrt_nonneg CW) hF)]
      _ = B ^ 2 := by rfl
  have hG_cont : Continuous G :=
    (wholeLineChemotaxisFlux_continuous_of_Icc p hM hu hu_mem).sub
      (wholeLineChemotaxisFlux_continuous_of_Icc p hM hU hU_mem)
  have hFq_cont : Continuous Fq := by
    dsimp only [Fq, spatialDifferenceQuotient]
    exact (hG_cont.const_mul eta).add
      (((hG_cont.comp (continuous_id.add continuous_const)).sub
        hG_cont).div_const h)
  rcases exists_capWeightedMovingHeatGradientL2
      heta0 htau hB R c hFq_cont.measurable
      (by simpa only [Fq, G] using hsource.1) hsource_energy with
    ⟨Z, hrep, hZ⟩
  refine ⟨Z, hrep, hZ.trans ?_⟩
  have hmass := capHeatGradientSchurMass_le_capMildKernel
    (c := c) heta0 htau htauT
  have hexp : Real.exp (-tau) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr htau.le)
  have hfactor :
      Real.exp (-tau) * capHeatGradientSchurMass eta c tau ≤
        2 * capMildGrowthBound eta c T * eta +
          (2 * capMildGrowthBound eta c T *
            (2 / Real.sqrt (4 * Real.pi))) *
              tau ^ (-(1 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_right hexp
      (capHeatGradientSchurMass_pos htau heta0 c).le).trans
        (by simpa using hmass)
  calc
    Real.exp (-tau) * capHeatGradientSchurMass eta c tau * B ≤
        (2 * capMildGrowthBound eta c T * eta +
          (2 * capMildGrowthBound eta c T *
            (2 / Real.sqrt (4 * Real.pi))) *
              tau ^ (-(1 / 2 : ℝ))) * B :=
      mul_le_mul_of_nonneg_right hfactor hB
    _ = _ := by rfl
/-- A positive-lag moving heat slice of the genuine matched shifted-reaction
raw source has an honest `WholeLineRealL2` representative. -/
theorem exists_capWeightedMovingHeat_genuineShiftedReactionRawDQL2_le_kernel
    (p : CMParams) {M eta R h DU c tau T X F : ℝ}
    (hM : 0 ≤ M) (heta0 : 0 ≤ eta) (hDU : 0 ≤ DU) (hh : h ≠ 0)
    (htau : 0 < tau) (htauT : tau ≤ T) (hX : 0 ≤ X) (hF : 0 ≤ F)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hU_quot : ∀ x, |spatialDifferenceQuotient h U x| ≤ DU)
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * (u x - U x) +
        spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2))
    (hraw_energy :
      (∫ x : ℝ, capWeight eta R x *
        |eta * (u x - U x) +
          spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) ≤ X ^ 2)
    (hW_energy :
      (∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2) ≤ F ^ 2) :
    let G := fun y => wholeLineCauchyShiftedReaction p u y -
      wholeLineCauchyShiftedReaction p U y
    let Fq := fun y => eta * G y + spatialDifferenceQuotient h G y
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatOp c tau Fq x) ∧
      ‖Z‖ ≤ 2 * capMildGrowthBound eta c T *
        (Real.sqrt (matchedShiftedReactionRawQSquareConstant p M) * X +
          Real.sqrt
            (matchedShiftedReactionRawWSquareConstant p M eta DU) * F) := by
  dsimp only
  let G : ℝ → ℝ := fun y => wholeLineCauchyShiftedReaction p u y -
    wholeLineCauchyShiftedReaction p U y
  let Fq : ℝ → ℝ := fun y => eta * G y + spatialDifferenceQuotient h G y
  let CQ : ℝ := matchedShiftedReactionRawQSquareConstant p M
  let CW : ℝ := matchedShiftedReactionRawWSquareConstant p M eta DU
  let B : ℝ := Real.sqrt CQ * X + Real.sqrt CW * F
  have hCQ : 0 ≤ CQ := by
    dsimp only [CQ, matchedShiftedReactionRawQSquareConstant]
    positivity
  have hCW : 0 ≤ CW := by
    dsimp only [CW, matchedShiftedReactionRawWSquareConstant]
    positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) hX)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hsource :=
    capWeight_genuineShiftedReactionDifference_rawSpatialDQ_l2_bounded
      p hM heta0 hDU hh hu hU hu_mem hU_mem hU_quot hW hraw
  dsimp only at hsource
  have hsource_energy :
      (∫ x : ℝ, capWeight eta R x * |Fq x| ^ 2) ≤ B ^ 2 := by
    have hlinear :
        (∫ x : ℝ, capWeight eta R x * |Fq x| ^ 2) ≤
          CQ * X ^ 2 + CW * F ^ 2 := by
      calc
        (∫ x : ℝ, capWeight eta R x * |Fq x| ^ 2) ≤
            CQ *
                (∫ x : ℝ, capWeight eta R x *
                  |eta * (u x - U x) +
                    spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) +
              CW * ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by
          simpa only [Fq, G, CQ, CW] using hsource.2
        _ ≤ CQ * X ^ 2 + CW * F ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hraw_energy hCQ)
            (mul_le_mul_of_nonneg_left hW_energy hCW)
    calc
      (∫ x : ℝ, capWeight eta R x * |Fq x| ^ 2) ≤
          CQ * X ^ 2 + CW * F ^ 2 := hlinear
      _ = (Real.sqrt CQ * X) ^ 2 + (Real.sqrt CW * F) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCQ, Real.sq_sqrt hCW]
      _ ≤ (Real.sqrt CQ * X + Real.sqrt CW * F) ^ 2 := by
        nlinarith [mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg CQ) hX)
          (mul_nonneg (Real.sqrt_nonneg CW) hF)]
      _ = B ^ 2 := by rfl
  have hG_cont : Continuous G :=
    (wholeLineCauchyShiftedReaction_continuous p hu.1).sub
      (wholeLineCauchyShiftedReaction_continuous p hU.1)
  have hFq_cont : Continuous Fq := by
    dsimp only [Fq, spatialDifferenceQuotient]
    exact (hG_cont.const_mul eta).add
      (((hG_cont.comp (continuous_id.add continuous_const)).sub
        hG_cont).div_const h)
  rcases exists_capWeightedMovingHeatL2
      heta0 htau hB R c hFq_cont.measurable
      (by simpa only [Fq, G] using hsource.1) hsource_energy with
    ⟨Z, hrep, hZ⟩
  refine ⟨Z, hrep, hZ.trans ?_⟩
  have hmass := capHeatSchurMass_le_capMildGrowthBound
    (c := c) heta0 htau.le htauT
  have hexp : Real.exp (-tau) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr htau.le)
  have hfactor : Real.exp (-tau) * capHeatSchurMass eta c tau ≤
      2 * capMildGrowthBound eta c T :=
    (mul_le_mul_of_nonneg_right hexp
      (capHeatSchurMass_pos eta c tau).le).trans (by simpa using hmass)
  calc
    Real.exp (-tau) * capHeatSchurMass eta c tau * B ≤
        (2 * capMildGrowthBound eta c T) * B :=
      mul_le_mul_of_nonneg_right hfactor hB
    _ = _ := by ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Translation covariance of the genuine chemotaxis flux. -/
theorem wholeLineChemotaxisFlux_comp_add_const
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu0 : ∀ x, 0 ≤ u x) (a y : ℝ) :
    wholeLineChemotaxisFlux p (fun x => u (x + a)) y =
      wholeLineChemotaxisFlux p u (y + a) := by
  unfold wholeLineChemotaxisFlux
  rw [frozenElliptic_deriv_comp_add_const p hu hu0 a y]
/-- Translation covariance of the shifted logistic reaction. -/
theorem wholeLineCauchyShiftedReaction_comp_add_const
    (p : CMParams) (u : ℝ → ℝ) (a y : ℝ) :
    wholeLineCauchyShiftedReaction p (fun x => u (x + a)) y =
      wholeLineCauchyShiftedReaction p u (y + a) := by
  rfl
/-- On the physical strip, the canonical co-moving flux source is exactly
the genuine flux of the co-moving population slice. -/
theorem wholeLineCauchyCoMovingFluxSource_eq_genuineFlux_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingFluxSource p c hM hT U s =
      wholeLineChemotaxisFlux p (fun x =>
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)) := by
  rw [wholeLineCauchyCoMovingFluxSource_eq_physical_of_strip
    p c hM hT U hstrip s]
  funext x
  symm
  apply wholeLineChemotaxisFlux_comp_add_const
  · exact WholeLineBUC.isCUnifBdd
      (wholeLineBUCTrajectoryExtend hT U s)
  · intro y
    change 0 ≤ (U (Set.projIcc 0 T hT s)).1 y
    exact (hstrip (Set.projIcc 0 T hT s) y).1
/-- On the physical strip, the canonical co-moving reaction source is
exactly the shifted reaction of the co-moving population slice. -/
theorem wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingReactionSource p c hM hT U s =
      wholeLineCauchyShiftedReaction p (fun x =>
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)) := by
  rw [wholeLineCauchyCoMovingReactionSource_eq_physical_of_strip
    p c hM hT U hstrip s]
  funext x
  symm
  exact wholeLineCauchyShiftedReaction_comp_add_const p
    (wholeLineBUCTrajectoryExtend hT U s).1 (c * s) x
/-- Fixed-time canonical co-moving specialization of the genuine matched
flux raw-DQ heat-gradient estimate. -/
theorem exists_capWeightedMovingHeatGradient_coMovingFluxRawDQL2_le_kernel
    (p : CMParams) {M T s Brel DU eta R h c tau L X F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    (htau : 0 < tau) (htauL : tau ≤ L) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    {W : ℝ → ℝ}
    (hWcb : IsCUnifBdd W)
    (hWmem : ∀ x, W x ∈ Set.Icc (0 : ℝ) M)
    (hWpos : ∀ x, 0 < W x)
    (hbase : ∀ x, |(W (x + h) - W x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(W (x + h) - W x) / h| ≤
        Brel * (theta * W (x + h) + (1 - theta) * W x))
    (hvalue : Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W x) +
        spatialDifferenceQuotient h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W y) x| ^ 2))
    (hraw_energy :
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W y) x| ^ 2) ≤
        X ^ 2)
    (hvalue_energy :
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W x| ^ 2) ≤
        F ^ 2) :
    let G := fun y => wholeLineCauchyCoMovingFluxSource
      p c hM hT Traj s y - wholeLineChemotaxisFlux p W y
    let Fq := fun y => eta * G y + spatialDifferenceQuotient h G y
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatGradOp c tau Fq x) ∧
      ‖Z‖ ≤
        (2 * capMildGrowthBound eta c L * eta +
          (2 * capMildGrowthBound eta c L *
            (2 / Real.sqrt (4 * Real.pi))) *
              tau ^ (-(1 / 2 : ℝ))) *
          (Real.sqrt (matchedFluxRawQSquareConstant p M eta) * X +
            Real.sqrt
              (matchedFluxRawWSquareConstant p M Brel DU eta h) * F) := by
  dsimp only
  let us : ℝ → ℝ := fun x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s)
  have hus : IsCUnifBdd us := by
    exact isCUnifBdd_comp_add_const
      (WholeLineBUC.isCUnifBdd (wholeLineBUCTrajectoryExtend hT Traj s))
      (c * s)
  have hus_mem : ∀ x, us x ∈ Set.Icc (0 : ℝ) M := by
    intro x
    change (Traj (Set.projIcc 0 T hT s)).1 (x + c * s) ∈
      Set.Icc (0 : ℝ) M
    exact hstrip (Set.projIcc 0 T hT s) (x + c * s)
  have hsource :
      wholeLineCauchyCoMovingFluxSource p c hM hT Traj s =
        wholeLineChemotaxisFlux p us := by
    simpa only [us] using
      wholeLineCauchyCoMovingFluxSource_eq_genuineFlux_of_strip
        p c hM hT Traj hstrip s
  have hcore :=
    exists_capWeightedMovingHeatGradient_genuineFluxRawDQL2_le_kernel
      p (c := c) (u := us) (U := W)
        hM hBrel hDU heta0 heta1 hh htau htauL hX hF
        hus hWcb hus_mem hWmem hWpos hbase hrelative
        hvalue hraw hraw_energy hvalue_energy
  dsimp only [us] at hcore
  simpa only [hsource] using hcore
/-- Fixed-time canonical co-moving specialization of the genuine matched
reaction raw-DQ heat estimate. -/
theorem exists_capWeightedMovingHeat_coMovingReactionRawDQL2_le_kernel
    (p : CMParams) {M T s eta R h DU c tau L X F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (heta0 : 0 ≤ eta) (hDU : 0 ≤ DU) (hh : h ≠ 0)
    (htau : 0 < tau) (htauL : tau ≤ L) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    {W : ℝ → ℝ}
    (hWcb : IsCUnifBdd W)
    (hWmem : ∀ x, W x ∈ Set.Icc (0 : ℝ) M)
    (hWquot : ∀ x, |spatialDifferenceQuotient h W x| ≤ DU)
    (hvalue : Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W x) +
        spatialDifferenceQuotient h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W y) x| ^ 2))
    (hraw_energy :
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W y) x| ^ 2) ≤
        X ^ 2)
    (hvalue_energy :
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W x| ^ 2) ≤
        F ^ 2) :
    let G := fun y => wholeLineCauchyCoMovingReactionSource
      p c hM hT Traj s y - wholeLineCauchyShiftedReaction p W y
    let Fq := fun y => eta * G y + spatialDifferenceQuotient h G y
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatOp c tau Fq x) ∧
      ‖Z‖ ≤ 2 * capMildGrowthBound eta c L *
        (Real.sqrt (matchedShiftedReactionRawQSquareConstant p M) * X +
          Real.sqrt
            (matchedShiftedReactionRawWSquareConstant p M eta DU) * F) := by
  dsimp only
  let us : ℝ → ℝ := fun x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s)
  have hus : IsCUnifBdd us := by
    exact isCUnifBdd_comp_add_const
      (WholeLineBUC.isCUnifBdd (wholeLineBUCTrajectoryExtend hT Traj s))
      (c * s)
  have hus_mem : ∀ x, us x ∈ Set.Icc (0 : ℝ) M := by
    intro x
    change (Traj (Set.projIcc 0 T hT s)).1 (x + c * s) ∈
      Set.Icc (0 : ℝ) M
    exact hstrip (Set.projIcc 0 T hT s) (x + c * s)
  have hsource :
      wholeLineCauchyCoMovingReactionSource p c hM hT Traj s =
        wholeLineCauchyShiftedReaction p us := by
    simpa only [us] using
      wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
        p c hM hT Traj hstrip s
  have hcore :=
    exists_capWeightedMovingHeat_genuineShiftedReactionRawDQL2_le_kernel
      p (c := c) (u := us) (U := W)
        hM heta0 hDU hh htau htauL hX hF
        hus hWcb hus_mem hWmem hWquot
        hvalue hraw hraw_energy hvalue_energy
  dsimp only [us] at hcore
  simpa only [hsource] using hcore
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightedCoMovingFluxRawDQBUCHistory_apply_of_lt
    (p : CMParams) {M T eta R c h r s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hsr : s < r) (x : ℝ) :
    (capWeightedCoMovingFluxRawDQBUCHistory
        p hM hT eta R c h heta Traj W r s).1 x =
      capWeightSqrt eta R x *
        movingFrameHeatGradOp c (r - s)
          (rawSpatialDifferenceQuotient eta h (fun y =>
            wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y -
              wholeLineCauchyCoMovingFluxSource p c hM hT
                (wholeLineBUCTranslateTrajectory hT c W) s y)) x := by
  have hlag : 0 < r - s := sub_pos.mpr hsr
  let Fc : WholeLineBUC :=
    wholeLineCauchyCoMovingFluxSourceBUC p c hM hT Traj s
  let Fw : WholeLineBUC :=
    wholeLineCauchyCoMovingFluxSourceBUC p c hM hT
      (wholeLineBUCTranslateTrajectory hT c W) s
  let D : WholeLineBUC := wholeLineBUCPointwiseSub Fc Fw
  have hinner :
      (wholeLineBUCTranslate (c * r)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyGradientBUCIntegrand p hM hT Traj r s)
          (wholeLineCauchyGradientBUCIntegrand p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) r s))).1 =
        fun y => movingFrameHeatGradOp c (r - s) D.1 y := by
    funext y
    have hcan :
        (wholeLineCauchyGradientBUCIntegrand p hM hT Traj r s).1
            (y + c * r) =
          movingFrameHeatGradOp c (r - s) Fc.1 y := by
      simp only [wholeLineCauchyGradientBUCIntegrand,
        wholeLineCauchyHeatGradientBUCTotal, dif_pos hlag,
        wholeLineCauchyHeatGradientBUC_apply]
      unfold movingFrameHeatGradOp Fc
      rw [show y + c * r = (y + c * (r - s)) + c * s by ring]
      exact wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
        (r - s) (c * s)
          (wholeLineCauchyFluxSourceTrajectory p hM hT Traj s).1
          (y + c * (r - s))
    have hwave :
        (wholeLineCauchyGradientBUCIntegrand p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) r s).1
            (y + c * r) =
          movingFrameHeatGradOp c (r - s) Fw.1 y := by
      simp only [wholeLineCauchyGradientBUCIntegrand,
        wholeLineCauchyHeatGradientBUCTotal, dif_pos hlag,
        wholeLineCauchyHeatGradientBUC_apply]
      unfold movingFrameHeatGradOp Fw
      rw [show y + c * r = (y + c * (r - s)) + c * s by ring]
      exact wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
        (r - s) (c * s)
          (wholeLineCauchyFluxSourceTrajectory p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) s).1
          (y + c * (r - s))
    rw [wholeLineBUCTranslate_apply, wholeLineBUCPointwiseSub_apply,
      hcan, hwave]
    exact (wholeLineCauchyHeatGradOp_sub_buc hlag Fc Fw
              (y + c * (r - s))).symm
  have hcomm := rawSpatialDifferenceQuotient_movingFrameHeatGradOp
    hlag c h eta D x
  simp only [capWeightedCoMovingFluxRawDQBUCHistory,
    capWeightSqrtMulBUC_apply,
    wholeLineBUCRawSpatialDifferenceQuotientCLM_coe]
  rw [hinner]
  rw [hcomm]
  rfl
theorem capWeightedCoMovingReactionRawDQBUCHistory_apply_of_lt
    (p : CMParams) {M T eta R c h r s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hsr : s < r) (x : ℝ) :
    (capWeightedCoMovingReactionRawDQBUCHistory
        p hM hT eta R c h heta Traj W r s).1 x =
      capWeightSqrt eta R x *
        movingFrameHeatOp c (r - s)
          (rawSpatialDifferenceQuotient eta h (fun y =>
            wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y -
              wholeLineCauchyCoMovingReactionSource p c hM hT
                (wholeLineBUCTranslateTrajectory hT c W) s y)) x := by
  have hlag : 0 < r - s := sub_pos.mpr hsr
  let Rc : WholeLineBUC :=
    wholeLineCauchyCoMovingReactionSourceBUC p c hM hT Traj s
  let Rw : WholeLineBUC :=
    wholeLineCauchyCoMovingReactionSourceBUC p c hM hT
      (wholeLineBUCTranslateTrajectory hT c W) s
  let D : WholeLineBUC := wholeLineBUCPointwiseSub Rc Rw
  have hinner :
      (wholeLineBUCTranslate (c * r)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyValueBUCIntegrand p hM hT Traj r s)
          (wholeLineCauchyValueBUCIntegrand p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) r s))).1 =
        fun y => movingFrameHeatOp c (r - s) D.1 y := by
    funext y
    have hcan :
        (wholeLineCauchyValueBUCIntegrand p hM hT Traj r s).1
            (y + c * r) =
          movingFrameHeatOp c (r - s) Rc.1 y := by
      simp only [wholeLineCauchyValueBUCIntegrand,
        wholeLineCauchyHeatBUCTotal, dif_pos hlag,
        wholeLineCauchyHeatBUC_apply]
      unfold movingFrameHeatOp Rc
      rw [show y + c * r = (y + c * (r - s)) + c * s by ring]
      exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
        (r - s) (c * s)
          (wholeLineCauchyReactionSourceTrajectory p hM hT Traj s).1
          (y + c * (r - s))
    have hwave :
        (wholeLineCauchyValueBUCIntegrand p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) r s).1
            (y + c * r) =
          movingFrameHeatOp c (r - s) Rw.1 y := by
      simp only [wholeLineCauchyValueBUCIntegrand,
        wholeLineCauchyHeatBUCTotal, dif_pos hlag,
        wholeLineCauchyHeatBUC_apply]
      unfold movingFrameHeatOp Rw
      rw [show y + c * r = (y + c * (r - s)) + c * s by ring]
      exact wholeLineCauchyHeatOp_eval_shift_eq_input_shift
        (r - s) (c * s)
          (wholeLineCauchyReactionSourceTrajectory p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) s).1
          (y + c * (r - s))
    rw [wholeLineBUCTranslate_apply, wholeLineBUCPointwiseSub_apply,
      hcan, hwave]
    exact (wholeLineCauchyHeatOp_sub_buc hlag Rc Rw
              (y + c * (r - s))).symm
  have hcomm := rawSpatialDifferenceQuotient_movingFrameHeatOp
    hlag c h eta D x
  simp only [capWeightedCoMovingReactionRawDQBUCHistory,
    capWeightSqrtMulBUC_apply,
    wholeLineBUCRawSpatialDifferenceQuotientCLM_coe]
  rw [hinner]
  rw [hcomm]
  rfl
theorem wholeLineBUCTranslateTrajectory_coMovingFluxSource_eq
    (p : CMParams) {M T c s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    wholeLineCauchyCoMovingFluxSource p c hM hT
        (wholeLineBUCTranslateTrajectory hT c W) s =
      wholeLineChemotaxisFlux p W.1 := by
  let Wave : WholeLineBUCTrajectory T :=
    wholeLineBUCTranslateTrajectory hT c W
  have hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Wave z).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro z x
    simpa only [Wave, wholeLineBUCTranslateTrajectory_apply] using
      hWmem (x - c * z.1)
  have hsource :=
    wholeLineCauchyCoMovingFluxSource_eq_genuineFlux_of_strip
      p c hM hT Wave hstrip s
  have hpath : (fun x =>
      (wholeLineBUCTrajectoryExtend hT Wave s).1 (x + c * s)) = W.1 := by
    funext x
    rw [wholeLineBUCTrajectoryExtend_eq hT Wave hs]
    simp only [Wave, wholeLineBUCTranslateTrajectory_apply]
    congr 1
    ring
  rw [hpath] at hsource
  exact hsource
theorem wholeLineBUCTranslateTrajectory_coMovingReactionSource_eq
    (p : CMParams) {M T c s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    wholeLineCauchyCoMovingReactionSource p c hM hT
        (wholeLineBUCTranslateTrajectory hT c W) s =
      wholeLineCauchyShiftedReaction p W.1 := by
  let Wave : WholeLineBUCTrajectory T :=
    wholeLineBUCTranslateTrajectory hT c W
  have hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Wave z).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro z x
    simpa only [Wave, wholeLineBUCTranslateTrajectory_apply] using
      hWmem (x - c * z.1)
  have hsource :=
    wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
      p c hM hT Wave hstrip s
  have hpath : (fun x =>
      (wholeLineBUCTrajectoryExtend hT Wave s).1 (x + c * s)) = W.1 := by
    funext x
    rw [wholeLineBUCTrajectoryExtend_eq hT Wave hs]
    simp only [Wave, wholeLineBUCTranslateTrajectory_apply]
    congr 1
    ring
  rw [hpath] at hsource
  exact hsource
theorem capWeightedCoMovingFluxRawDQBUCHistory_apply_fixedWave_of_lt
    (p : CMParams) {M T eta R c h r s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hsT : s ∈ Set.Icc (0 : ℝ) T) (hsr : s < r) (x : ℝ) :
    (capWeightedCoMovingFluxRawDQBUCHistory
        p hM hT eta R c h heta Traj W r s).1 x =
      capWeightSqrt eta R x *
        movingFrameHeatGradOp c (r - s)
          (rawSpatialDifferenceQuotient eta h (fun y =>
            wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y -
              wholeLineChemotaxisFlux p W.1 y)) x := by
  rw [capWeightedCoMovingFluxRawDQBUCHistory_apply_of_lt
    p hM hT heta Traj W hsr x]
  rw [wholeLineBUCTranslateTrajectory_coMovingFluxSource_eq
    p hM hT W hWmem hsT]
theorem capWeightedCoMovingReactionRawDQBUCHistory_apply_fixedWave_of_lt
    (p : CMParams) {M T eta R c h r s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hsT : s ∈ Set.Icc (0 : ℝ) T) (hsr : s < r) (x : ℝ) :
    (capWeightedCoMovingReactionRawDQBUCHistory
        p hM hT eta R c h heta Traj W r s).1 x =
      capWeightSqrt eta R x *
        movingFrameHeatOp c (r - s)
          (rawSpatialDifferenceQuotient eta h (fun y =>
            wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y -
              wholeLineCauchyShiftedReaction p W.1 y)) x := by
  rw [capWeightedCoMovingReactionRawDQBUCHistory_apply_of_lt
    p hM hT heta Traj W hsr x]
  rw [wholeLineBUCTranslateTrajectory_coMovingReactionSource_eq
    p hM hT W hWmem hsT]
theorem capWeightedCoMovingFluxRawDQBUCHistory_continuousOn_Iio
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    ContinuousOn
      (capWeightedCoMovingFluxRawDQBUCHistory
        p hM hT eta R c h heta Traj W r) (Set.Iio r) := by
  have hsub : ContinuousOn
      (fun s => wholeLineBUCPointwiseSub
        (wholeLineCauchyGradientBUCIntegrand p hM hT Traj r s)
        (wholeLineCauchyGradientBUCIntegrand p hM hT
          (wholeLineBUCTranslateTrajectory hT c W) r s))
      (Set.Iio r) :=
    wholeLineBUCPointwiseSub_continuousOn
      (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
        p hM hT Traj)
      (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
        p hM hT (wholeLineBUCTranslateTrajectory hT c W))
  have htrans : ContinuousOn
      (fun s => wholeLineBUCTranslate (c * r)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyGradientBUCIntegrand p hM hT Traj r s)
          (wholeLineCauchyGradientBUCIntegrand p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) r s)))
      (Set.Iio r) := by
    simpa only [Function.comp_def] using
      (wholeLineBUCTranslate_lipschitz_prime (c * r)).continuous.comp_continuousOn
        hsub
  have hraw : ContinuousOn
      (fun s => wholeLineBUCRawSpatialDifferenceQuotientCLM eta h
        (wholeLineBUCTranslate (c * r)
          (wholeLineBUCPointwiseSub
            (wholeLineCauchyGradientBUCIntegrand p hM hT Traj r s)
            (wholeLineCauchyGradientBUCIntegrand p hM hT
              (wholeLineBUCTranslateTrajectory hT c W) r s))))
      (Set.Iio r) :=
    (wholeLineBUCRawSpatialDifferenceQuotientCLM eta h).continuous.comp_continuousOn
      htrans
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp_continuousOn hraw
theorem capWeightedCoMovingReactionRawDQBUCHistory_continuousOn_Iio
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    ContinuousOn
      (capWeightedCoMovingReactionRawDQBUCHistory
        p hM hT eta R c h heta Traj W r) (Set.Iio r) := by
  have hsub : ContinuousOn
      (fun s => wholeLineBUCPointwiseSub
        (wholeLineCauchyValueBUCIntegrand p hM hT Traj r s)
        (wholeLineCauchyValueBUCIntegrand p hM hT
          (wholeLineBUCTranslateTrajectory hT c W) r s))
      (Set.Iio r) :=
    wholeLineBUCPointwiseSub_continuousOn
      (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
        p hM hT Traj)
      (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
        p hM hT (wholeLineBUCTranslateTrajectory hT c W))
  have htrans : ContinuousOn
      (fun s => wholeLineBUCTranslate (c * r)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyValueBUCIntegrand p hM hT Traj r s)
          (wholeLineCauchyValueBUCIntegrand p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) r s)))
      (Set.Iio r) := by
    simpa only [Function.comp_def] using
      (wholeLineBUCTranslate_lipschitz_prime (c * r)).continuous.comp_continuousOn
        hsub
  have hraw : ContinuousOn
      (fun s => wholeLineBUCRawSpatialDifferenceQuotientCLM eta h
        (wholeLineBUCTranslate (c * r)
          (wholeLineBUCPointwiseSub
            (wholeLineCauchyValueBUCIntegrand p hM hT Traj r s)
            (wholeLineCauchyValueBUCIntegrand p hM hT
              (wholeLineBUCTranslateTrajectory hT c W) r s))))
      (Set.Iio r) :=
    (wholeLineBUCRawSpatialDifferenceQuotientCLM eta h).continuous.comp_continuousOn
      htrans
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp_continuousOn hraw
theorem capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_continuousOn_Iio
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hr : 0 < r)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    ContinuousOn
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r) (Set.Iio r) := by
  have hmax : ContinuousOn (fun s : ℝ => max 0 s) (Set.Iio r) :=
    (continuous_const.max continuous_id).continuousOn
  have hmaps : Set.MapsTo (fun s : ℝ => max 0 s) (Set.Iio r) (Set.Iio r) := by
    intro s hs
    exact max_lt hr hs
  have hcomp := (capWeightedCoMovingFluxRawDQBUCHistory_continuousOn_Iio
    p hM hT (R := R) (c := c) (h := h) heta Traj W).comp hmax hmaps
  refine hcomp.congr ?_
  intro s hs
  have hsr : s < r := hs
  rw [capWeightedCoMovingFluxRawDQBUCHistoryClampedIio, if_pos hsr]
  rfl
theorem capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_continuousOn_Iio
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hr : 0 < r)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    ContinuousOn
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r) (Set.Iio r) := by
  have hmax : ContinuousOn (fun s : ℝ => max 0 s) (Set.Iio r) :=
    (continuous_const.max continuous_id).continuousOn
  have hmaps : Set.MapsTo (fun s : ℝ => max 0 s) (Set.Iio r) (Set.Iio r) := by
    intro s hs
    exact max_lt hr hs
  have hcomp := (capWeightedCoMovingReactionRawDQBUCHistory_continuousOn_Iio
    p hM hT (R := R) (c := c) (h := h) heta Traj W).comp hmax hmaps
  refine hcomp.congr ?_
  intro s hs
  have hsr : s < r := hs
  rw [capWeightedCoMovingReactionRawDQBUCHistoryClampedIio, if_pos hsr]
  rfl
theorem capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_aestronglyMeasurable
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hr : 0 < r)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    AEStronglyMeasurable
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r) volume := by
  let F := capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
    p hM hT eta R c h heta Traj W r
  have hFIio : AEStronglyMeasurable F (volume.restrict (Set.Iio r)) :=
    (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_continuousOn_Iio
      p hM hT heta hr Traj W).aestronglyMeasurable measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio r).indicator F) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hFIio
  exact hind.congr (Eventually.of_forall fun s => by
    simp only [Set.indicator_apply, Set.mem_Iio]
    by_cases hsr : s < r
    · simp [F, capWeightedCoMovingFluxRawDQBUCHistoryClampedIio, hsr]
    · simp [F, capWeightedCoMovingFluxRawDQBUCHistoryClampedIio, hsr])
theorem capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_aestronglyMeasurable
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hr : 0 < r)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    AEStronglyMeasurable
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r) volume := by
  let F := capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
    p hM hT eta R c h heta Traj W r
  have hFIio : AEStronglyMeasurable F (volume.restrict (Set.Iio r)) :=
    (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_continuousOn_Iio
      p hM hT heta hr Traj W).aestronglyMeasurable measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio r).indicator F) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hFIio
  exact hind.congr (Eventually.of_forall fun s => by
    simp only [Set.indicator_apply, Set.mem_Iio]
    by_cases hsr : s < r
    · simp [F, capWeightedCoMovingReactionRawDQBUCHistoryClampedIio, hsr]
    · simp [F, capWeightedCoMovingReactionRawDQBUCHistoryClampedIio, hsr])
theorem capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_sq_integrable
    (p : CMParams) {M T Brel DU eta R h c r X F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    (hr : 0 < r) (hrT : r ≤ T) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hWpos : ∀ x, 0 < W.1 x)
    (hbase : ∀ x, |(W.1 (x + h) - W.1 x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(W.1 (x + h) - W.1 x) / h| ≤
        Brel * (theta * W.1 (x + h) + (1 - theta) * W.1 x))
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2) :
    ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta0 Traj W r s).1 x ^ 2) volume := by
  intro s
  by_cases hsr : s < r
  · let q : ℝ := max 0 s
    have hq0 : 0 ≤ q := le_max_left 0 s
    have hqr : q < r := by
      dsimp only [q]
      exact max_lt hr hsr
    have hqIcc : q ∈ Set.Icc (0 : ℝ) r := ⟨hq0, hqr.le⟩
    have hqT : q ∈ Set.Icc (0 : ℝ) T :=
      ⟨hq0, hqr.le.trans hrT⟩
    have hlag : 0 < r - q := sub_pos.mpr hqr
    have hlagT : r - q ≤ T := by linarith
    rcases
        exists_capWeightedMovingHeatGradient_coMovingFluxRawDQL2_le_kernel
          p hM hT hBrel hDU heta0 heta1 hh hlag hlagT hX hF Traj
          hstrip (WholeLineBUC.isCUnifBdd W) hWmem hWpos hbase hrelative
          (hvalue q hqIcc) (hraw q hqIcc)
          (hraw_energy q hqIcc) (hvalue_energy q hqIcc)
          (s := q) (R := R) (c := c) (tau := r - q) (L := T) with
      ⟨Z, hZrep, _hZnorm⟩
    have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
      (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
    refine hZsq.congr ?_
    filter_upwards [hZrep] with x hx
    rw [hx]
    rw [capWeightedCoMovingFluxRawDQBUCHistoryClampedIio, if_pos hsr]
    exact congrArg (fun z : ℝ => z ^ 2)
      (capWeightedCoMovingFluxRawDQBUCHistory_apply_fixedWave_of_lt
        p hM hT heta0 Traj W hWmem hqT hqr x).symm
  · simp [capWeightedCoMovingFluxRawDQBUCHistoryClampedIio, hsr]
theorem capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_sq_integrable
    (p : CMParams) {M T DU eta R h c r X F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (hh : h ≠ 0)
    (hr : 0 < r) (hrT : r ≤ T) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hWquot : ∀ x, |spatialDifferenceQuotient h W.1 x| ≤ DU)
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2) :
    ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta0 Traj W r s).1 x ^ 2) volume := by
  intro s
  by_cases hsr : s < r
  · let q : ℝ := max 0 s
    have hq0 : 0 ≤ q := le_max_left 0 s
    have hqr : q < r := by
      dsimp only [q]
      exact max_lt hr hsr
    have hqIcc : q ∈ Set.Icc (0 : ℝ) r := ⟨hq0, hqr.le⟩
    have hqT : q ∈ Set.Icc (0 : ℝ) T :=
      ⟨hq0, hqr.le.trans hrT⟩
    have hlag : 0 < r - q := sub_pos.mpr hqr
    have hlagT : r - q ≤ T := by linarith
    rcases exists_capWeightedMovingHeat_coMovingReactionRawDQL2_le_kernel
        p hM hT heta0 hDU hh hlag hlagT hX hF Traj hstrip
          (WholeLineBUC.isCUnifBdd W) hWmem hWquot
          (hvalue q hqIcc) (hraw q hqIcc)
          (hraw_energy q hqIcc) (hvalue_energy q hqIcc)
          (s := q) (R := R) (c := c) (tau := r - q) (L := T) with
      ⟨Z, hZrep, _hZnorm⟩
    have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
      (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
    refine hZsq.congr ?_
    filter_upwards [hZrep] with x hx
    rw [hx]
    rw [capWeightedCoMovingReactionRawDQBUCHistoryClampedIio, if_pos hsr]
    exact congrArg (fun z : ℝ => z ^ 2)
      (capWeightedCoMovingReactionRawDQBUCHistory_apply_fixedWave_of_lt
        p hM hT heta0 Traj W hWmem hqT hqr x).symm
  · simp [capWeightedCoMovingReactionRawDQBUCHistoryClampedIio, hsr]
theorem capWeightedCoMovingFluxRawDQL2History_coe_ae_of_lt
    (p : CMParams) {M T eta R c h r s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hF2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r q).1 x ^ 2) volume)
    (hsr : s < r) :
    (((capWeightedCoMovingFluxRawDQL2History
        p hM hT eta R c h heta Traj W r hF2 s : WholeLineRealL2) :
          ℝ → ℝ) =ᵐ[volume]
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s).1) := by
  rw [capWeightedCoMovingFluxRawDQL2History, if_pos hsr]
  exact wholeLineRealL2Section_coe_ae _ _ _ s
theorem capWeightedCoMovingReactionRawDQL2History_coe_ae_of_lt
    (p : CMParams) {M T eta R c h r s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hF2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r q).1 x ^ 2) volume)
    (hsr : s < r) :
    (((capWeightedCoMovingReactionRawDQL2History
        p hM hT eta R c h heta Traj W r hF2 s : WholeLineRealL2) :
          ℝ → ℝ) =ᵐ[volume]
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s).1) := by
  rw [capWeightedCoMovingReactionRawDQL2History, if_pos hsr]
  exact wholeLineRealL2Section_coe_ae _ _ _ s
theorem capWeightedCoMovingFluxRawDQL2History_norm_le
    (p : CMParams) {M T Brel DU eta R h c r s X F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    (hrT : r ≤ T) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hWpos : ∀ x, 0 < W.1 x)
    (hbase : ∀ x, |(W.1 (x + h) - W.1 x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(W.1 (x + h) - W.1 x) / h| ≤
        Brel * (theta * W.1 (x + h) + (1 - theta) * W.1 x))
    (hvalue : Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
        W.1 x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x) +
        spatialDifferenceQuotient h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
            W.1 y) x| ^ 2))
    (hraw_energy :
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X ^ 2)
    (hvalue_energy :
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2)
    (hF2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta0 Traj W r q).1 x ^ 2) volume)
    (hs : s ∈ Set.Ico (0 : ℝ) r) :
    ‖capWeightedCoMovingFluxRawDQL2History
        p hM hT eta R c h heta0 Traj W r hF2 s‖ ≤
      (2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            (r - s) ^ (-(1 / 2 : ℝ))) *
        (Real.sqrt (matchedFluxRawQSquareConstant p M eta) * X +
          Real.sqrt
            (matchedFluxRawWSquareConstant p M Brel DU eta h) * F) := by
  have hsT : s ∈ Set.Icc (0 : ℝ) T :=
    ⟨hs.1, hs.2.le.trans hrT⟩
  have hlag : 0 < r - s := sub_pos.mpr hs.2
  have hlagT : r - s ≤ T := by linarith [hs.1]
  rcases
      exists_capWeightedMovingHeatGradient_coMovingFluxRawDQL2_le_kernel
        p hM hT hBrel hDU heta0 heta1 hh hlag hlagT hX hF Traj
        hstrip (WholeLineBUC.isCUnifBdd W) hWmem hWpos hbase hrelative
        hvalue hraw hraw_energy hvalue_energy
        (R := R) (c := c) (tau := r - s) (L := T) with
    ⟨Z, hZrep, hZnorm⟩
  have hcoe := capWeightedCoMovingFluxRawDQL2History_coe_ae_of_lt
    p hM hT heta0 Traj W hF2 hs.2
  have hhist : ∀ x,
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta0 Traj W r s).1 x =
        capWeightSqrt eta R x *
          movingFrameHeatGradOp c (r - s)
            (rawSpatialDifferenceQuotient eta h (fun y =>
              wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y -
                wholeLineChemotaxisFlux p W.1 y)) x := by
    intro x
    rw [capWeightedCoMovingFluxRawDQBUCHistoryClampedIio, if_pos hs.2]
    rw [max_eq_right hs.1]
    exact capWeightedCoMovingFluxRawDQBUCHistory_apply_fixedWave_of_lt
      p hM hT heta0 Traj W hWmem hsT hs.2 x
  have hEq : capWeightedCoMovingFluxRawDQL2History
      p hM hT eta R c h heta0 Traj W r hF2 s = Z := by
    apply Lp.ext
    filter_upwards [hcoe, hZrep] with x hx hzx
    rw [hx, hzx, hhist x]
    rfl
  rw [hEq]
  exact hZnorm
theorem capWeightedCoMovingReactionRawDQL2History_norm_le
    (p : CMParams) {M T DU eta R h c r s X F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (hh : h ≠ 0)
    (hrT : r ≤ T) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hWquot : ∀ x, |spatialDifferenceQuotient h W.1 x| ≤ DU)
    (hvalue : Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
        W.1 x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x) +
        spatialDifferenceQuotient h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
            W.1 y) x| ^ 2))
    (hraw_energy :
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X ^ 2)
    (hvalue_energy :
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2)
    (hF2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta0 Traj W r q).1 x ^ 2) volume)
    (hs : s ∈ Set.Ico (0 : ℝ) r) :
    ‖capWeightedCoMovingReactionRawDQL2History
        p hM hT eta R c h heta0 Traj W r hF2 s‖ ≤
      2 * capMildGrowthBound eta c T *
        (Real.sqrt (matchedShiftedReactionRawQSquareConstant p M) * X +
          Real.sqrt
            (matchedShiftedReactionRawWSquareConstant p M eta DU) * F) := by
  have hsT : s ∈ Set.Icc (0 : ℝ) T :=
    ⟨hs.1, hs.2.le.trans hrT⟩
  have hlag : 0 < r - s := sub_pos.mpr hs.2
  have hlagT : r - s ≤ T := by linarith [hs.1]
  rcases exists_capWeightedMovingHeat_coMovingReactionRawDQL2_le_kernel
      p hM hT heta0 hDU hh hlag hlagT hX hF Traj hstrip
        (WholeLineBUC.isCUnifBdd W) hWmem hWquot
        hvalue hraw hraw_energy hvalue_energy
        (R := R) (c := c) (tau := r - s) (L := T) with
    ⟨Z, hZrep, hZnorm⟩
  have hcoe := capWeightedCoMovingReactionRawDQL2History_coe_ae_of_lt
    p hM hT heta0 Traj W hF2 hs.2
  have hhist : ∀ x,
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta0 Traj W r s).1 x =
        capWeightSqrt eta R x *
          movingFrameHeatOp c (r - s)
            (rawSpatialDifferenceQuotient eta h (fun y =>
              wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y -
                wholeLineCauchyShiftedReaction p W.1 y)) x := by
    intro x
    rw [capWeightedCoMovingReactionRawDQBUCHistoryClampedIio, if_pos hs.2]
    rw [max_eq_right hs.1]
    exact capWeightedCoMovingReactionRawDQBUCHistory_apply_fixedWave_of_lt
      p hM hT heta0 Traj W hWmem hsT hs.2 x
  have hEq : capWeightedCoMovingReactionRawDQL2History
      p hM hT eta R c h heta0 Traj W r hF2 s = Z := by
    apply Lp.ext
    filter_upwards [hcoe, hZrep] with x hx hzx
    rw [hx, hzx, hhist x]
    rfl
  rw [hEq]
  exact hZnorm
theorem capWeightedCoMovingFluxRawDQL2History_intervalIntegrable_of_majorant
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hr : 0 < r)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hF2 : ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s).1 x ^ 2) volume)
    {q : ℝ → ℝ} (hq_int : IntervalIntegrable q volume 0 r)
    (hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) r, 0 ≤ q s)
    (hmajor : ∀ s ∈ Set.Icc (0 : ℝ) r, s < r →
      ‖capWeightedCoMovingFluxRawDQL2History
        p hM hT eta R c h heta Traj W r hF2 s‖ ≤ q s) :
    IntervalIntegrable
      (capWeightedCoMovingFluxRawDQL2History
        p hM hT eta R c h heta Traj W r hF2) volume 0 r := by
  have hmajor' : ∀ s ∈ Set.Icc (0 : ℝ) r, s < r →
      ‖wholeLineRealL2Section
        (fun q x =>
          (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
            p hM hT eta R c h heta Traj W r q).1 x)
        (fun q =>
          (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
            p hM hT eta R c h heta Traj W r q).1.continuous.aestronglyMeasurable)
        hF2 s‖ ≤ q s := by
    intro s hs hsr
    simpa only [capWeightedCoMovingFluxRawDQL2History, if_pos hsr] using
      hmajor s hs hsr
  exact wholeLineRealL2Section_Iio_totalized_intervalIntegrable_of_majorant
            hr.le
            (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_continuousOn_Iio
              p hM hT heta hr Traj W)
            hF2 hq_int hq_nonneg hmajor'
theorem capWeightedCoMovingReactionRawDQL2History_intervalIntegrable_of_majorant
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hr : 0 < r)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hF2 : ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s).1 x ^ 2) volume)
    {q : ℝ → ℝ} (hq_int : IntervalIntegrable q volume 0 r)
    (hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) r, 0 ≤ q s)
    (hmajor : ∀ s ∈ Set.Icc (0 : ℝ) r, s < r →
      ‖capWeightedCoMovingReactionRawDQL2History
        p hM hT eta R c h heta Traj W r hF2 s‖ ≤ q s) :
    IntervalIntegrable
      (capWeightedCoMovingReactionRawDQL2History
        p hM hT eta R c h heta Traj W r hF2) volume 0 r := by
  have hmajor' : ∀ s ∈ Set.Icc (0 : ℝ) r, s < r →
      ‖wholeLineRealL2Section
        (fun q x =>
          (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
            p hM hT eta R c h heta Traj W r q).1 x)
        (fun q =>
          (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
            p hM hT eta R c h heta Traj W r q).1.continuous.aestronglyMeasurable)
        hF2 s‖ ≤ q s := by
    intro s hs hsr
    simpa only [capWeightedCoMovingReactionRawDQL2History, if_pos hsr] using
      hmajor s hs hsr
  exact wholeLineRealL2Section_Iio_totalized_intervalIntegrable_of_majorant
            hr.le
            (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_continuousOn_Iio
              p hM hT heta hr Traj W)
            hF2 hq_int hq_nonneg hmajor'
/-- The canonical flux raw-DQ `L²(ℝ)` history is Bochner interval
integrable under uniform cap-energy bounds. -/
theorem capWeightedCoMovingFluxRawDQL2History_intervalIntegrable_of_uniform_cap
    (p : CMParams) {M T Brel DU eta R h c r X F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    (hr : 0 < r) (hrT : r ≤ T) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hWpos : ∀ x, 0 < W.1 x)
    (hbase : ∀ x, |(W.1 (x + h) - W.1 x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(W.1 (x + h) - W.1 x) / h| ≤
        Brel * (theta * W.1 (x + h) + (1 - theta) * W.1 x))
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2) :
    let hF2 := capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_sq_integrable
      p hM hT hBrel hDU heta0 heta1 hh hr hrT hX hF Traj hstrip W
        hWmem hWpos hbase hrelative hvalue hraw hraw_energy hvalue_energy
    IntervalIntegrable
      (capWeightedCoMovingFluxRawDQL2History
        p hM hT eta R c h heta0 Traj W r hF2) volume 0 r := by
  dsimp only
  let hF2 := capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_sq_integrable
    p hM hT hBrel hDU heta0 heta1 hh hr hrT hX hF Traj hstrip W
      hWmem hWpos hbase hrelative hvalue hraw hraw_energy hvalue_energy
  let C0 : ℝ := 2 * capMildGrowthBound eta c T * eta
  let C1 : ℝ := 2 * capMildGrowthBound eta c T *
    (2 / Real.sqrt (4 * Real.pi))
  let B : ℝ :=
    Real.sqrt (matchedFluxRawQSquareConstant p M eta) * X +
      Real.sqrt
        (matchedFluxRawWSquareConstant p M Brel DU eta h) * F
  let q : ℝ → ℝ := fun s =>
    (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * B
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0, capMildGrowthBound]
    positivity
  have hC1 : 0 ≤ C1 := by
    dsimp only [C1, capMildGrowthBound]
    positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) hX)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hq_int : IntervalIntegrable q volume 0 r := by
    dsimp only [q]
    exact (intervalIntegrable_const_add_mul_invSqrt_sub
      (t := r) (C0 := C0) (C1 := C1)).mul_const B
  have hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) r, 0 ≤ q s := by
    intro s hs
    exact mul_nonneg
      (add_nonneg hC0
        (mul_nonneg hC1
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))) hB
  apply capWeightedCoMovingFluxRawDQL2History_intervalIntegrable_of_majorant
    p hM hT heta0 hr Traj W hF2 hq_int hq_nonneg
  intro s hs hsr
  have hnorm := capWeightedCoMovingFluxRawDQL2History_norm_le
    p hM hT hBrel hDU heta0 heta1 hh hrT hX hF Traj hstrip W
      hWmem hWpos hbase hrelative (hvalue s hs) (hraw s hs)
      (hraw_energy s hs) (hvalue_energy s hs) hF2 ⟨hs.1, hsr⟩
  simpa only [q, C0, C1, B] using hnorm
/-- The canonical reaction raw-DQ `L²(ℝ)` history is Bochner interval
integrable under uniform cap-energy bounds. -/
theorem capWeightedCoMovingReactionRawDQL2History_intervalIntegrable_of_uniform_cap
    (p : CMParams) {M T DU eta R h c r X F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (hh : h ≠ 0)
    (hr : 0 < r) (hrT : r ≤ T) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hWquot : ∀ x, |spatialDifferenceQuotient h W.1 x| ≤ DU)
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2) :
    let hF2 :=
      capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_sq_integrable
        p hM hT hDU heta0 hh hr hrT hX hF Traj hstrip W hWmem hWquot
          hvalue hraw hraw_energy hvalue_energy
    IntervalIntegrable
      (capWeightedCoMovingReactionRawDQL2History
        p hM hT eta R c h heta0 Traj W r hF2) volume 0 r := by
  dsimp only
  let hF2 :=
    capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_sq_integrable
      p hM hT hDU heta0 hh hr hrT hX hF Traj hstrip W hWmem hWquot
        hvalue hraw hraw_energy hvalue_energy
  let C : ℝ := 2 * capMildGrowthBound eta c T
  let B : ℝ :=
    Real.sqrt (matchedShiftedReactionRawQSquareConstant p M) * X +
      Real.sqrt
        (matchedShiftedReactionRawWSquareConstant p M eta DU) * F
  let q : ℝ → ℝ := fun _s => C * B
  have hC : 0 ≤ C := by
    dsimp only [C, capMildGrowthBound]
    positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) hX)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hq_int : IntervalIntegrable q volume 0 r := intervalIntegrable_const
  have hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) r, 0 ≤ q s := by
    intro _s _hs
    exact mul_nonneg hC hB
  apply capWeightedCoMovingReactionRawDQL2History_intervalIntegrable_of_majorant
    p hM hT heta0 hr Traj W hF2 hq_int hq_nonneg
  intro s hs hsr
  have hnorm := capWeightedCoMovingReactionRawDQL2History_norm_le
    p hM hT hDU heta0 hh hrT hX hF Traj hstrip W hWmem hWquot
      (hvalue s hs) (hraw s hs) (hraw_energy s hs)
      (hvalue_energy s hs) hF2 ⟨hs.1, hsr⟩
  simpa only [q, C, B] using hnorm
theorem wholeLineBUCRawSpatialDifferenceQuotientCLM_norm_le
    (eta h : ℝ) (u : WholeLineBUC) :
    ‖wholeLineBUCRawSpatialDifferenceQuotientCLM eta h u‖ ≤
      (|eta| + 2 * |h⁻¹|) * ‖u‖ := by
  change ‖eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)‖ ≤ _
  calc
    ‖eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)‖ ≤
        ‖eta • u‖ + ‖h⁻¹ • (wholeLineBUCTranslate h u - u)‖ :=
      by
        simpa only using
          (norm_add_le (eta • u) (h⁻¹ • (wholeLineBUCTranslate h u - u)))
    _ = |eta| * ‖u‖ + |h⁻¹| * ‖wholeLineBUCTranslate h u - u‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |eta| * ‖u‖ + |h⁻¹| * (2 * ‖u‖) := by
      gcongr
      calc
        ‖wholeLineBUCTranslate h u - u‖ ≤
            ‖wholeLineBUCTranslate h u‖ + ‖u‖ := by
          simpa only using (norm_sub_le (wholeLineBUCTranslate h u) u)
        _ ≤ ‖u‖ + ‖u‖ :=
          add_le_add (wholeLineBUCTranslate_norm_le h u) le_rfl
        _ = 2 * ‖u‖ := by ring
    _ = (|eta| + 2 * |h⁻¹|) * ‖u‖ := by ring
theorem capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_norm_le
    (p : CMParams) {M T eta R c h r s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hs : s ∈ Set.Ioo (0 : ℝ) r) :
    ‖capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s‖ ≤
      (Real.exp (eta * R) *
        (|eta| + 2 * |h⁻¹|) *
          ((2 / Real.sqrt (4 * Real.pi)) *
            (wholeLineCauchyFluxLip p M *
              dist Traj (wholeLineBUCTranslateTrajectory hT c W)))) *
        (r - s) ^ (-(1 / 2 : ℝ)) := by
  have hsr : s < r := hs.2
  let I₂ := wholeLineCauchyGradientBUCIntegrand p hM hT Traj r s
  let I₁ := wholeLineCauchyGradientBUCIntegrand p hM hT
    (wholeLineBUCTranslateTrajectory hT c W) r s
  let D := wholeLineBUCPointwiseSub I₂ I₁
  have hI : ‖I₂ - I₁‖ ≤
      ((2 / Real.sqrt (4 * Real.pi)) *
        (wholeLineCauchyFluxLip p M *
          dist Traj (wholeLineBUCTranslateTrajectory hT c W))) *
        (r - s) ^ (-(1 / 2 : ℝ)) := by
    simpa only [I₂, I₁] using
      wholeLineCauchyGradientBUCIntegrand_sub_norm_le
        p hM hT Traj (wholeLineBUCTranslateTrajectory hT c W) hsr
  rw [capWeightedCoMovingFluxRawDQBUCHistoryClampedIio, if_pos hsr,
    max_eq_right hs.1.le]
  calc
    ‖capWeightedCoMovingFluxRawDQBUCHistory
        p hM hT eta R c h heta Traj W r s‖ ≤
        Real.exp (eta * R) *
          ‖wholeLineBUCRawSpatialDifferenceQuotientCLM eta h
            (wholeLineBUCTranslate (c * r) D)‖ :=
      capWeightSqrtMulBUC_norm_le eta R heta _
    _ ≤ Real.exp (eta * R) *
        ((|eta| + 2 * |h⁻¹|) *
          ‖wholeLineBUCTranslate (c * r) D‖) := by
      gcongr
      exact wholeLineBUCRawSpatialDifferenceQuotientCLM_norm_le eta h _
    _ ≤ Real.exp (eta * R) *
        ((|eta| + 2 * |h⁻¹|) * ‖D‖) := by
      gcongr
      exact wholeLineBUCTranslate_norm_le_prime (c * r) D
    _ ≤ Real.exp (eta * R) *
        ((|eta| + 2 * |h⁻¹|) * ‖I₂ - I₁‖) := by
      gcongr
      exact (wholeLineBUCPointwiseSub_norm_le_dist I₂ I₁).trans_eq
        (WholeLineBUC.dist_eq_norm_sub I₂ I₁)
    _ ≤ _ := by
      have hexp : 0 ≤ Real.exp (eta * R) := (Real.exp_pos _).le
      have hop : 0 ≤ |eta| + 2 * |h⁻¹| := by positivity
      calc
        Real.exp (eta * R) *
            ((|eta| + 2 * |h⁻¹|) *
              ‖I₂ - I₁‖) ≤
            Real.exp (eta * R) *
              ((|eta| + 2 * |h⁻¹|) *
                (((2 / Real.sqrt (4 * Real.pi)) *
                  (wholeLineCauchyFluxLip p M *
                    dist Traj (wholeLineBUCTranslateTrajectory hT c W))) *
                  (r - s) ^ (-(1 / 2 : ℝ)))) := by
          gcongr
        _ = _ := by ring
theorem capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_norm_le
    (p : CMParams) {M T eta R c h r s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hs : s ∈ Set.Ioo (0 : ℝ) r) :
    ‖capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s‖ ≤
      Real.exp (eta * R) *
        (|eta| + 2 * |h⁻¹|) *
          ((1 + reactionLip p.α M) *
            dist Traj (wholeLineBUCTranslateTrajectory hT c W)) := by
  have hsr : s < r := hs.2
  let I₂ := wholeLineCauchyValueBUCIntegrand p hM hT Traj r s
  let I₁ := wholeLineCauchyValueBUCIntegrand p hM hT
    (wholeLineBUCTranslateTrajectory hT c W) r s
  let D := wholeLineBUCPointwiseSub I₂ I₁
  have hI : ‖I₂ - I₁‖ ≤
      (1 + reactionLip p.α M) *
        dist Traj (wholeLineBUCTranslateTrajectory hT c W) := by
    simpa only [I₂, I₁] using
      wholeLineCauchyValueBUCIntegrand_sub_norm_le
        p hM hT Traj (wholeLineBUCTranslateTrajectory hT c W) hsr.le
  rw [capWeightedCoMovingReactionRawDQBUCHistoryClampedIio, if_pos hsr,
    max_eq_right hs.1.le]
  calc
    ‖capWeightedCoMovingReactionRawDQBUCHistory
        p hM hT eta R c h heta Traj W r s‖ ≤
        Real.exp (eta * R) *
          ‖wholeLineBUCRawSpatialDifferenceQuotientCLM eta h
            (wholeLineBUCTranslate (c * r) D)‖ :=
      capWeightSqrtMulBUC_norm_le eta R heta _
    _ ≤ Real.exp (eta * R) *
        ((|eta| + 2 * |h⁻¹|) *
          ‖wholeLineBUCTranslate (c * r) D‖) := by
      gcongr
      exact wholeLineBUCRawSpatialDifferenceQuotientCLM_norm_le eta h _
    _ ≤ Real.exp (eta * R) *
        ((|eta| + 2 * |h⁻¹|) * ‖D‖) := by
      gcongr
      exact wholeLineBUCTranslate_norm_le_prime (c * r) D
    _ ≤ Real.exp (eta * R) *
        ((|eta| + 2 * |h⁻¹|) * ‖I₂ - I₁‖) := by
      gcongr
      exact (wholeLineBUCPointwiseSub_norm_le_dist I₂ I₁).trans_eq
        (WholeLineBUC.dist_eq_norm_sub I₂ I₁)
    _ ≤ _ := by
      have hexp : 0 ≤ Real.exp (eta * R) := (Real.exp_pos _).le
      have hop : 0 ≤ |eta| + 2 * |h⁻¹| := by positivity
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hI hop) hexp)
/-- The terminal-zero, lower-clamped flux raw-DQ history is Bochner
integrable in `BUC(ℝ)` on every positive restart window.  Its only
terminal singularity is the integrable heat-gradient factor
`(r-s)⁻¹ᐟ²`. -/
theorem capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_norm_integrable
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hr : 0 < r)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    Integrable (fun s =>
      ‖capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s‖)
      (volume.restrict (Set.Ioc (0 : ℝ) r)) := by
  let C : ℝ := Real.exp (eta * R) *
    (|eta| + 2 * |h⁻¹|) *
      ((2 / Real.sqrt (4 * Real.pi)) *
        (wholeLineCauchyFluxLip p M *
          dist Traj (wholeLineBUCTranslateTrajectory hT c W)))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (by positivity))
      (mul_nonneg
        (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg (wholeLineCauchyFluxLip_nonneg p hM) dist_nonneg))
  have hdomII : IntervalIntegrable
      (fun s : ℝ => C * (r - s) ^ (-(1 / 2 : ℝ))) volume 0 r :=
    (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half
      r).const_mul C
  have hdom : Integrable
      (fun s : ℝ => C * (r - s) ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Set.Ioc (0 : ℝ) r)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hdomII
  refine Integrable.mono' hdom
    ((capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_aestronglyMeasurable
      p hM hT heta hr Traj W).norm.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume r)] with s hs hne
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hsr : s < r := lt_of_le_of_ne hs.2 hne
  simpa only [C, mul_assoc] using
    capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_norm_le
      p hM hT heta Traj W ⟨hs.1, hsr⟩
/-- The terminal-zero, lower-clamped reaction raw-DQ history is Bochner
integrable in `BUC(ℝ)` on every positive restart window. -/
theorem capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_norm_integrable
    (p : CMParams) {M T eta R c h r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hr : 0 < r)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    Integrable (fun s =>
      ‖capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s‖)
      (volume.restrict (Set.Ioc (0 : ℝ) r)) := by
  let C : ℝ := Real.exp (eta * R) *
    (|eta| + 2 * |h⁻¹|) *
      ((1 + reactionLip p.α M) *
        dist Traj (wholeLineBUCTranslateTrajectory hT c W))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (by positivity))
      (mul_nonneg
        (add_nonneg zero_le_one (reactionLip_nonneg p.hα hM)) dist_nonneg)
  have hdomII : IntervalIntegrable (fun _s : ℝ => C) volume 0 r :=
    intervalIntegrable_const
  have hdom : Integrable (fun _s : ℝ => C)
      (volume.restrict (Set.Ioc (0 : ℝ) r)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hdomII
  refine Integrable.mono' hdom
    ((capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_aestronglyMeasurable
      p hM hT heta hr Traj W).norm.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume r)] with s hs hne
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hsr : s < r := lt_of_le_of_ne hs.2 hne
  simpa only [C, mul_assoc] using
    capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_norm_le
      p hM hT heta Traj W ⟨hs.1, hsr⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open scoped Interval
open Set Filter MeasureTheory intervalIntegral
namespace Chemotaxis.Paper1
noncomputable section
/-- Exact physical-source Fubini representation for the flux raw-DQ history
on an arbitrary positive restart subwindow `a..r`. -/
theorem capWeightedCoMovingFluxRawDQL2History_local_integral_rep_physical
    (p : CMParams) {M T eta R c h a r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (ha : 0 ≤ a) (har : a < r) (hrT : r ≤ T)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hF2 : ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s).1 x ^ 2) volume)
    (hZint : IntervalIntegrable
      (capWeightedCoMovingFluxRawDQL2History
        p hM hT eta R c h heta Traj W r hF2) volume a r) :
    ((((∫ s in a..r,
        capWeightedCoMovingFluxRawDQL2History
          p hM hT eta R c h heta Traj W r hF2 s) : WholeLineRealL2) :
          ℝ → ℝ) =ᵐ[volume] fun x =>
      ∫ s in a..r,
        capWeightSqrt eta R x *
          movingFrameHeatGradOp c (r - s)
            (rawSpatialDifferenceQuotient eta h (fun y =>
              wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y -
                wholeLineChemotaxisFlux p W.1 y)) x) := by
  have hr : 0 < r := lt_of_le_of_lt ha har
  let Fh := capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
    p hM hT eta R c h heta Traj W r
  let Zbase := wholeLineRealL2Section
    (fun s x => (Fh s).1 x)
    (fun s => (Fh s).1.continuous.aestronglyMeasurable) hF2
  let Ztot := capWeightedCoMovingFluxRawDQL2History
    p hM hT eta R c h heta Traj W r hF2
  have hEq : Ztot =ᵐ[volume.restrict (Set.uIoc a r)] Zbase := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume r)] with s hs hne
    rw [Set.uIoc_of_le har.le] at hs
    have hsr : s < r := lt_of_le_of_ne hs.2 hne
    simp only [Ztot, Zbase, capWeightedCoMovingFluxRawDQL2History,
      if_pos hsr, Fh]
  have hZbaseInt : IntervalIntegrable Zbase volume a r :=
    hZint.congr_ae hEq
  have hFmeas : AEStronglyMeasurable Fh
      (volume.restrict (Set.Ioc a r)) :=
    (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_aestronglyMeasurable
      p hM hT heta hr Traj W).restrict
  have hIoc : Set.Ioc a r ⊆ Set.Ioc (0 : ℝ) r := by
    intro s hs
    exact ⟨lt_of_le_of_lt ha hs.1, hs.2⟩
  have hFnorm : Integrable (fun s => ‖Fh s‖)
      (volume.restrict (Set.Ioc a r)) := by
    have hfull :=
      capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_norm_integrable
        p hM hT (R := R) (c := c) (h := h) heta hr Traj W
    exact hfull.mono_measure (Measure.restrict_mono hIoc le_rfl)
  have hrep := wholeLineRealL2_intervalIntegral_coe_ae_of_buc_history
    har.le hFmeas hFnorm hF2 hZbaseInt
  have hintEq : (∫ s in a..r, Ztot s) = ∫ s in a..r, Zbase s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume r] with s hne hs
    rw [Set.uIoc_of_le har.le] at hs
    have hsr : s < r := lt_of_le_of_ne hs.2 hne
    simp only [Ztot, Zbase, capWeightedCoMovingFluxRawDQL2History,
      if_pos hsr, Fh]
  have hrepBase :
      ((((∫ s in a..r, Ztot s) : WholeLineRealL2) : ℝ → ℝ)
        =ᵐ[volume] fun x => ∫ s in a..r, (Fh s).1 x) := by
    simpa only [hintEq] using hrep
  filter_upwards [hrepBase] with x hx
  rw [hx]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume r] with s hne hs
  rw [Set.uIoc_of_le har.le] at hs
  have hsr : s < r := lt_of_le_of_ne hs.2 hne
  have hs0 : 0 ≤ s := ha.trans hs.1.le
  have hsT : s ∈ Set.Icc (0 : ℝ) T :=
    ⟨hs0, hs.2.trans hrT⟩
  dsimp only [Fh]
  rw [capWeightedCoMovingFluxRawDQBUCHistoryClampedIio,
    if_pos hsr, max_eq_right hs0]
  exact capWeightedCoMovingFluxRawDQBUCHistory_apply_fixedWave_of_lt
    p hM hT heta Traj W hWmem hsT hsr x
/-- Exact physical-source Fubini representation for the reaction raw-DQ
history on an arbitrary positive restart subwindow `a..r`. -/
theorem capWeightedCoMovingReactionRawDQL2History_local_integral_rep_physical
    (p : CMParams) {M T eta R c h a r : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (ha : 0 ≤ a) (har : a < r) (hrT : r ≤ T)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hF2 : ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s).1 x ^ 2) volume)
    (hZint : IntervalIntegrable
      (capWeightedCoMovingReactionRawDQL2History
        p hM hT eta R c h heta Traj W r hF2) volume a r) :
    ((((∫ s in a..r,
        capWeightedCoMovingReactionRawDQL2History
          p hM hT eta R c h heta Traj W r hF2 s) : WholeLineRealL2) :
          ℝ → ℝ) =ᵐ[volume] fun x =>
      ∫ s in a..r,
        capWeightSqrt eta R x *
          movingFrameHeatOp c (r - s)
            (rawSpatialDifferenceQuotient eta h (fun y =>
              wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y -
                wholeLineCauchyShiftedReaction p W.1 y)) x) := by
  have hr : 0 < r := lt_of_le_of_lt ha har
  let Fh := capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
    p hM hT eta R c h heta Traj W r
  let Zbase := wholeLineRealL2Section
    (fun s x => (Fh s).1 x)
    (fun s => (Fh s).1.continuous.aestronglyMeasurable) hF2
  let Ztot := capWeightedCoMovingReactionRawDQL2History
    p hM hT eta R c h heta Traj W r hF2
  have hEq : Ztot =ᵐ[volume.restrict (Set.uIoc a r)] Zbase := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume r)] with s hs hne
    rw [Set.uIoc_of_le har.le] at hs
    have hsr : s < r := lt_of_le_of_ne hs.2 hne
    simp only [Ztot, Zbase, capWeightedCoMovingReactionRawDQL2History,
      if_pos hsr, Fh]
  have hZbaseInt : IntervalIntegrable Zbase volume a r :=
    hZint.congr_ae hEq
  have hFmeas : AEStronglyMeasurable Fh
      (volume.restrict (Set.Ioc a r)) :=
    (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_aestronglyMeasurable
      p hM hT heta hr Traj W).restrict
  have hIoc : Set.Ioc a r ⊆ Set.Ioc (0 : ℝ) r := by
    intro s hs
    exact ⟨lt_of_le_of_lt ha hs.1, hs.2⟩
  have hFnorm : Integrable (fun s => ‖Fh s‖)
      (volume.restrict (Set.Ioc a r)) := by
    have hfull :=
      capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_norm_integrable
        p hM hT (R := R) (c := c) (h := h) heta hr Traj W
    exact hfull.mono_measure (Measure.restrict_mono hIoc le_rfl)
  have hrep := wholeLineRealL2_intervalIntegral_coe_ae_of_buc_history
    har.le hFmeas hFnorm hF2 hZbaseInt
  have hintEq : (∫ s in a..r, Ztot s) = ∫ s in a..r, Zbase s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume r] with s hne hs
    rw [Set.uIoc_of_le har.le] at hs
    have hsr : s < r := lt_of_le_of_ne hs.2 hne
    simp only [Ztot, Zbase, capWeightedCoMovingReactionRawDQL2History,
      if_pos hsr, Fh]
  have hrepBase :
      ((((∫ s in a..r, Ztot s) : WholeLineRealL2) : ℝ → ℝ)
        =ᵐ[volume] fun x => ∫ s in a..r, (Fh s).1 x) := by
    simpa only [hintEq] using hrep
  filter_upwards [hrepBase] with x hx
  rw [hx]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume r] with s hne hs
  rw [Set.uIoc_of_le har.le] at hs
  have hsr : s < r := lt_of_le_of_ne hs.2 hne
  have hs0 : 0 ≤ s := ha.trans hs.1.le
  have hsT : s ∈ Set.Icc (0 : ℝ) T :=
    ⟨hs0, hs.2.trans hrT⟩
  dsimp only [Fh]
  rw [capWeightedCoMovingReactionRawDQBUCHistoryClampedIio,
    if_pos hsr, max_eq_right hs0]
  exact capWeightedCoMovingReactionRawDQBUCHistory_apply_fixedWave_of_lt
    p hM hT heta Traj W hWmem hsT hsr x
end
end Chemotaxis.Paper1
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightedCoMovingRawDQBUCHistory_continuous
    {T : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    Continuous
      (capWeightedCoMovingRawDQBUCHistory hT eta R c h heta Traj W) := by
  have hpair : Continuous (fun s : ℝ =>
      (c * s, wholeLineBUCTrajectoryExtend hT Traj s)) :=
    Continuous.prodMk (continuous_const.mul continuous_id)
      (wholeLineBUCTrajectoryExtend_continuous hT Traj)
  have htrans : Continuous (fun s : ℝ =>
      wholeLineBUCTranslate (c * s)
        (wholeLineBUCTrajectoryExtend hT Traj s)) :=
    wholeLineBUCTranslate_joint_continuous.comp hpair
  have hsub : Continuous (fun s : ℝ => wholeLineBUCPointwiseSub
      (wholeLineBUCTranslate (c * s)
        (wholeLineBUCTrajectoryExtend hT Traj s)) W) := by
    rw [← continuousOn_univ]
    exact wholeLineBUCPointwiseSub_continuousOn
      htrans.continuousOn continuous_const.continuousOn
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp
    ((wholeLineBUCRawSpatialDifferenceQuotientCLM eta h).continuous.comp hsub)
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightedCoMovingRawDQBUCHistoryIcc_continuous
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    Continuous (capWeightedCoMovingRawDQBUCHistoryIcc
      hT hr eta R c h heta Traj W) :=
  (capWeightedCoMovingRawDQBUCHistory_continuous
    hT eta R c h heta Traj W).comp
      (continuous_subtype_val.comp continuous_projIcc)
theorem capWeightedCoMovingRawDQL2ProfileIcc_coe_ae
    {T r s : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W q).1 x ^ 2) volume) :
    (((capWeightedCoMovingRawDQL2ProfileIcc
      hT hr eta R c h heta Traj W hraw2 s : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W s).1 x) :=
  wholeLineRealL2Section_coe_ae _ _ _ s
theorem capWeightedCoMovingRawDQL2ProfileIcc_energy_eq_norm_sq
    {T r s : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W q).1 x ^ 2) volume)
    (hs : s ∈ Set.Icc (0 : ℝ) r) :
    (∫ x : ℝ, capWeight eta R x *
      |rawSpatialDifferenceQuotient eta h (fun y =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W.1 y) x| ^ 2) =
      ‖capWeightedCoMovingRawDQL2ProfileIcc
        hT hr eta R c h heta Traj W hraw2 s‖ ^ 2 := by
  unfold capWeightedCoMovingRawDQL2ProfileIcc
  rw [wholeLineRealL2Section_norm_sq]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    rw [capWeightedCoMovingRawDQBUCHistoryIcc_of_mem
      hT hr eta R c h heta Traj W hs]
    change capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W.1 y) x| ^ 2 =
      (capWeightedCoMovingRawDQBUCHistory
        hT eta R c h heta Traj W s).1 x ^ 2
    rw [capWeightedCoMovingRawDQBUCHistory_apply]
    unfold capWeightedCoMovingRawDQScalar
    exact (capWeightSqrt_mul_sq_eq eta R x _).symm
theorem capWeightedCoMovingRawDQL2ProfileIcc_aestronglyMeasurable
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W q).1 x ^ 2) volume) :
    AEStronglyMeasurable (capWeightedCoMovingRawDQL2ProfileIcc
      hT hr eta R c h heta Traj W hraw2) volume := by
  exact wholeLineRealL2Section_aestronglyMeasurable_of_continuous_buc
    (capWeightedCoMovingRawDQBUCHistoryIcc_continuous
      hT hr eta R c h heta Traj W) hraw2
theorem capWeightedCoMovingRawDQL2ProfileIcc_intervalIntegrable_of_bound
    {T r B : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W q).1 x ^ 2) volume)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) r,
      ‖capWeightedCoMovingRawDQL2ProfileIcc
        hT hr eta R c h heta Traj W hraw2 s‖ ≤ B) :
    IntervalIntegrable (capWeightedCoMovingRawDQL2ProfileIcc
      hT hr eta R c h heta Traj W hraw2) volume 0 r := by
  have hconst : IntervalIntegrable (fun _ : ℝ => B) volume 0 r :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr] at hconst ⊢
  apply Integrable.mono' hconst
  · exact (capWeightedCoMovingRawDQL2ProfileIcc_aestronglyMeasurable
      hT hr eta R c h heta Traj W hraw2).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound s hs
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped Interval RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
theorem exists_wholeLineRealL2_threeLeg_interval_with_coeff
    {a b A k : ℝ} (hab : a ≤ b)
    (Z₀ : WholeLineRealL2) (ZG ZR : ℝ → WholeLineRealL2)
    (f₀ fG fR gG gR : ℝ → ℝ)
    (hZG_int : IntervalIntegrable ZG volume a b)
    (hZR_int : IntervalIntegrable ZR volume a b)
    (hgG_int : IntervalIntegrable gG volume a b)
    (hgR_int : IntervalIntegrable gR volume a b)
    (hZ₀ : ‖Z₀‖ ≤ A)
    (hZG : ∀ s ∈ Set.Icc a b, ‖ZG s‖ ≤ gG s)
    (hZR : ∀ s ∈ Set.Icc a b, ‖ZR s‖ ≤ gR s)
    (hZ₀_rep : ((Z₀ : ℝ → ℝ) =ᵐ[volume] f₀))
    (hZG_rep : (((∫ s in a..b, ZG s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fG)
    (hZR_rep : (((∫ s in a..b, ZR s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fR) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => f₀ x + k * fG x + fR x) ∧
      ‖Z‖ ≤ A + |k| * (∫ s in a..b, gG s) + ∫ s in a..b, gR s := by
  let G : WholeLineRealL2 := ∫ s in a..b, ZG s
  let R : WholeLineRealL2 := ∫ s in a..b, ZR s
  let Z : WholeLineRealL2 := (Z₀ + k • G) + R
  have hGnorm : ‖G‖ ≤ ∫ s in a..b, gG s := by
    dsimp only [G]
    exact wholeLineRealL2_intervalIntegral_norm_le_of_majorant
      hab hZG_int hgG_int hZG
  have hRnorm : ‖R‖ ≤ ∫ s in a..b, gR s := by
    dsimp only [R]
    exact wholeLineRealL2_intervalIntegral_norm_le_of_majorant
      hab hZR_int hgR_int hZR
  refine ⟨Z, ?_, ?_⟩
  · have hadd₀ : (((Z₀ + k • G : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => Z₀ x + (k • G) x) := Lp.coeFn_add Z₀ (k • G)
    have hadd₁ : ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => (Z₀ + k • G) x + R x) := by
      exact Lp.coeFn_add (Z₀ + k • G) R
    have hsmul : (((k • G : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => k * G x) := by
      exact Lp.coeFn_smul k G
    filter_upwards [hadd₀, hadd₁, hsmul, hZ₀_rep, hZG_rep, hZR_rep]
      with x ha₀ ha₁ hk h₀ hG hR
    calc
      Z x = (Z₀ + k • G) x + R x := ha₁
      _ = (Z₀ x + (k • G) x) + R x := by rw [ha₀]
      _ = (Z₀ x + k * G x) + R x := by rw [hk]
      _ = f₀ x + k * fG x + fR x := by
        dsimp only [G, R] at hG hR ⊢
        rw [h₀, hG, hR]
  · calc
      ‖Z‖ ≤ ‖Z₀‖ + ‖k • G‖ + ‖R‖ := by
        dsimp only [Z]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖Z₀‖ + |k| * ‖G‖ + ‖R‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ A + |k| * (∫ s in a..b, gG s) + ∫ s in a..b, gR s := by
        gcongr
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Real Set
open scoped Interval RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Identify the three-leg `L²` assembly with a prescribed canonical target
representative.  This is the last abstract Hilbert-space step before inserting
the concrete heat/source estimates. -/
theorem wholeLineRealL2_norm_le_of_threeLeg_interval_with_coeff
    {a b A k : ℝ} (hab : a ≤ b)
    (P Z₀ : WholeLineRealL2) (ZG ZR : ℝ → WholeLineRealL2)
    (target f₀ fG fR gG gR : ℝ → ℝ)
    (hZG_int : IntervalIntegrable ZG volume a b)
    (hZR_int : IntervalIntegrable ZR volume a b)
    (hgG_int : IntervalIntegrable gG volume a b)
    (hgR_int : IntervalIntegrable gR volume a b)
    (hZ₀ : ‖Z₀‖ ≤ A)
    (hZG : ∀ s ∈ Set.Icc a b, ‖ZG s‖ ≤ gG s)
    (hZR : ∀ s ∈ Set.Icc a b, ‖ZR s‖ ≤ gR s)
    (hP_rep : ((P : ℝ → ℝ) =ᵐ[volume] target))
    (hZ₀_rep : ((Z₀ : ℝ → ℝ) =ᵐ[volume] f₀))
    (hZG_rep : (((∫ s in a..b, ZG s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fG)
    (hZR_rep : (((∫ s in a..b, ZR s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fR)
    (hidentity : ∀ x, target x = f₀ x + k * fG x + fR x) :
    ‖P‖ ≤ A + |k| * (∫ s in a..b, gG s) + ∫ s in a..b, gR s := by
  rcases exists_wholeLineRealL2_threeLeg_interval_with_coeff
      hab Z₀ ZG ZR f₀ fG fR gG gR hZG_int hZR_int hgG_int hgR_int
      hZ₀ hZG hZR hZ₀_rep hZG_rep hZR_rep with ⟨Z, hZrep, hZnorm⟩
  have hPZ : P = Z := by
    apply Lp.ext
    filter_upwards [hP_rep, hZrep] with x hP hZ
    rw [hP, hZ, hidentity x]
  rw [hPZ]
  exact hZnorm
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval RealInnerProductSpace
open Chemotaxis

theorem solution
    (p : CMParams) {M T Brel DU eta R c h a r X0 F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hh : h ≠ 0) (habs : |h| ≤ 1)
    (ha0 : 0 ≤ a) (har : a < r) (hrT : r ≤ T)
    (hX0 : 0 ≤ X0) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hWpos : ∀ x, 0 < W.1 x)
    (hbase : ∀ x, |(W.1 (x + h) - W.1 x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(W.1 (x + h) - W.1 x) / h| ≤
        Brel * (theta * W.1 (x + h) + (1 - theta) * W.1 x))
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X0 ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2)
    (hidentity : ∀ x,
      capWeightSqrt eta R x *
          rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj r).1 (y + c * r) -
              W.1 y) x =
        capWeightSqrt eta R x *
          movingFrameHeatOp c (r - a)
            (rawSpatialDifferenceQuotient eta h (fun y =>
              (wholeLineBUCTrajectoryExtend hT Traj a).1 (y + c * a) -
                W.1 y)) x +
        (-p.χ) * (∫ s in a..r,
          capWeightSqrt eta R x *
            movingFrameHeatGradOp c (r - s)
              (rawSpatialDifferenceQuotient eta h (fun y =>
                wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y -
                  wholeLineChemotaxisFlux p W.1 y)) x) +
        ∫ s in a..r,
          capWeightSqrt eta R x *
            movingFrameHeatOp c (r - s)
              (rawSpatialDifferenceQuotient eta h (fun y =>
                wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y -
                  wholeLineCauchyShiftedReaction p W.1 y)) x) :
    let hr0 : 0 ≤ r := ha0.trans har.le
    let hraw' : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x : ℝ =>
        capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) volume := by
      intro s hs
      simpa only [rawSpatialDifferenceQuotient] using hraw s hs
    let hP2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
      hT hr0 eta R c h heta0 Traj W hraw'
    let P := capWeightedCoMovingRawDQL2ProfileIcc
      hT hr0 eta R c h heta0 Traj W hP2
    ‖P r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
      |p.χ| * (∫ s in a..r,
        rawDQFluxMajorant p M Brel DU eta c T h ‖P s‖ F (r - s)) +
      ∫ s in a..r,
        rawDQReactionMajorant p M DU eta c T ‖P s‖ F := by
  dsimp only
  have hr0 : 0 ≤ r := ha0.trans har.le
  have hr : 0 < r := lt_of_le_of_lt ha0 har
  have hraw' : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x : ℝ =>
      capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
            W.1 y) x| ^ 2) volume := by
    intro s hs
    simpa only [rawSpatialDifferenceQuotient] using hraw s hs
  let hP2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
    hT hr0 eta R c h heta0 Traj W hraw'
  let P := capWeightedCoMovingRawDQL2ProfileIcc
    hT hr0 eta R c h heta0 Traj W hP2
  have hPbound : ∀ s ∈ Set.Icc (0 : ℝ) r, ‖P s‖ ≤ X0 := by
    intro s hs
    apply (sq_le_sq₀ (norm_nonneg (P s)) hX0).mp
    rw [← capWeightedCoMovingRawDQL2ProfileIcc_energy_eq_norm_sq
      hT hr0 eta R c h heta0 Traj W hP2 hs]
    simpa only [rawSpatialDifferenceQuotient] using hraw_energy s hs
  have hPint0 : IntervalIntegrable P volume 0 r := by
    exact capWeightedCoMovingRawDQL2ProfileIcc_intervalIntegrable_of_bound
      hT hr0 eta R c h heta0 Traj W hP2 hPbound
  have huIcc : Set.uIcc a r ⊆ Set.uIcc (0 : ℝ) r := by
    rw [Set.uIcc_of_le har.le, Set.uIcc_of_le hr0]
    exact Set.Icc_subset_Icc_left ha0
  have hPint : IntervalIntegrable P volume a r := hPint0.mono_set huIcc
  let C0 : ℝ := 2 * capMildGrowthBound eta c T * eta
  let C1 : ℝ := 2 * capMildGrowthBound eta c T *
    (2 / Real.sqrt (4 * Real.pi))
  let AQ : ℝ := Real.sqrt (matchedFluxRawQSquareConstant p M eta)
  let AW : ℝ :=
    Real.sqrt (matchedFluxRawWSquareConstant p M Brel DU eta h)
  let RQ : ℝ := Real.sqrt (matchedShiftedReactionRawQSquareConstant p M)
  let RW : ℝ :=
    Real.sqrt (matchedShiftedReactionRawWSquareConstant p M eta DU)
  let gG : ℝ → ℝ := fun s =>
    rawDQFluxMajorant p M Brel DU eta c T h ‖P s‖ F (r - s)
  let gR : ℝ → ℝ := fun s =>
    rawDQReactionMajorant p M DU eta c T ‖P s‖ F
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0, capMildGrowthBound]
    positivity
  have hC1 : 0 ≤ C1 := by
    dsimp only [C1, capMildGrowthBound]
    positivity
  have hAQ : 0 ≤ AQ := Real.sqrt_nonneg _
  have hAW : 0 ≤ AW := Real.sqrt_nonneg _
  have hRQ : 0 ≤ RQ := Real.sqrt_nonneg _
  have hRW : 0 ≤ RW := Real.sqrt_nonneg _
  have hk0 : IntervalIntegrable
      (fun s : ℝ => C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) volume 0 r :=
    intervalIntegrable_const_add_mul_invSqrt_sub
  have hk : IntervalIntegrable
      (fun s : ℝ => C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) volume a r :=
    hk0.mono_set huIcc
  have hbG : IntervalIntegrable
      (fun s : ℝ => AQ * ‖P s‖ + AW * F) volume a r := by
    exact (hPint.norm.const_mul AQ).add intervalIntegrable_const
  have hBG : 0 ≤ AQ * X0 + AW * F :=
    add_nonneg (mul_nonneg hAQ hX0) (mul_nonneg hAW hF)
  have hgGcrude : IntervalIntegrable
      (fun s : ℝ =>
        (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) *
          (AQ * X0 + AW * F)) volume a r := hk.mul_const _
  have hgG_int : IntervalIntegrable gG volume a r := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le har.le] at hk
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le har.le] at hbG
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le har.le] at hgGcrude
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le har.le]
    apply Integrable.mono' hgGcrude
    · exact hk.aestronglyMeasurable.mul hbG.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs0r : s ∈ Set.Icc (0 : ℝ) r := ⟨ha0.trans hs.1, hs.2⟩
      have hk_nonneg : 0 ≤ C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ)) :=
        add_nonneg hC0
          (mul_nonneg hC1 (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
      have hb_nonneg : 0 ≤ AQ * ‖P s‖ + AW * F :=
        add_nonneg (mul_nonneg hAQ (norm_nonneg _)) (mul_nonneg hAW hF)
      have hb_le : AQ * ‖P s‖ + AW * F ≤ AQ * X0 + AW * F := by
        gcongr
        exact hPbound s hs0r
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact mul_le_mul_of_nonneg_left hb_le hk_nonneg
      · simpa only [gG, rawDQFluxMajorant, C0, C1, AQ, AW] using
          mul_nonneg hk_nonneg hb_nonneg
  have hbR : IntervalIntegrable
      (fun s : ℝ => RQ * ‖P s‖ + RW * F) volume a r := by
    exact (hPint.norm.const_mul RQ).add intervalIntegrable_const
  have hgR_int : IntervalIntegrable gR volume a r := by
    simpa only [gR, rawDQReactionMajorant, RQ, RW] using
      hbR.const_mul (2 * capMildGrowthBound eta c T)
  have hWquot : ∀ x, |spatialDifferenceQuotient h W.1 x| ≤ DU := by
    intro x
    simpa only [spatialDifferenceQuotient] using hbase x
  let hGF2 := capWeightedCoMovingFluxRawDQBUCHistoryClampedIio_sq_integrable
    p hM hT hBrel hDU heta0 heta1 hh hr hrT hX0 hF Traj hstrip W
      hWmem hWpos hbase hrelative hvalue hraw hraw_energy hvalue_energy
  let hRF2 := capWeightedCoMovingReactionRawDQBUCHistoryClampedIio_sq_integrable
    p hM hT hDU heta0 hh hr hrT hX0 hF Traj hstrip W hWmem hWquot
      hvalue hraw hraw_energy hvalue_energy
  let ZG : ℝ → WholeLineRealL2 := capWeightedCoMovingFluxRawDQL2History
    p hM hT eta R c h heta0 Traj W r hGF2
  let ZR : ℝ → WholeLineRealL2 := capWeightedCoMovingReactionRawDQL2History
    p hM hT eta R c h heta0 Traj W r hRF2
  have hZG0 : IntervalIntegrable ZG volume 0 r := by
    simpa only [ZG, hGF2] using
      capWeightedCoMovingFluxRawDQL2History_intervalIntegrable_of_uniform_cap
        p hM hT hBrel hDU heta0 heta1 hh hr hrT hX0 hF Traj hstrip W
          hWmem hWpos hbase hrelative hvalue hraw hraw_energy hvalue_energy
  have hZR0 : IntervalIntegrable ZR volume 0 r := by
    simpa only [ZR, hRF2] using
      capWeightedCoMovingReactionRawDQL2History_intervalIntegrable_of_uniform_cap
        p hM hT hDU heta0 hh hr hrT hX0 hF Traj hstrip W hWmem hWquot
          hvalue hraw hraw_energy hvalue_energy
  have hZG_int : IntervalIntegrable ZG volume a r := hZG0.mono_set huIcc
  have hZR_int : IntervalIntegrable ZR volume a r := hZR0.mono_set huIcc
  have hZG : ∀ s ∈ Set.Icc a r, ‖ZG s‖ ≤ gG s := by
    intro s hs
    by_cases hsr : s < r
    · have hs0r : s ∈ Set.Icc (0 : ℝ) r := ⟨ha0.trans hs.1, hs.2⟩
      have hE : (∫ x : ℝ, capWeight eta R x *
          |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
              W.1 x) +
            spatialDifferenceQuotient h (fun y =>
              (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
                W.1 y) x| ^ 2) ≤ ‖P s‖ ^ 2 := by
        rw [← capWeightedCoMovingRawDQL2ProfileIcc_energy_eq_norm_sq
          hT hr0 eta R c h heta0 Traj W hP2 hs0r]
        rfl
      have hnorm := capWeightedCoMovingFluxRawDQL2History_norm_le
        p hM hT hBrel hDU heta0 heta1 hh hrT (norm_nonneg (P s)) hF
          Traj hstrip W hWmem hWpos hbase hrelative (hvalue s hs0r)
          (hraw s hs0r) hE (hvalue_energy s hs0r) hGF2
          ⟨hs0r.1, hsr⟩
      simpa only [ZG, gG, rawDQFluxMajorant] using hnorm
    · have hsr' : ¬ s < r := hsr
      have hsEq : s = r := le_antisymm hs.2 (not_lt.mp hsr)
      subst s
      change ‖capWeightedCoMovingFluxRawDQL2History
        p hM hT eta R c h heta0 Traj W r hGF2 r‖ ≤ gG r
      rw [capWeightedCoMovingFluxRawDQL2History, if_neg (lt_irrefl r),
        norm_zero]
      dsimp only [gG, rawDQFluxMajorant]
      exact mul_nonneg
        (add_nonneg hC0 (mul_nonneg hC1 (Real.rpow_nonneg (by norm_num) _)))
        (add_nonneg
          (mul_nonneg hAQ (norm_nonneg _)) (mul_nonneg hAW hF))
  have hZR : ∀ s ∈ Set.Icc a r, ‖ZR s‖ ≤ gR s := by
    intro s hs
    by_cases hsr : s < r
    · have hs0r : s ∈ Set.Icc (0 : ℝ) r := ⟨ha0.trans hs.1, hs.2⟩
      have hE : (∫ x : ℝ, capWeight eta R x *
          |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
              W.1 x) +
            spatialDifferenceQuotient h (fun y =>
              (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
                W.1 y) x| ^ 2) ≤ ‖P s‖ ^ 2 := by
        rw [← capWeightedCoMovingRawDQL2ProfileIcc_energy_eq_norm_sq
          hT hr0 eta R c h heta0 Traj W hP2 hs0r]
        rfl
      have hnorm := capWeightedCoMovingReactionRawDQL2History_norm_le
        p hM hT hDU heta0 hh hrT (norm_nonneg (P s)) hF Traj hstrip W
          hWmem hWquot (hvalue s hs0r) (hraw s hs0r) hE
          (hvalue_energy s hs0r) hRF2 ⟨hs0r.1, hsr⟩
      simpa only [ZR, gR, rawDQReactionMajorant] using hnorm
    · have hsEq : s = r := le_antisymm hs.2 (not_lt.mp hsr)
      subst s
      change ‖capWeightedCoMovingReactionRawDQL2History
        p hM hT eta R c h heta0 Traj W r hRF2 r‖ ≤ gR r
      rw [capWeightedCoMovingReactionRawDQL2History,
        if_neg (lt_irrefl r), norm_zero]
      dsimp only [gR, rawDQReactionMajorant]
      exact mul_nonneg
        (mul_nonneg (by norm_num)
          (show 0 ≤ capMildGrowthBound eta c T by
            dsimp only [capMildGrowthBound]
            positivity))
        (add_nonneg
          (mul_nonneg hRQ (norm_nonneg _)) (mul_nonneg hRW hF))
  let f : WholeLineBUC := wholeLineBUCPointwiseSub
    (wholeLineBUCTranslate (c * a) (wholeLineBUCTrajectoryExtend hT Traj a)) W
  have ha0r : a ∈ Set.Icc (0 : ℝ) r := ⟨ha0, har.le⟩
  have hcap : Integrable (fun y : ℝ => capWeight eta R y * |f.1 y| ^ 2) := by
    simpa only [f, wholeLineBUCPointwiseSub_apply,
      wholeLineBUCTranslate_apply] using hvalue a ha0r
  have hcapE : (∫ y : ℝ, capWeight eta R y * |f.1 y| ^ 2) ≤ F ^ 2 := by
    simpa only [f, wholeLineBUCPointwiseSub_apply,
      wholeLineBUCTranslate_apply] using hvalue_energy a ha0r
  have hq : 0 < r - a := sub_pos.mpr har
  have hqT : r - a ≤ T := by linarith
  rcases exists_capWeightedMovingHeat_rawDQL2_le_const_add_invSqrt
      heta0 hq hqT hh habs hF f hcap hcapE with ⟨Z0, hZ0rep, hZ0norm⟩
  have hPrep : (((P r : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => capWeightSqrt eta R x *
        rawSpatialDifferenceQuotient eta h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj r).1 (y + c * r) -
            W.1 y) x) := by
    filter_upwards [capWeightedCoMovingRawDQL2ProfileIcc_coe_ae
      hT hr0 eta R c h heta0 Traj W hP2 (s := r)] with x hx
    rw [hx, capWeightedCoMovingRawDQBUCHistoryIcc_of_mem
      hT hr0 eta R c h heta0 Traj W ⟨hr0, le_rfl⟩]
    exact capWeightedCoMovingRawDQBUCHistory_apply
      hT eta R c h heta0 Traj W
  have hZGrep :=
    capWeightedCoMovingFluxRawDQL2History_local_integral_rep_physical
      p hM hT heta0 ha0 har hrT Traj W hWmem hGF2 hZG_int
  have hZRrep :=
    capWeightedCoMovingReactionRawDQL2History_local_integral_rep_physical
      p hM hT heta0 ha0 har hrT Traj W hWmem hRF2 hZR_int
  have hmain := wholeLineRealL2_norm_le_of_threeLeg_interval_with_coeff
    har.le (P r) Z0 ZG ZR
    (fun x => capWeightSqrt eta R x *
      rawSpatialDifferenceQuotient eta h (fun y =>
        (wholeLineBUCTrajectoryExtend hT Traj r).1 (y + c * r) - W.1 y) x)
    (fun x => capWeightSqrt eta R x *
      movingFrameHeatOp c (r - a)
        (rawSpatialDifferenceQuotient eta h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj a).1 (y + c * a) - W.1 y)) x)
    (fun x => ∫ s in a..r,
      capWeightSqrt eta R x * movingFrameHeatGradOp c (r - s)
        (rawSpatialDifferenceQuotient eta h (fun y =>
          wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y -
            wholeLineChemotaxisFlux p W.1 y)) x)
    (fun x => ∫ s in a..r,
      capWeightSqrt eta R x * movingFrameHeatOp c (r - s)
        (rawSpatialDifferenceQuotient eta h (fun y =>
          wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y -
            wholeLineCauchyShiftedReaction p W.1 y)) x)
    gG gR hZG_int hZR_int hgG_int hgR_int hZ0norm hZG hZR
    hPrep (by
      filter_upwards [hZ0rep] with x hx
      exact hx)
    hZGrep hZRrep hidentity
  simpa only [gG, gR, rawDQHomogeneousMajorant, abs_neg] using hmain
