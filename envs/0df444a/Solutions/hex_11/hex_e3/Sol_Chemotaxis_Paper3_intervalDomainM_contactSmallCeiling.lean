-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_contactSmallCeiling
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:34:03.373715+00:00
-- url     : https://prove2.me/submissions/1aead862-7bb7-4a5a-a8c2-d8c4f98d7216

import Definitions.hex_d7.hex_48.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatT0RestartDerivativeData
import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
import Definitions.hex_28.hex_e7.Def_Chemotaxis_Paper2_IntervalDomainMClassicalRestartPointwise
import Definitions.hex_dd.hex_c8.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildHolderBootstrap
import Definitions.hex_81.hex_bb.Def_Chemotaxis_Paper2_IntervalTruncatedWeakBarrierComparison
import Definitions.hex_00.hex_12.Def_Chemotaxis_Paper3_CompactMinDanskin
import Definitions.hex_7d.hex_d8.Def_Chemotaxis_Paper3_IntervalDomainMPositiveStripSquareHeat
import Definitions.hex_74.hex_5f.Def_Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearCompactFamily
import Definitions.hex_b0.hex_97.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMPositiveLogisticPart1
import Definitions.hex_e7.hex_11.Def_Chemotaxis_Paper3_IntervalDomainPositiveTimeHeatKernelFloor
import Definitions.hex_76.hex_e8.Def_Chemotaxis_Paper3_IntervalDoubleShiftSquareHeatBarrier
import Mathlib
import Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound
import Theorems.hex_81.hex_31.Thm_Chemotaxis_Paper2_BFormPositiveDatumNegPart_NeumannLinearDriftComparisonForRegularSolutions_neumann_interval_comparison_with_drift
import Theorems.hex_1f.hex_7b.Thm_Chemotaxis_Paper2_IntervalDomainM_semigroupRestartDuhamelM_continuousOn_IccM
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_82.hex_e3.Thm_Chemotaxis_Paper3_halfRestartSliceSqrtSeed_integral_lower_of_holder_point
import Theorems.hex_2f.hex_51.Thm_Chemotaxis_Paper3_intervalDomainM_classical_linearSuperSolution
import Theorems.hex_0a.hex_24.Thm_Chemotaxis_Paper3_intervalDomainM_globalBounded_eventual_right_time_equi

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem elliptic_deriv_bound
    {w Src : ℝ → ℝ} {μ B Mw : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hMw : 0 ≤ Mw)
    (hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv w) y)
    (hd2c : ContinuousOn (deriv (deriv w)) (Set.Ioo (0 : ℝ) 1))
    (hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) y = μ * w y - Src y)
    (hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |Src y| ≤ B)
    (hw_bd : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |w y| ≤ Mw)
    (hNeu0 : Filter.Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv w y| ≤ μ * Mw + B := by
  intro y hy
  -- The second derivative is bounded on the interior.
  have hbd2 : ∀ r ∈ Set.Ioo (0:ℝ) 1, |deriv (deriv w) r| ≤ μ * Mw + B := by
    intro r hr
    rw [hPDE r hr]
    calc |μ * w r - Src r| = |μ * w r + -(Src r)| := by ring_nf
      _ ≤ |μ * w r| + |-(Src r)| := abs_add_le _ _
      _ = |μ * w r| + |Src r| := by rw [abs_neg]
      _ ≤ μ * Mw + B := by
          rw [abs_mul, abs_of_nonneg hμ]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hw_bd r hr) hμ) (hSrc r hr)
  -- FTC on `[z, y] ⊂ (0,1)`: `w'(y) − w'(z) = ∫_z^y w''`.
  have hFTC : ∀ z ∈ Set.Ioo (0:ℝ) y,
      |deriv w y - deriv w z| ≤ μ * Mw + B := by
    intro z hz
    have hzy : z < y := hz.2
    have hsub : Set.uIcc z y ⊆ Set.Ioo (0:ℝ) 1 := by
      rw [Set.uIcc_of_le hzy.le]
      intro r hr
      exact ⟨lt_of_lt_of_le hz.1 hr.1, lt_of_le_of_lt hr.2 hy.2⟩
    have hderiv : ∀ r ∈ Set.uIcc z y,
        HasDerivAt (deriv w) (deriv (deriv w) r) r := fun r hr =>
      (hd2 r (hsub hr)).hasDerivAt
    have hint : IntervalIntegrable (deriv (deriv w)) MeasureTheory.volume z y := by
      apply ContinuousOn.intervalIntegrable
      exact hd2c.mono hsub
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [← heq]
    calc |∫ r in z..y, deriv (deriv w) r|
        ≤ (μ * Mw + B) * |y - z| := by
          rw [← Real.norm_eq_abs]
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro r hr
          rw [Set.uIoc_of_le hzy.le] at hr
          rw [Real.norm_eq_abs]
          exact hbd2 r ⟨lt_trans hz.1 hr.1, lt_of_le_of_lt hr.2 hy.2⟩
      _ ≤ (μ * Mw + B) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_pos (sub_pos.mpr hzy)]
          linarith [hz.1, hy.2]
      _ = μ * Mw + B := mul_one _
  -- Send `z → 0⁺` along the Neumann pivot.
  have hclose : ∀ z ∈ Set.Ioo (0:ℝ) y,
      |deriv w y| ≤ μ * Mw + B + |deriv w z| := by
    intro z hz
    calc |deriv w y| = |(deriv w y - deriv w z) + deriv w z| := by ring_nf
      _ ≤ |deriv w y - deriv w z| + |deriv w z| := abs_add_le _ _
      _ ≤ μ * Mw + B + |deriv w z| := by linarith [hFTC z hz]
  have htends : Filter.Tendsto (fun z => μ * Mw + B + |deriv w z|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ * Mw + B + |(0:ℝ)|)) :=
    (tendsto_const_nhds.add (hNeu0.abs))
  have hlim : |deriv w y| ≤ μ * Mw + B + |(0:ℝ)| := by
    apply ge_of_tendsto htends
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    exact hclose z hz
  simpa using hlim
end Chemotaxis.MinPersistenceAtoms
end
end

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Power-source bound.**  `|ν·u^γ| ≤ ν·M'^γ` for `0 ≤ u ≤ M'`, `0 ≤ γ`,
`0 ≤ ν`. -/
theorem power_source_abs_le
    {ν γ M' u : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hu_nonneg : 0 ≤ u) (hu_le : u ≤ M') :
    |ν * u ^ γ| ≤ ν * M' ^ γ := by
  have hpow_nonneg : 0 ≤ u ^ γ := Real.rpow_nonneg hu_nonneg γ
  have hprod_nonneg : 0 ≤ ν * u ^ γ := mul_nonneg hν hpow_nonneg
  rw [abs_of_nonneg hprod_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_nonneg hu_le hγ) hν
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Elliptic coefficient bounds (the B4 atom).**  A nonnegative interior
solution `w` of the 1-d elliptic identity `w'' = μ w − Src` with `|Src| ≤ B`
and homogeneous Neumann endpoints satisfies `w ≤ B/μ` and the slab-independent
derivative bounds `|w'| ≤ 2B`, `|w''| ≤ 2B` on `(0,1)`. -/
theorem elliptic_coeff_bounds
    {w Src : ℝ → ℝ} {μ B : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B)
    (hcont : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ w y)
    (hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv w) y)
    (hd2c : ContinuousOn (deriv (deriv w)) (Set.Ioo (0 : ℝ) 1))
    (hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) y = μ * w y - Src y)
    (hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |Src y| ≤ B)
    (hwnn : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w y)
    (hNeu0 : Filter.Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hNeu1 : Filter.Tendsto (deriv w) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    (∀ y ∈ Set.Ioo (0:ℝ) 1, w y ≤ B / μ) ∧
      (∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv w y| ≤ 2 * B) ∧
      (∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv (deriv w) y| ≤ 2 * B) := by
  -- Sup bound `w ≤ B/μ` on the closed interval, restricted to the interior.
  have hsup_Icc := elliptic_sup_bound hμ hcont hd1 hd2 hPDE hSrc hNeu0 hNeu1
  have hsup : ∀ y ∈ Set.Ioo (0:ℝ) 1, w y ≤ B / μ := fun y hy =>
    hsup_Icc y (Set.Ioo_subset_Icc_self hy)
  have hBμ_nonneg : 0 ≤ B / μ := div_nonneg hB hμ.le
  -- `|w| ≤ B/μ` on the interior (using `0 ≤ w`).
  have hw_bd : ∀ y ∈ Set.Ioo (0:ℝ) 1, |w y| ≤ B / μ := by
    intro y hy
    rw [abs_of_nonneg (hwnn y hy)]
    exact hsup y hy
  -- `μ·(B/μ) + B = 2B`.
  have hμcancel : μ * (B / μ) + B = 2 * B := by
    field_simp
    ring
  -- Derivative bound via `elliptic_deriv_bound` with `Mw := B/μ`.
  have hderiv := elliptic_deriv_bound hμ.le hB hBμ_nonneg hd2 hd2c hPDE hSrc
    hw_bd hNeu0
  have hd_bd : ∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv w y| ≤ 2 * B := by
    intro y hy
    have := hderiv y hy
    rwa [hμcancel] at this
  -- Second-derivative bound straight from the identity.
  have hd2_bd : ∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv (deriv w) y| ≤ 2 * B := by
    intro y hy
    rw [hPDE y hy]
    calc |μ * w y - Src y| ≤ |μ * w y| + |Src y| := by
          rw [sub_eq_add_neg]
          exact le_trans (abs_add_le _ _) (by rw [abs_neg])
      _ ≤ μ * (B / μ) + B := by
          refine add_le_add ?_ (hSrc y hy)
          rw [abs_mul, abs_of_pos hμ]
          exact mul_le_mul_of_nonneg_left (hw_bd y hy) hμ.le
      _ = 2 * B := hμcancel
  exact ⟨hsup, hd_bd, hd2_bd⟩
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Chemical v-slice coefficient bounds.**  From the `C²` / elliptic-identity
/ Neumann / nonnegativity facts of a classical chemical slice `v` (source
`ν·u^γ`, `0 ≤ u ≤ M'`), the resolver derivative bounds `|v_x|, |v_xx| ≤ 2νM'^γ`
on the open interior. -/
theorem v_slice_coeff_bounds
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {M' : ℝ}
    (hM' : 0 ≤ M')
    (hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift v) (Set.Ioo (0 : ℝ) 1))
    (hv_cont : ContinuousOn (intervalDomainLift v) (Set.Icc (0 : ℝ) 1))
    (hv_nonneg : ∀ y, 0 ≤ intervalDomainLift v y)
    (hu_nonneg : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ intervalDomainLift u y)
    (hu_le : ∀ y ∈ Set.Ioo (0 : ℝ) 1, intervalDomainLift u y ≤ M')
    (hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (intervalDomainLift v)) y
        = p.μ * intervalDomainLift v y - p.ν * (intervalDomainLift u y) ^ p.γ)
    (hNeu0 : Tendsto (deriv (intervalDomainLift v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hNeu1 : Tendsto (deriv (intervalDomainLift v)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    (∀ y ∈ Set.Ioo (0:ℝ) 1, |deriv (intervalDomainLift v) y| ≤ 2 * (p.ν * M' ^ p.γ)) ∧
      (∀ y ∈ Set.Ioo (0:ℝ) 1,
        |deriv (deriv (intervalDomainLift v)) y| ≤ 2 * (p.ν * M' ^ p.γ)) := by
  set B : ℝ := p.ν * M' ^ p.γ with hB_def
  have hB_nonneg : 0 ≤ B := by
    rw [hB_def]; exact mul_nonneg p.hν.le (Real.rpow_nonneg hM' _)
  -- Differentiability data from `C²`.
  have hd1 : ∀ y ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (intervalDomainLift v) y :=
    fun y hy => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).1.differentiableAt
  have hd2 : ∀ y ∈ Set.Ioo (0:ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift v)) y :=
    fun y hy => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).2.differentiableAt
  have hdv1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift v)) (Set.Ioo (0:ℝ) 1) :=
    hv_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdv0 : ContDiffOn ℝ 0 (deriv (deriv (intervalDomainLift v))) (Set.Ioo (0:ℝ) 1) :=
    hdv1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2c : ContinuousOn (deriv (deriv (intervalDomainLift v))) (Set.Ioo (0:ℝ) 1) :=
    hdv0.continuousOn
  -- Source bound `|ν·u^γ| ≤ B`.
  have hSrc : ∀ y ∈ Set.Ioo (0:ℝ) 1,
      |p.ν * (intervalDomainLift u y) ^ p.γ| ≤ B :=
    fun y hy => power_source_abs_le p.hν.le p.hγ.le (hu_nonneg y hy) (hu_le y hy)
  -- Apply the B4 atom.
  have hbounds := elliptic_coeff_bounds (w := intervalDomainLift v)
    (Src := fun y => p.ν * (intervalDomainLift u y) ^ p.γ) (μ := p.μ) (B := B)
    p.hμ hB_nonneg hv_cont hd1 hd2 hd2c hPDE hSrc (fun y _ => hv_nonneg y) hNeu0 hNeu1
  exact ⟨hbounds.2.1, hbounds.2.2⟩
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
open MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem positiveTimeWindowHeatKernelFloor_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < positiveTimeWindowHeatKernelFloor τ := by
  unfold positiveTimeWindowHeatKernelFloor
  positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem positiveTimeWindowHeatKernelFloor_le_heatKernel
    {τ t z : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc τ (2 * τ))
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    positiveTimeWindowHeatKernelFloor τ ≤ heatKernel t z := by
  have ht0 : 0 < t := hτ.trans_le ht.1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < Real.sqrt (4 * Real.pi * t) := by positivity
  have hden_floor_pos : 0 < Real.sqrt (8 * Real.pi * τ) := by positivity
  have hzsq : z ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith [hz.2])
      (show 0 ≤ 1 + z by linarith [hz.1])]
  have hfrac : z ^ 2 / (4 * t) ≤ 1 / (4 * τ) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 4 * t)
      (by positivity : 0 < 4 * τ)]
    have hmul : z ^ 2 * τ ≤ t := by
      have hzτ : z ^ 2 * τ ≤ 1 * τ :=
        mul_le_mul_of_nonneg_right hzsq hτ.le
      exact hzτ.trans (by simpa using ht.1)
    nlinarith
  have harg : -(1 : ℝ) / (4 * τ) ≤ -z ^ 2 / (4 * t) := by
    simpa only [neg_div] using neg_le_neg hfrac
  have hexp : Real.exp (-(1 : ℝ) / (4 * τ)) ≤
      Real.exp (-z ^ 2 / (4 * t)) := Real.exp_le_exp.mpr harg
  have hrad : 4 * Real.pi * t ≤ 8 * Real.pi * τ := by
    nlinarith [ht.2, hpi, hτ]
  have hsqrt : Real.sqrt (4 * Real.pi * t) ≤
      Real.sqrt (8 * Real.pi * τ) := Real.sqrt_le_sqrt hrad
  have hinv : 1 / Real.sqrt (8 * Real.pi * τ) ≤
      1 / Real.sqrt (4 * Real.pi * t) :=
    one_div_le_one_div_of_le hden_pos hsqrt
  unfold positiveTimeWindowHeatKernelFloor heatKernel
  exact mul_le_mul hinv hexp (Real.exp_pos _).le
    (le_of_lt (div_pos zero_lt_one hden_pos))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem positiveTimeWindowHeatKernelFloor_le_intervalNeumannFullKernel
    {τ t x y : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc τ (2 * τ))
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    positiveTimeWindowHeatKernelFloor τ ≤
      intervalNeumannFullKernel t x y := by
  have ht0 : 0 < t := hτ.trans_le ht.1
  have hxy : x - y ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hfloor := positiveTimeWindowHeatKernelFloor_le_heatKernel hτ ht hxy
  rw [intervalNeumannFullKernel]
  have hsumA := latticeGaussianSummable ht0 (x - y)
  have hsumB := latticeGaussianSummable ht0 (x + y)
  have hsum : Summable (fun k : ℤ =>
      heatKernel t (x - y + 2 * (k : ℝ)) +
        heatKernel t (x + y + 2 * (k : ℝ))) := hsumA.add hsumB
  have hterm :
      heatKernel t (x - y + 2 * ((0 : ℤ) : ℝ)) +
          heatKernel t (x + y + 2 * ((0 : ℤ) : ℝ)) ≤
        ∑' k : ℤ,
          (heatKernel t (x - y + 2 * (k : ℝ)) +
            heatKernel t (x + y + 2 * (k : ℝ))) := by
    simpa using hsum.sum_le_tsum ({(0 : ℤ)} : Finset ℤ)
      (fun k _ => add_nonneg (heatKernel_nonneg ht0 _)
        (heatKernel_nonneg ht0 _))
  have hdirect : heatKernel t (x - y) ≤
      heatKernel t (x - y + 2 * ((0 : ℤ) : ℝ)) +
        heatKernel t (x + y + 2 * ((0 : ℤ) : ℝ)) := by
    norm_num
    exact heatKernel_nonneg ht0 _
  exact hfloor.trans (hdirect.trans hterm)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem positiveTimeWindowHeatKernelFloor_mul_integral_le_semigroup
    {τ t x : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc τ (2 * τ))
    (hx : x ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} {B : ℝ}
    (hf_int : Integrable f (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hf_meas : AEStronglyMeasurable f
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hf_nonneg : ∀ y, y ∈ Icc (0 : ℝ) 1 → 0 ≤ f y)
    (hf_bound : ∀ y, |f y| ≤ B) :
    positiveTimeWindowHeatKernelFloor τ *
        (∫ y, f y ∂(Chemotaxis.IntervalDomain.intervalMeasure 1)) ≤
      intervalFullSemigroupOperator t f x := by
  have ht0 : 0 < t := hτ.trans_le ht.1
  have hK_int := intervalNeumannFullKernel_integrable ht0 x
  have hKf_int : Integrable
      (fun y => intervalNeumannFullKernel t x y * f y)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    have hmul : Integrable
        (fun y => f y * intervalNeumannFullKernel t x y)
        (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
      hK_int.bdd_mul hf_meas
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact (hf_bound y).trans (le_abs_self B))
    exact hmul.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hfloor_f_int : Integrable
      (fun y => positiveTimeWindowHeatKernelFloor τ * f y)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
    hf_int.const_mul (positiveTimeWindowHeatKernelFloor τ)
  calc
    positiveTimeWindowHeatKernelFloor τ *
          (∫ y, f y ∂(Chemotaxis.IntervalDomain.intervalMeasure 1)) =
        ∫ y, positiveTimeWindowHeatKernelFloor τ * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) := by
            rw [integral_const_mul]
    _ ≤ ∫ y, intervalNeumannFullKernel t x y * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) := by
      apply integral_mono_ae hfloor_f_int hKf_int
      simp only [Chemotaxis.IntervalDomain.intervalMeasure,
        Chemotaxis.IntervalDomain.intervalSet]
      refine (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun y hy => ?_)
      exact mul_le_mul_of_nonneg_right
        (positiveTimeWindowHeatKernelFloor_le_intervalNeumannFullKernel
          hτ ht hx hy)
        (hf_nonneg y hy)
    _ = intervalFullSemigroupOperator t f x := rfl
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-interval bound for the elliptic reaction coefficient. -/
theorem vReactionM_abs_le_Icc
    {p : CM2Params} {T t M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u t x ≤ M) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p.μ * intervalDomainLift (v t) y -
        p.ν * intervalDomainLift (u t) y ^ p.γ| ≤
          2 * (p.ν * M ^ p.γ) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨h3, _, _, h6, h7, _, _⟩ := hsol.regularity
  have hU2c := (h7 t ht).1.1
  have hV2c := (h7 t ht).2.1
  have hUcont := hU2c.continuousOn
  have hVcont := hV2c.continuousOn
  have hVnn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hUnn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ intervalDomainLift (u t) y := by
    intro y hy
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (u t) hy]
    exact (hsol.u_pos_prime ht0 htT).le
  have hUle : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ M := by
    intro y hy
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (u t) hy]
    exact hu_le _
  have hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y =
        p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    have hpv := hsol.pde_v ht0 htT
      (show (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
        intervalDomainM.inside from hy)
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (v t) hy, _root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (u t) hy]
    have hlap : intervalDomainM.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) =
          deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hvb := Chemotaxis.MinPersistenceAtoms.v_slice_coeff_bounds
    (p := p) (u := u t) (v := v t) (M' := M)
    hM (h3 t ht).2 hVcont hVnn hUnn hUle hPDE
      (h6 t ht).2.1 (h6 t ht).2.2
  let F : ℝ → ℝ := fun y =>
    p.μ * intervalDomainLift (v t) y -
      p.ν * intervalDomainLift (u t) y ^ p.γ
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 < intervalDomainLift (u t) y := by
    intro y hy
    simpa [intervalDomainLift, hy] using
      hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomainPoint)) ht0 htT
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    exact (continuousOn_const.mul hVcont).sub
      (continuousOn_const.mul
        (hUcont.rpow_const (fun y hy => Or.inl (hUpos y hy).ne')))
  have hclosure : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
    closure_Ioo (by norm_num)
  intro y hy
  apply le_on_closure (s := Set.Ioo (0 : ℝ) 1)
    (f := fun z => |F z|)
    (g := fun _ => 2 * (p.ν * M ^ p.γ))
  · intro z hz
    simpa [F, hPDE z hz] using hvb.2 z hz
  · simpa [hclosure] using hFcont.abs
  · exact continuousOn_const
  · simpa [hclosure] using hy
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical interval the clamp field is the original lifted slice. -/
theorem classicalClampField_eq_lift
    {u : ℝ → intervalDomainPoint → ℝ} {t x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    classicalClampField u t x = intervalDomainLift (u t) x :=
  liftRepr_eq_on_Icc hx
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomain_range_eq_lift_image
    (f : intervalDomain.Point → ℝ) :
    Set.range f = intervalDomainLift f '' Set.Icc (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, intervalDomainLift_coe_apply f x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (intervalDomainLift_apply_of_mem f hx).symm⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The `sInf (range (u t))` spatial minimum used by the P3 Dini frontier is
the compact-slice infimum over `[0,1]`. -/
theorem intervalDomainSpatialMin_eq_lift_sInf
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainSpatialMin u t =
      sInf (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1) := by
  unfold intervalDomainSpatialMin
  rw [intervalDomain_range_eq_lift_image]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For continuous interval slices, the spatial infimum is attained. -/
theorem intervalDomainSpatialMin_attained
    {u : ℝ → intervalDomain.Point → ℝ} {t : ℝ}
    (hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1)) :
    ∃ x : intervalDomain.Point, u t x = intervalDomainSpatialMin u t := by
  have himg : IsCompact (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hcont
  have hne : (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨intervalDomainLift (u t) 0,
      Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxsInf⟩ := himg.sInf_mem hne
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [intervalDomainSpatialMin_eq_lift_sInf, ← hxsInf]
  simp [intervalDomainLift, hx]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainM_lift_slice_continuousOn_of_positive
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {s : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) (hs : 0 < s) :
    ContinuousOn (intervalDomainLift (u s)) (Set.Icc (0 : ℝ) 1) := by
  have hT : 0 < s + 1 := by linarith
  have hclass := hsol.classical.classical (T := s + 1) hT
  obtain ⟨_, _, _, _, _, _, hField⟩ := hclass.regularity
  intro y hy
  have hc := hField.1 (s, y) ⟨⟨hs, by linarith⟩, hy⟩
  exact (hc.comp (Continuous.continuousWithinAt (by fun_prop))
    (fun z hz => ⟨⟨hs, by linarith⟩, hz⟩) :
      ContinuousWithinAt (fun z => intervalDomainLift (u s) z)
        (Set.Icc (0 : ℝ) 1) y)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainM_generalM_compactMinFamily
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    CompactMinFamily (Set.Icc (0 : ℝ) 1)
      (intervalDomainActualLinearDanskinF u) (intervalDomainSpatialMin u) := by
  constructor
  · intro s x hx
    by_cases hs : 0 < s
    · have hcont :=
        intervalDomainM_lift_slice_continuousOn_of_positive
          (p := p) (v := v) hsol hs
      have hbdd : BddBelow
          (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image_of_continuousOn hcont).bddBelow
      rw [intervalDomainActualLinearDanskinF, if_pos hs,
        intervalDomainSpatialMin_eq_lift_sInf]
      exact csInf_le hbdd (Set.mem_image_of_mem _ hx)
    · simp [intervalDomainActualLinearDanskinF, hs]
  · intro s
    by_cases hs : 0 < s
    · have hcont :=
        intervalDomainM_lift_slice_continuousOn_of_positive
          (p := p) (v := v) hsol hs
      rcases intervalDomainSpatialMin_attained hcont with ⟨x, hx⟩
      refine ⟨x.1, x.2, ?_⟩
      rw [intervalDomainActualLinearDanskinF, if_pos hs]
      have hlift : intervalDomainLift (u s) x.1 = u s x :=
        intervalDomainLift_coe_apply (u s) x
      rw [hlift]
      exact hx
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [intervalDomainActualLinearDanskinF, hs]
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainM_abs_lift_le_supNorm
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u t) y| ≤ intervalDomainSupNorm (u t) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u t x|)) := by
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hBx := hB ⟨x.1, x.2, rfl⟩
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    simpa only [hlift] using hBx
  have hle : |u t ⟨y, hy⟩| ≤ intervalDomainSupNorm (u t) :=
    le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
  simpa [intervalDomainLift, hy] using hle
end
end Chemotaxis.Paper3
end

section
open Set
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Build the subsolution package once the analytic regularity and residual
inequality have both been supplied. -/
theorem NeumannLinearDriftSubSolutionRegularity.toSubSolution
    {T : ℝ} {B C w : ℝ → ℝ → ℝ}
    (hreg : NeumannLinearDriftSubSolutionRegularity T B C w)
    (hpde :
      ∀ ⦃t x : ℝ⦄,
        0 < t → t < T → x ∈ Set.Ioo (0 : ℝ) 1 →
          neumannLinearDriftResidual B C w t x ≤ 0) :
    IsClassicalNeumannLinearDriftSubSolution T B C w where
  continuousOn_rect := hreg.continuousOn_rect
  time_hasDerivAt := hreg.time_hasDerivAt
  space_hasDerivAt := hreg.space_hasDerivAt
  space_second_hasDerivAt := hreg.space_second_hasDerivAt
  neumann := hreg.neumann
  bounded := hreg.bounded
  pde_le := hpde
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end

section
open Set
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Uniform drift bound supplied by a positive upper bound `U≤M` and the
elliptic estimate `|vₓ|≤Q`. -/
theorem intervalDomainMLinearDrift_abs_le
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {t x M Q : ℝ}
    (hm : 1 ≤ p.m) (hM : 0 ≤ M)
    (hU0 : 0 ≤ intervalDomainLift (u t) x)
    (hUM : intervalDomainLift (u t) x ≤ M)
    (hV0 : 0 ≤ intervalDomainLift (v t) x)
    (hVx : |deriv (intervalDomainLift (v t)) x| ≤ Q) :
    |intervalDomainMLinearDrift p u v t x| ≤
      |p.χ₀| * p.m * M ^ (p.m - 1) * Q := by
  have hm0 : 0 ≤ p.m := le_trans (by norm_num) hm
  have hm1 : 0 ≤ p.m - 1 := sub_nonneg.mpr hm
  have hpow : intervalDomainLift (u t) x ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
    Real.rpow_le_rpow hU0 hUM hm1
  have hpow0 : 0 ≤ intervalDomainLift (u t) x ^ (p.m - 1) :=
    Real.rpow_nonneg hU0 _
  have hden0 : 0 ≤ (1 + intervalDomainLift (v t) x) ^ (-p.β) :=
    Real.rpow_nonneg (by linarith) _
  have hden1 : (1 + intervalDomainLift (v t) x) ^ (-p.β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [p.hβ])
  have hfactor : |intervalDomainMFluxFactor p v t x| ≤ Q := by
    rw [intervalDomainMFluxFactor, abs_mul,
      abs_of_nonneg hden0]
    calc
      |deriv (intervalDomainLift (v t)) x| *
          (1 + intervalDomainLift (v t) x) ^ (-p.β)
          ≤ Q * 1 := mul_le_mul hVx hden1 hden0 (le_trans (abs_nonneg _) hVx)
      _ = Q := mul_one Q
  have hQ0 : 0 ≤ Q := le_trans (abs_nonneg _) hVx
  rw [intervalDomainMLinearDrift, abs_mul, abs_mul, abs_mul,
    abs_neg, abs_of_nonneg hm0, abs_of_nonneg hpow0]
  gcongr
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Uniform reaction-coefficient bound from `U≤M`, `v≥0`, `|vₓ|≤Q`, and
the elliptic reaction bound `|μv-νuᵞ|≤Q`. -/
theorem intervalDomainMLinearReaction_abs_le
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {t x M Q : ℝ}
    (hm : 1 ≤ p.m) (hM : 0 ≤ M)
    (hU0 : 0 ≤ intervalDomainLift (u t) x)
    (hUM : intervalDomainLift (u t) x ≤ M)
    (hV0 : 0 ≤ intervalDomainLift (v t) x)
    (hVx : |deriv (intervalDomainLift (v t)) x| ≤ Q)
    (hVxx : |p.μ * intervalDomainLift (v t) x -
      p.ν * intervalDomainLift (u t) x ^ p.γ| ≤ Q) :
    |intervalDomainMLinearReaction p u v t x| ≤
      p.a + p.b * M ^ p.α +
        |p.χ₀| * M ^ (p.m - 1) * (Q + p.β * Q ^ 2) := by
  have hm1 : 0 ≤ p.m - 1 := sub_nonneg.mpr hm
  have hpow : intervalDomainLift (u t) x ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
    Real.rpow_le_rpow hU0 hUM hm1
  have hpow0 : 0 ≤ intervalDomainLift (u t) x ^ (p.m - 1) :=
    Real.rpow_nonneg hU0 _
  have hUa : intervalDomainLift (u t) x ^ p.α ≤ M ^ p.α :=
    Real.rpow_le_rpow hU0 hUM p.hα.le
  have hUa0 : 0 ≤ intervalDomainLift (u t) x ^ p.α :=
    Real.rpow_nonneg hU0 _
  have hQ0 : 0 ≤ Q := le_trans (abs_nonneg _) hVx
  have hden0 : 0 ≤ (1 + intervalDomainLift (v t) x) ^ (-p.β) :=
    Real.rpow_nonneg (by linarith) _
  have hden0' : (1 + intervalDomainLift (v t) x) ^ (-p.β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [p.hβ])
  have hden1 : 0 ≤ (1 + intervalDomainLift (v t) x) ^ (-p.β - 1) :=
    Real.rpow_nonneg (by linarith) _
  have hden1' : (1 + intervalDomainLift (v t) x) ^ (-p.β - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [p.hβ])
  have hvx_sq : deriv (intervalDomainLift (v t)) x ^ 2 ≤ Q ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg hQ0] using hVx)
  have hterm1 :
      |(p.μ * intervalDomainLift (v t) x -
          p.ν * intervalDomainLift (u t) x ^ p.γ) *
          (1 + intervalDomainLift (v t) x) ^ (-p.β)| ≤ Q := by
    rw [abs_mul, abs_of_nonneg hden0]
    calc
      |p.μ * intervalDomainLift (v t) x -
          p.ν * intervalDomainLift (u t) x ^ p.γ| *
          (1 + intervalDomainLift (v t) x) ^ (-p.β)
          ≤ Q * 1 := mul_le_mul hVxx hden0' hden0
            (le_trans (abs_nonneg _) hVxx)
      _ = Q := mul_one Q
  have hterm2 :
      |p.β * deriv (intervalDomainLift (v t)) x ^ 2 *
          (1 + intervalDomainLift (v t) x) ^ (-p.β - 1)| ≤
        p.β * Q ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg p.hβ,
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg hden1]
    have hinner : deriv (intervalDomainLift (v t)) x ^ 2 *
        (1 + intervalDomainLift (v t) x) ^ (-p.β - 1) ≤ Q ^ 2 := by
      calc
        deriv (intervalDomainLift (v t)) x ^ 2 *
            (1 + intervalDomainLift (v t) x) ^ (-p.β - 1)
            ≤ Q ^ 2 * 1 := mul_le_mul hvx_sq hden1' hden1 (sq_nonneg _)
        _ = Q ^ 2 := mul_one _
    have := mul_le_mul_of_nonneg_left hinner p.hβ
    simpa [mul_assoc] using this
  have hfactor : |intervalDomainMFluxFactorDerivPhysical p u v t x| ≤
      Q + p.β * Q ^ 2 := by
    unfold intervalDomainMFluxFactorDerivPhysical
    exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  have hfactor0 : 0 ≤ Q + p.β * Q ^ 2 :=
    add_nonneg hQ0 (mul_nonneg p.hβ (sq_nonneg Q))
  have hbUa : p.b * intervalDomainLift (u t) x ^ p.α ≤
      p.b * M ^ p.α := mul_le_mul_of_nonneg_left hUa p.hb
  have hchem :
      |p.χ₀| * intervalDomainLift (u t) x ^ (p.m - 1) *
          |intervalDomainMFluxFactorDerivPhysical p u v t x| ≤
        |p.χ₀| * M ^ (p.m - 1) * (Q + p.β * Q ^ 2) := by
    have hinner := mul_le_mul hpow hfactor (abs_nonneg _)
      (Real.rpow_nonneg hM _)
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hinner (abs_nonneg p.χ₀))
  unfold intervalDomainMLinearReaction
  calc
    |p.a - p.b * intervalDomainLift (u t) x ^ p.α -
        p.χ₀ * intervalDomainLift (u t) x ^ (p.m - 1) *
          intervalDomainMFluxFactorDerivPhysical p u v t x|
        ≤ |p.a| + |p.b * intervalDomainLift (u t) x ^ p.α| +
          |p.χ₀ * intervalDomainLift (u t) x ^ (p.m - 1) *
            intervalDomainMFluxFactorDerivPhysical p u v t x| := by
          exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ p.a + p.b * M ^ p.α +
          |p.χ₀| * M ^ (p.m - 1) * (Q + p.β * Q ^ 2) := by
      rw [abs_of_nonneg p.ha, abs_mul, abs_of_nonneg p.hb,
        abs_of_nonneg hUa0, abs_mul, abs_mul, abs_of_nonneg hpow0]
      exact add_le_add (add_le_add le_rfl hbUa) hchem
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions
open Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)
open Chemotaxis.IntervalMildPicardThreshold (unitClip_of_mem)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem restartedSquareHeatBarrier_neumann
    {L τ M : ℝ} {f : ℝ → ℝ}
    (H : SquareHeatRestartDerivativeData L τ M f) :
    ∀ s, 0 < s → s < L →
      Chemotaxis.PDE.ParabolicMaxPrinciple.dx
          (restartedSquareHeatBarrier τ M f) s 0 = 0 ∧
        Chemotaxis.PDE.ParabolicMaxPrinciple.dx
          (restartedSquareHeatBarrier τ M f) s 1 = 0 := by
  intro s hs0 hsL
  constructor
  · rw [Chemotaxis.PDE.ParabolicMaxPrinciple.dx,
      restartedSquareHeatBarrier_space_deriv_eq H hs0 hsL
        (left_mem_Icc.mpr zero_le_one)]
    rw [(H.neumann s hs0 hsL).1]
    ring
  · rw [Chemotaxis.PDE.ParabolicMaxPrinciple.dx,
      restartedSquareHeatBarrier_space_deriv_eq H hs0 hsL
        (right_mem_Icc.mpr zero_le_one)]
    rw [(H.neumann s hs0 hsL).2]
    ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Assemble the regularity part of the restarted squared barrier from
positive-time semigroup derivative witnesses. -/
theorem restartedSquareHeatBarrier_regularity
    {L τ M : ℝ} {f : ℝ → ℝ} {B C : ℝ → ℝ → ℝ}
    (H : SquareHeatRestartDerivativeData L τ M f) :
    NeumannLinearDriftSubSolutionRegularity L
      (restartTimeShift τ B) (restartTimeShift τ C)
      (restartedSquareHeatBarrier τ M f) where
  continuousOn_rect := H.continuousOn_rect
  time_hasDerivAt := by
    intro s x hs0 hsL hx
    have h := restartedSquareHeatBarrier_time_hasDerivAt (M := M)
      (H.time_hasDerivAt hs0 hsL hx)
    simpa [Chemotaxis.PDE.ParabolicMaxPrinciple.dt, h.deriv] using h
  space_hasDerivAt := by
    intro s x hs0 hsL hx
    have h := restartedSquareHeatBarrier_space_hasDerivAt (M := M)
      (H.space_hasDerivAt hs0 hsL hx)
    simpa [Chemotaxis.PDE.ParabolicMaxPrinciple.dx, h.deriv] using h
  space_second_hasDerivAt := by
    intro s x hs0 hsL hx
    have h := restartedSquareHeatBarrier_space_second_hasDerivAt H hs0 hsL hx
    simpa [Chemotaxis.PDE.ParabolicMaxPrinciple.dxx, h.deriv] using h
  neumann := restartedSquareHeatBarrier_neumann H
  bounded := H.bounded
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Build the full restarted strip data after the positive-time semigroup
derivative package and the comparison-side hypotheses have been supplied. -/
theorem squareHeatRestartStripData_of_derivativeData
    {L τ A D M : ℝ} {f : ℝ → ℝ} {B C u : ℝ → ℝ → ℝ}
    (hderiv : SquareHeatRestartDerivativeData L τ M f)
    (hL : 0 < L)
    (hcoeff :
      NeumannLinearDriftCoefficientsRegular L
        (restartTimeShift τ B) (restartTimeShift τ C))
    (hsuper :
      IsClassicalNeumannLinearDriftSuperSolution L
        (restartTimeShift τ B) (restartTimeShift τ C)
        (restartTimeShift τ u))
    (hM : A ^ 2 / 2 + D ≤ M)
    (hB_bound :
      ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        |B (τ + s) x| ≤ A)
    (hC_neg_bound :
      ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        -C (τ + s) x ≤ D)
    (hinitial :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        squareHeatBarrier M f τ x ≤ u τ x) :
    SquareHeatRestartStripData L τ A D M f B C u where
  length_pos := hL
  coeff := hcoeff
  super := hsuper
  barrier_reg := restartedSquareHeatBarrier_regularity (B := B) (C := C) hderiv
  calculus := restartedSquareHeatBarrier_calculus (B := B) (C := C) hderiv
  M_bound := hM
  drift_bound := hB_bound
  reaction_neg_bound := hC_neg_bound
  initial := hinitial
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Lower barrier on a single restarted strip, obtained by applying the proved
regular drift comparison to the shifted fields on `[0,L]`. -/
theorem square_heat_hbarrier_via_t0_restart
    {L τ A D M : ℝ} {f : ℝ → ℝ} {B C u : ℝ → ℝ → ℝ}
    (H : SquareHeatRestartStripData L τ A D M f B C u) :
    ∀ s x, 0 < s → s < L → x ∈ Set.Icc (0 : ℝ) 1 →
      squareHeatBarrier M f (τ + s) x ≤ u (τ + s) x := by
  have hpde :
      ∀ ⦃s x : ℝ⦄,
        0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
          neumannLinearDriftResidual
              (restartTimeShift τ B) (restartTimeShift τ C)
              (restartedSquareHeatBarrier τ M f) s x ≤ 0 := by
    intro s x hs0 hsL hx
    exact restarted_squareHeatBarrier_subsolution_residual_nonpos
      H.calculus H.M_bound H.drift_bound H.reaction_neg_bound s x hs0 hsL hx
  have hsub :
      IsClassicalNeumannLinearDriftSubSolution L
        (restartTimeShift τ B) (restartTimeShift τ C)
        (restartedSquareHeatBarrier τ M f) :=
    NeumannLinearDriftSubSolutionRegularity.toSubSolution H.barrier_reg hpde
  have hu_initial :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        restartTimeShift τ u 0 x = u τ x := by
    intro x hx
    simp [restartTimeShift]
  have hw_initial :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        restartedSquareHeatBarrier τ M f 0 x ≤ u τ x := by
    intro x hx
    simpa [restartedSquareHeatBarrier, restartTimeShift] using H.initial x hx
  intro s x hs0 hsL hx
  have hle :=
    neumann_interval_comparison_with_drift
      (T := L)
      (B := restartTimeShift τ B)
      (C := restartTimeShift τ C)
      (u₀ := fun x : ℝ => u τ x)
      (u := restartTimeShift τ u)
      (w := restartedSquareHeatBarrier τ M f)
      H.length_pos H.coeff H.super hu_initial hsub hw_initial
      s x hs0 hsL hx
  simpa [restartedSquareHeatBarrier, restartTimeShift] using hle
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end

section
open Chemotaxis.PDE
open Chemotaxis.FullKernelCosineExpansion
open Filter Topology Set
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The restart strip package with derivative data discharged by the tree
semigroup regularity lemmas. -/
theorem squareHeatRestartStripData_of_semigroup
    {L τ A D M : ℝ} {f : ℝ → ℝ} {B C u : ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hL : 0 < L)
    (hcoeff :
      NeumannLinearDriftCoefficientsRegular L
        (restartTimeShift τ B) (restartTimeShift τ C))
    (hsuper :
      IsClassicalNeumannLinearDriftSuperSolution L
        (restartTimeShift τ B) (restartTimeShift τ C)
        (restartTimeShift τ u))
    (hM : A ^ 2 / 2 + D ≤ M)
    (hB_bound :
      ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        |B (τ + s) x| ≤ A)
    (hC_neg_bound :
      ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        -C (τ + s) x ≤ D)
    (hinitial :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        squareHeatBarrier M f τ x ≤ u τ x) :
    SquareHeatRestartStripData L τ A D M f B C u :=
  squareHeatRestartStripData_of_derivativeData
    (squareHeatRestartDerivativeData_of_semigroup
      (L := L) (τ := τ) (M := M) hτ hf hK hl2)
    hL hcoeff hsuper hM hB_bound hC_neg_bound hinitial
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainMLinearDriftBound_nonneg
    {p : CM2Params} {M : ℝ} (hm : 1 ≤ p.m) (hM : 0 ≤ M) :
    0 ≤ intervalDomainMLinearDriftBound p M := by
  unfold intervalDomainMLinearDriftBound
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg _) (le_trans (by norm_num) hm))
      (Real.rpow_nonneg hM _))
    (mul_nonneg (by norm_num) (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainMLinearReactionBound_nonneg
    {p : CM2Params} {M : ℝ} (_hm : 1 ≤ p.m) (hM : 0 ≤ M) :
    0 ≤ intervalDomainMLinearReactionBound p M := by
  unfold intervalDomainMLinearReactionBound
  dsimp
  have hQ : 0 ≤ 2 * (p.ν * M ^ p.γ) :=
    mul_nonneg (by norm_num) (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))
  exact add_nonneg
    (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM _)))
    (mul_nonneg
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hM _))
      (add_nonneg hQ (mul_nonneg p.hβ (sq_nonneg _))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed-interval elliptic gradient estimate extracted from a faithful
classical solution. -/
theorem intervalDomainM_classical_vx_abs_le_Icc
    {p : CM2Params} {T t M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u t x ≤ M) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |deriv (intervalDomainLift (v t)) y| ≤ 2 * (p.ν * M ^ p.γ) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hOpen, _, _, hNeu, hClosed, _, _⟩ := hsol.regularity
  have hU2 := (hOpen t ht).1
  have hV2 := (hOpen t ht).2
  have hVcont := (hClosed t ht).2.1.continuousOn
  have hVnn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hUnn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ intervalDomainLift (u t) y := by
    intro y hy
    simp only [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
    exact (hsol.u_pos_prime ht0 htT).le
  have hUle : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ M := by
    intro y hy
    simpa [intervalDomainLift, Set.Ioo_subset_Icc_self hy] using
      hu_le ⟨y, Set.Ioo_subset_Icc_self hy⟩
  have hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y =
        p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    let X : intervalDomainPoint := ⟨y, Set.Ioo_subset_Icc_self hy⟩
    have hpde := hsol.pde_v ht0 htT (x := X) hy
    change 0 = deriv (deriv (intervalDomainLift (v t))) y -
      p.μ * v t X + p.ν * (u t X) ^ p.γ at hpde
    have hUv : intervalDomainLift (u t) y = u t X := by
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
    have hVv : intervalDomainLift (v t) y = v t X := by
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
    rw [hUv, hVv]
    linarith
  have hvb := v_slice_coeff_bounds (p := p) (u := u t) (v := v t)
    hM hV2 hVcont hVnn hUnn hUle hPDE (hNeu t ht).2.1 (hNeu t ht).2.2
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [(hClosed t ht).2.2.1]
    have hQ : 0 ≤ 2 * (p.ν * M ^ p.γ) :=
      mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))
    simpa using hQ
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [(hClosed t ht).2.2.2]
    have hQ : 0 ≤ 2 * (p.ν * M ^ p.γ) :=
      mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))
    simpa using hQ
  exact hvb.1 y ⟨hy0, hy1⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Pointwise coefficient bounds on the whole closed interval. -/
theorem intervalDomainM_classical_linearCoefficients_abs_le_Icc
    {p : CM2Params} {T t M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u t x ≤ M) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainMLinearDrift p u v t y| ≤
          intervalDomainMLinearDriftBound p M ∧
        |intervalDomainMLinearReaction p u v t y| ≤
          intervalDomainMLinearReactionBound p M := by
  intro y hy
  have hU0 : 0 ≤ intervalDomainLift (u t) y := by
    simpa [intervalDomainLift, hy] using
      (hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomainPoint)) ht0 htT).le
  have hUM : intervalDomainLift (u t) y ≤ M := by
    simpa [intervalDomainLift, hy] using hu_le ⟨y, hy⟩
  have hV0 : 0 ≤ intervalDomainLift (v t) y := by
    simpa [intervalDomainLift, hy] using
      hsol.v_nonneg (x := (⟨y, hy⟩ : intervalDomainPoint)) ht0 htT
  have hVx := intervalDomainM_classical_vx_abs_le_Icc
    hsol ht0 htT hM hu_le y hy
  have hVxx := vReactionM_abs_le_Icc hsol ht0 htT hM hu_le y hy
  constructor
  · simpa [intervalDomainMLinearDriftBound] using
      intervalDomainMLinearDrift_abs_le hm hM hU0 hUM hV0 hVx
  · simpa [intervalDomainMLinearReactionBound] using
      intervalDomainMLinearReaction_abs_le hm hM hU0 hUM hV0 hVx hVxx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful classical solution supplies the full bounded coefficient
package on every positive physical strip with a common `u` ceiling. -/
theorem intervalDomainM_classical_linearCoefficientsRegular
    {p : CM2Params} {T s L M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (_hL : 0 ≤ L) (hsLT : s + L < T) (hM : 0 ≤ M)
    (hu_le : ∀ r ∈ Set.Icc (0 : ℝ) L,
      ∀ x : intervalDomainPoint, u (s + r) x ≤ M) :
    NeumannLinearDriftCoefficientsRegular L
      (restartTimeShift s (intervalDomainMLinearDrift p u v))
      (restartTimeShift s (intervalDomainMLinearReaction p u v)) := by
  let A := intervalDomainMLinearDriftBound p M
  let D := intervalDomainMLinearReactionBound p M
  have hA : 0 ≤ A := intervalDomainMLinearDriftBound_nonneg hm hM
  have hD : 0 ≤ D := intervalDomainMLinearReactionBound_nonneg hm hM
  have hbounds : ∀ r ∈ Set.Icc (0 : ℝ) L, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainMLinearDrift p u v (s + r) x| ≤ A ∧
      |intervalDomainMLinearReaction p u v (s + r) x| ≤ D := by
    intro r hr x hx
    have ht0 : 0 < s + r := lt_of_lt_of_le hs (le_add_of_nonneg_right hr.1)
    have htT : s + r < T := by linarith [hr.2]
    simpa [A, D] using
      intervalDomainM_classical_linearCoefficients_abs_le_Icc
        hm hsol ht0 htT hM (hu_le r hr) x hx
  refine
    { drift_bounded := ⟨A, hA, ?_⟩
      reaction_bounded := ⟨D, hD, ?_⟩
      reaction_lipschitz := ⟨D, hD, ?_⟩ }
  · intro r hr x hx
    simpa [restartTimeShift] using (hbounds r hr x hx).1
  · intro r hr x hx
    simpa [restartTimeShift] using (hbounds r hr x hx).2
  · intro r x a b hr hx
    have hC := (hbounds r hr x hx).2
    simp only [restartTimeShift]
    rw [show intervalDomainMLinearReaction p u v (s + r) x * a -
        intervalDomainMLinearReaction p u v (s + r) x * b =
        intervalDomainMLinearReaction p u v (s + r) x * (a - b) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right hC (abs_nonneg _)
end Chemotaxis.Paper3
end
end

section
open Set
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem restartTimeShift_squareHeatAnchorPullback
    (s δ : ℝ) (F : ℝ → ℝ → ℝ) :
    restartTimeShift δ (squareHeatAnchorPullback s δ F) =
      restartTimeShift s F := by
  funext r x
  simp [restartTimeShift, squareHeatAnchorPullback]
  congr 1
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Lower square-heat barrier on a physical strip restarted at `s`, while the
semigroup is evaluated from an independent strictly positive heat time `δ`.

This is the reusable bridge needed by time-translate arguments: uniform
semigroup approximation may choose `δ` from the restart slice, whereas all
coefficient and solution hypotheses remain expressed at physical times
`s + r`. -/
theorem square_heat_hbarrier_of_independent_positive_heat_shift
    {L s δ A D M : ℝ} {f : ℝ → ℝ} {B C u : ℝ → ℝ → ℝ}
    (hδ : 0 < δ)
    (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hL : 0 < L)
    (hcoeff :
      NeumannLinearDriftCoefficientsRegular L
        (restartTimeShift s B) (restartTimeShift s C))
    (hsuper :
      IsClassicalNeumannLinearDriftSuperSolution L
        (restartTimeShift s B) (restartTimeShift s C)
        (restartTimeShift s u))
    (hM : A ^ 2 / 2 + D ≤ M)
    (hB_bound :
      ∀ r x, 0 < r → r < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        |B (s + r) x| ≤ A)
    (hC_neg_bound :
      ∀ r x, 0 < r → r < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        -C (s + r) x ≤ D)
    (hinitial :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        squareHeatBarrier M f δ x ≤ u s x) :
    ∀ r x, 0 < r → r < L → x ∈ Set.Icc (0 : ℝ) 1 →
      squareHeatBarrier M f (δ + r) x ≤ u (s + r) x := by
  let B' : ℝ → ℝ → ℝ := squareHeatAnchorPullback s δ B
  let C' : ℝ → ℝ → ℝ := squareHeatAnchorPullback s δ C
  let u' : ℝ → ℝ → ℝ := squareHeatAnchorPullback s δ u
  have hB_shift : restartTimeShift δ B' = restartTimeShift s B := by
    simpa [B'] using restartTimeShift_squareHeatAnchorPullback s δ B
  have hC_shift : restartTimeShift δ C' = restartTimeShift s C := by
    simpa [C'] using restartTimeShift_squareHeatAnchorPullback s δ C
  have hu_shift : restartTimeShift δ u' = restartTimeShift s u := by
    simpa [u'] using restartTimeShift_squareHeatAnchorPullback s δ u
  have hcoeff' :
      NeumannLinearDriftCoefficientsRegular L
        (restartTimeShift δ B') (restartTimeShift δ C') := by
    simpa [hB_shift, hC_shift] using hcoeff
  have hsuper' :
      IsClassicalNeumannLinearDriftSuperSolution L
        (restartTimeShift δ B') (restartTimeShift δ C')
        (restartTimeShift δ u') := by
    simpa [hB_shift, hC_shift, hu_shift] using hsuper
  have hB_bound' :
      ∀ r x, 0 < r → r < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        |B' (δ + r) x| ≤ A := by
    intro r x hr0 hrL hx
    have htime : s - δ + (δ + r) = s + r := by ring
    simpa [B', squareHeatAnchorPullback, htime] using
      hB_bound r x hr0 hrL hx
  have hC_bound' :
      ∀ r x, 0 < r → r < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        -C' (δ + r) x ≤ D := by
    intro r x hr0 hrL hx
    have htime : s - δ + (δ + r) = s + r := by ring
    simpa [C', squareHeatAnchorPullback, htime] using
      hC_neg_bound r x hr0 hrL hx
  have hinitial' :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        squareHeatBarrier M f δ x ≤ u' δ x := by
    intro x hx
    simpa [u', squareHeatAnchorPullback] using hinitial x hx
  let H : SquareHeatRestartStripData L δ A D M f B' C' u' :=
    squareHeatRestartStripData_of_semigroup
      hδ hf hK hl2 hL hcoeff' hsuper' hM hB_bound' hC_bound' hinitial'
  intro r x hr0 hrL hx
  have hle := square_heat_hbarrier_via_t0_restart (H := H)
    r x hr0 hrL hx
  have htime : s - δ + (δ + r) = s + r := by ring
  simpa [u', squareHeatAnchorPullback, htime] using hle
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.PDE
open Chemotaxis.Paper3
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The resolver coefficient equals the cosine coefficient of the actual
chemical slice for the faithful domain. -/
theorem solution_v_resolverCoeff_eqM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    (intervalNeumannResolverCoeff p (u t) k).re =
      cosineCoeffs (intervalDomainLift (v t)) k := by
  classical
  set Iv : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) * intervalDomainLift (v t) x with hIv
  set Is : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) *
      (p.ν * intervalDomainLift (u t) x ^ p.γ) with hIs
  set fac : ℝ := if k = 0 then (1 : ℝ) else 2 with hfac
  have hden_pos : 0 < p.μ + ((k : ℝ) * Real.pi) ^ 2 :=
    add_pos_of_pos_of_nonneg p.hμ (sq_nonneg _)
  have hB : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv = Is :=
    solution_v_rawCoeff_ellipticM hsol ht k
  have hres := intervalNeumannResolverCoeff_elliptic p (u t) k
  have hresRe :
      (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) *
          (intervalNeumannResolverCoeff p (u t) k).re =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    have hcast :
        ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
          (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
      push_cast
      ring
    have hk := congrArg Complex.re hres
    rw [hcast, Complex.re_ofReal_mul] at hk
    exact hk
  have hlam : unitIntervalNeumannSpectrum.eigenvalue k =
      ((k : ℝ) * Real.pi) ^ 2 := by
    change (k : ℝ) ^ 2 * Real.pi ^ 2 = _
    ring
  rw [hlam] at hresRe
  rw [sourceCoeff_re_eq] at hresRe
  rw [cosineCoeffs_lift_eq]
  have hIvfac : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) = fac * Is := by
    rw [show (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) =
      fac * ((p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv) by ring, hB]
  have hcancel : (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
      (intervalNeumannResolverCoeff p (u t) k).re =
      (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) := by
    rw [hIvfac]
    rw [← hfac, ← hIs] at hresRe
    exact hresRe
  exact mul_left_cancel₀ (ne_of_gt hden_pos) hcancel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise resolver identification on the open spatial interval. -/
theorem solution_v_eq_resolver_pointwiseM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  obtain ⟨hC2v, hbc0, hbc1⟩ := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := (hreg.2.2.2.1 t ht).2
  let F : ℝ → ℝ := liftRepr (v t)
  have hVcontOn : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    hC2v.continuousOn
  have hFcont : Continuous F := liftRepr_continuous hVcontOn
  have hFeqOn : ∀ y ∈ Icc (0 : ℝ) 1,
      F y = intervalDomainLift (v t) y := fun y hy => liftRepr_eq_on_Icc hy
  have hFcoeff : ∀ k,
      cosineCoeffs F k = cosineCoeffs (intervalDomainLift (v t)) k :=
    fun k => cosineCoeffs_liftRepr k
  have hFsum : Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hFcont hC2v hFeqOn htend0 htend1 hbc0 hbc1
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hreg.2.2.2.2.1 t ht).1.1.continuousOn
  have hsrcL2 : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
  have hRsum := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 x
  have hinv : HasSum
      (fun k => unitIntervalCosineMode k x * cosineCoeffs F k) (F x) :=
    intervalCosine_hasSum_pointwise F hFcont hx hFsum
  have hterm : ∀ k : ℕ,
      unitIntervalCosineMode k x * cosineCoeffs F k =
        (intervalNeumannResolverCoeff p (u t) k).re *
          unitIntervalCosineMode k x := by
    intro k
    rw [hFcoeff k, ← solution_v_resolverCoeff_eqM hsol ht k]
    ring
  have hinv' : HasSum
      (fun k => (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x) (F x) := by
    refine hinv.congr_fun ?_
    intro k
    exact (hterm k).symm
  rw [show intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x by simp only [intervalNeumannResolverR],
    hinv'.tsum_eq, hFeqOn x (Ioo_subset_Icc_self hx)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The chemical derivative agrees with the resolver gradient on the closed
unit interval; endpoint equality is the common Neumann value zero. -/
theorem solution_lift_v_deriv_eq_resolverGrad_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.1]
    exact (Chemotaxis.Paper2.resolverGradReal_zero p (u t)).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.2]
      exact (Chemotaxis.Paper2.resolverGradReal_one p (u t)).symm
    · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
        (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
      have hRderiv :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont hxIoo
      have hEq : intervalDomainLift (v t) =ᶠ[nhds x]
          fun z => intervalDomainLift (intervalNeumannResolverR p (u t)) z := by
        refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) ?_
        intro z hz
        have hzIcc := Ioo_subset_Icc_self hz
        simpa [intervalDomainLift, hzIcc] using
          (solution_v_eq_resolver_pointwiseM hsol ht hz).symm
      rw [hEq.deriv_eq, hRderiv.deriv]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_uncurry_measurable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasContinuousSlices
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasContinuousSlices h (classicalRestartTrajectoryM a h u) := by
  intro r _ _
  have hfield := restartField_continuous hsol ha hh hahT u (Or.inl rfl)
  have hcomp : Continuous (fun x : intervalDomainPoint =>
      restartField a h u r x.1) :=
    hfield.comp (continuous_const.prodMk continuous_subtype_val)
  have heq : (fun x : intervalDomainPoint => restartField a h u r x.1) =
      classicalRestartTrajectoryM a h u r := by
    funext x
    simp [restartField, classicalRestartTrajectoryM, clamp01_eq_self x.2,
      intervalDomainLift]
  rwa [heq] at hcomp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasJointMeasurability
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasJointMeasurability (classicalRestartTrajectoryM a h u) := by
  have hfield := (restartField_continuous hsol ha hh hahT
    u (Or.inl rfl)).measurable
  have heq : (fun q : ℝ × ℝ =>
      intervalDomainLift (classicalRestartTrajectoryM a h u q.1) q.2) =
      fun q : ℝ × ℝ =>
        if q.2 ∈ Icc (0 : ℝ) 1 then restartField a h u q.1 q.2 else 0 := by
    funext q
    by_cases hq : q.2 ∈ Icc (0 : ℝ) 1
    · simp [intervalDomainLift, hq, classicalRestartTrajectoryM,
        restartField, clamp01_eq_self hq]
    · simp [intervalDomainLift, hq]
  unfold HasJointMeasurability
  rw [heq]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    hfield measurable_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart rectangle, the classical general-`m` flux is the
resolver-based flux used by the faithful conjugate mild map. -/
theorem restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
    {p : CM2Params} {T a h r y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartFluxM p a h u v r y =
      chemFluxMLifted p (classicalRestartTrajectoryM a h u r) y := by
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith [hr.1]
    · exact lt_of_le_of_lt
        (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hy
  have htraj : classicalRestartTrajectoryM a h u r = u (a + r) :=
    classicalRestartTrajectoryM_eq hr
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hzero := Chemotaxis.Paper2.resolverGradReal_zero p (u (a + r))
    unfold restartFluxM chemFluxMLifted
    rw [restartField_eq_physical hr (by constructor <;> norm_num),
      restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
      hgrad, htraj, hzero]
    simp
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hzero := Chemotaxis.Paper2.resolverGradReal_one p (u (a + r))
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr (by constructor <;> norm_num),
        restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
        hgrad, htraj, hzero]
      simp
    · have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
      have hvalue := solution_v_eq_resolver_pointwiseM hsol ht hyIoo
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr hy, restartField_eq_physical hr hy,
        restartChemGrad_eq_deriv hsol ha hh hahT hr hy, hgrad, htraj]
      simp only [intervalDomainLift, hy, dif_pos]
      rw [hvalue]
      simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem restartLogisticM_eq_logisticLifted_restartTrajectoryM
    {p : CM2Params} {a h r y : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartLogisticM p a h u r y =
      logisticLifted p (classicalRestartTrajectoryM a h u r) y := by
  rw [restartLogisticM_eq_physical hr hy,
    classicalRestartTrajectoryM_eq hr]
  simp [logisticLifted, logisticLiftedM,
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
    intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalConjugateKernelOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalConjugateKernelOperator t f x =
      intervalConjugateKernelOperator t g x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalFullSemigroupOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The physical restart candidate is the faithful general-`m` conjugate map
evaluated on the clamped relative-time trajectory. -/
theorem semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (x : intervalDomainPoint) :
    semigroupRestartDuhamelM p a h u v r x.1 =
      intervalConjugateDuhamelMapM p (u a)
        (classicalRestartTrajectoryM a h u) r x := by
  unfold semigroupRestartDuhamelM restartChemDuhamelM
    restartLogisticDuhamelM intervalConjugateDuhamelMapM
  have hchem :
      (∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (restartFluxM p a h u v s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (chemFluxMLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalConjugateKernelOperator_congr_on_IccM
    intro y hy
    exact restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
      hsol ha hh hahT ⟨hs.1, hs.2.trans hr.2⟩ hy
  have hlog :
      (∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (restartLogisticM p a h u s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (logisticLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalFullSemigroupOperator_congr_on_IccM
    intro y hy
    exact restartLogisticM_eq_logisticLifted_restartTrajectoryM
      ⟨hs.1, hs.2.trans hr.2⟩ hy
  rw [hchem, hlog]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The a.e. physical restart identity upgrades to pointwise equality on the
closed interval. -/
theorem intervalDomainM_classical_bform_restart_pointwise
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr0 : 0 < r) (hrh : r ≤ h) :
    ∀ x : intervalDomainPoint,
      u (a + r) x =
        intervalConjugateDuhamelMapM p (u a)
          (classicalRestartTrajectoryM a h u) r x := by
  have hae := semigroupRestartDuhamelM_ae_eq_solution
    hsol ha hh hahT hr0 hrh
  rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hae
  have hcand := semigroupRestartDuhamelM_continuousOn_IccM
    hsol ha hh hahT hr0 hrh
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith
    · exact lt_of_le_of_lt (by linarith [hrh]) hahT
  have huslice : ContinuousOn (intervalDomainLift (u (a + r)))
      (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 (a + r) ht).1.1.continuousOn
  have heqOn : EqOn (semigroupRestartDuhamelM p a h u v r)
      (intervalDomainLift (u (a + r))) (Icc (0 : ℝ) 1) := by
    refine MeasureTheory.Measure.eqOn_of_ae_eq hae hcand huslice ?_
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro x
  have hx := heqOn x.2
  have hmap := semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    hsol ha hh hahT ⟨hr0.le, hrh⟩ x
  rw [hmap] at hx
  simpa [intervalDomainLift, x.2] using hx.symm
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelIntegrability (continuousOn_aestronglyMeasurable_intervalMeasure
  intervalFullSemigroupOperator_diff_Linfty_of_integrable)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A faithful positive classical branch has a uniform positive lower bound
and a uniform absolute upper bound on every compact positive-time slab. -/
theorem intervalDomainM_u_two_sided_on_compact
    {p : CM2Params} {T s t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
      ∀ τ ∈ Icc s t, ∀ x : intervalDomainPoint,
        c ≤ u τ x ∧ |u τ x| ≤ M := by
  classical
  let K : Set (ℝ × ℝ) := Icc s t ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨(s, 0), ⟨Set.left_mem_Icc.mpr hst, by constructor <;> norm_num⟩⟩
  have hsub : K ⊆ Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    exact ⟨⟨hs.trans_le hτ.1, hτ.2.trans_lt htT⟩, hy⟩
  have hfield : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (y : ℝ) => intervalDomainLift (u τ) y))
      K := (hsol.regularity.2.2.2.2.2.2.1).mono hsub
  obtain ⟨qmin, hqmin, hmin⟩ := hK.exists_isMinOn hKne hfield
  obtain ⟨qmax, hqmax, hmax⟩ := hK.exists_isMaxOn hKne hfield.abs
  set c : ℝ := intervalDomainLift (u qmin.1) qmin.2 with hcdef
  set B : ℝ := |intervalDomainLift (u qmax.1) qmax.2| with hBdef
  set M : ℝ := max c B with hMdef
  have hc : 0 < c := by
    rw [hcdef]
    exact solution_lift_pos_Icc hsol
      ⟨hs.trans_le hqmin.1.1, hqmin.1.2.trans_lt htT⟩ qmin.2 hqmin.2
  have hcM : c ≤ M := by rw [hMdef]; exact le_max_left _ _
  refine ⟨c, M, hc, hcM, ?_⟩
  intro τ hτ x
  have hz : (τ, x.1) ∈ K := ⟨hτ, x.2⟩
  have hlo : c ≤ intervalDomainLift (u τ) x.1 := by
    rw [hcdef]
    exact isMinOn_iff.mp hmin (τ, x.1) hz
  have hup : |intervalDomainLift (u τ) x.1| ≤ M := by
    have hB : |intervalDomainLift (u τ) x.1| ≤ B := by
      rw [hBdef]
      exact isMaxOn_iff.mp hmax (τ, x.1) hz
    exact hB.trans (by rw [hMdef]; exact le_max_right _ _)
  constructor
  · simpa [intervalDomainLift, x.2] using hlo
  · simpa [intervalDomainLift, x.2] using hup
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_of_mem)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalTruncatedWeakBarrierComparison
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem halfRestartSliceSqrtSeed_continuous
    {w : intervalDomainPoint → ℝ} (hw : Continuous w) :
    Continuous (halfRestartSliceSqrtSeed w) := by
  exact (restartSliceSqrtSeed_continuous hw).div_const 2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem halfRestartSliceSqrtSeed_pos
    {w : intervalDomainPoint → ℝ}
    (hw_pos : ∀ x : intervalDomainPoint, 0 < w x) :
    ∀ y : ℝ, 0 < halfRestartSliceSqrtSeed w y := by
  intro y
  exact div_pos (Real.sqrt_pos.mpr (hw_pos (unitClip y))) (by norm_num)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem halfRestartSliceSqrtSeed_squareHeatSeed
    {w : intervalDomainPoint → ℝ}
    (hw_cont : Continuous w)
    (hw_pos : ∀ x : intervalDomainPoint, 0 < w x) :
    SquareHeatSeed (intervalDomainLift w) (halfRestartSliceSqrtSeed w) := by
  refine
    { continuousOn := (halfRestartSliceSqrtSeed_continuous hw_cont).continuousOn
      nonneg := fun y _hy => (halfRestartSliceSqrtSeed_pos hw_pos y).le
      pos_somewhere := ?_
      square_le_initial := ?_ }
  · refine ⟨0, by norm_num, halfRestartSliceSqrtSeed_pos hw_pos 0⟩
  · intro y hy
    have hw_nonneg : 0 ≤ w (unitClip y) := (hw_pos (unitClip y)).le
    have hclip : w (unitClip y) = intervalDomainLift w y := by
      simp [intervalDomainLift, hy, unitClip_of_mem hy]
    have hsqrt : (Real.sqrt (w (unitClip y))) ^ 2 = w (unitClip y) :=
      Real.sq_sqrt hw_nonneg
    change (Real.sqrt (w (unitClip y)) / 2) ^ 2 ≤ intervalDomainLift w y
    rw [hclip] at hsqrt ⊢
    nlinarith [hw_nonneg]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A continuous strictly positive slice admits a small positive heat shift
at which the discounted squared Neumann heat flow is still below that slice.

The upper bound `δ < δmax` is retained for later uniform-strip arguments. -/
theorem positiveHeatShiftSliceSeedData_of_positive
    {w : intervalDomainPoint → ℝ} {M δmax : ℝ}
    (hw_cont : Continuous w)
    (hw_pos : ∀ x : intervalDomainPoint, 0 < w x)
    (hM : 0 ≤ M) (hδmax : 0 < δmax) :
    PositiveHeatShiftSliceSeedData w M δmax := by
  let f : ℝ → ℝ := halfRestartSliceSqrtSeed w
  have hf_cont : Continuous f := by
    simpa [f] using halfRestartSliceSqrtSeed_continuous hw_cont
  have hf_pos : ∀ y : ℝ, 0 < f y := by
    intro y
    simpa [f] using halfRestartSliceSqrtSeed_pos hw_pos y
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨y₀, hy₀, hy₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne hf_cont.continuousOn
  let c : ℝ := f y₀
  have hc_pos : 0 < c := by simpa [c] using hf_pos y₀
  have hc_le : ∀ y ∈ Icc (0 : ℝ) 1, c ≤ f y := by
    intro y hy
    exact hy₀_min hy
  have hsem :=
    Chemotaxis.IntervalSemigroupUniform.intervalFullSemigroup_tendstoUniformlyOn
      f hf_cont
  rw [Metric.tendstoUniformlyOn_iff] at hsem
  have hev_approx : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Icc (0 : ℝ) 1,
        dist (f x) (intervalFullSemigroupOperator δ f x) < c :=
    hsem c hc_pos
  have hev_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δmax := by
    exact (eventually_lt_nhds hδmax).filter_mono nhdsWithin_le_nhds
  have hev_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, happrox, hδlt, hδpos⟩ :=
    (hev_approx.and (hev_small.and hev_pos)).exists
  obtain ⟨B, hB⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  let K₀ : ℝ := max B 0
  let K : ℝ := 2 * K₀
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  have hf_bound : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ K₀ := by
    intro y hy
    rw [← Real.norm_eq_abs]
    exact (hB y hy).trans (le_max_left _ _)
  have hcoeff : ∀ n, |cosineCoeffs f n| ≤ K := by
    simpa [K] using
      (cosineCoeffs_abs_le_of_continuous_bounded
        hf_cont.continuousOn hK₀ hf_bound)
  have hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2 :=
    cosineCoeffs_sq_summable_of_continuousOn hf_cont.continuousOn
  have hinitial : ∀ x ∈ Icc (0 : ℝ) 1,
      squareHeatBarrier M f δ x ≤ intervalDomainLift w x := by
    intro x hx
    have happ := happrox x hx
    rw [Real.dist_eq] at happ
    have hSf_lower : 0 ≤ intervalFullSemigroupOperator δ f x := by
      have hright : f x - intervalFullSemigroupOperator δ f x < c :=
        (abs_lt.mp happ).2
      nlinarith [hc_le x hx]
    have hSf_upper : intervalFullSemigroupOperator δ f x ≤ 2 * f x := by
      have hleft : -c < f x - intervalFullSemigroupOperator δ f x :=
        (abs_lt.mp happ).1
      nlinarith [hc_le x hx]
    have hsq : (intervalFullSemigroupOperator δ f x) ^ 2 ≤ (2 * f x) ^ 2 := by
      have htwo : 0 ≤ 2 * f x := mul_nonneg (by norm_num) (hf_pos x).le
      exact (sq_le_sq₀ hSf_lower htwo).2 hSf_upper
    have hseed_sq : (2 * f x) ^ 2 = intervalDomainLift w x := by
      have hw_nonneg : 0 ≤ w (unitClip x) := (hw_pos (unitClip x)).le
      have hclip : w (unitClip x) = intervalDomainLift w x := by
        simp [intervalDomainLift, hx, unitClip_of_mem hx]
      change (2 * (Real.sqrt (w (unitClip x)) / 2)) ^ 2 =
        intervalDomainLift w x
      rw [show 2 * (Real.sqrt (w (unitClip x)) / 2) =
          Real.sqrt (w (unitClip x)) by ring,
        Real.sq_sqrt hw_nonneg, hclip]
    have hexp : Real.exp (-M * δ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) hδpos.le
    unfold squareHeatBarrier
    calc
      Real.exp (-M * δ) * (intervalFullSemigroupOperator δ f x) ^ 2
          ≤ 1 * (intervalFullSemigroupOperator δ f x) ^ 2 := by
            exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
      _ ≤ (2 * f x) ^ 2 := by simpa using hsq
      _ = intervalDomainLift w x := hseed_sq
  refine ⟨δ, hδpos, hδlt, K, f, rfl, hf_cont, ?_, hcoeff, hl2, hinitial⟩
  simpa [f] using halfRestartSliceSqrtSeed_squareHeatSeed hw_cont hw_pos
end Chemotaxis.Paper3
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainMLinearBarrierDiscount_nonneg
    {p : CM2Params} {M : ℝ} (hm : 1 ≤ p.m) (hM : 0 ≤ M) :
    0 ≤ intervalDomainMLinearBarrierDiscount p M := by
  unfold intervalDomainMLinearBarrierDiscount
  exact add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    (intervalDomainMLinearReactionBound_nonneg hm hM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Complete lower square-heat barrier on a positive physical strip of a
faithful general-`m` classical solution.

The physical restart time and heat-semigroup start time are independent.  In
particular the selected `δ` may be arbitrarily small without moving the
physical slice `u(s)`. -/
theorem intervalDomainM_classical_positiveStrip_squareHeat_lower
    {p : CM2Params} {T s L M δmax : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (hL : 0 < L) (hsLT : s + L < T)
    (hM : 0 ≤ M)
    (hu_le : ∀ r ∈ Set.Icc (0 : ℝ) L,
      ∀ x : intervalDomainPoint, u (s + r) x ≤ M)
    (hδmax : 0 < δmax) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δmax ∧
      ∃ K : ℝ, ∃ f : ℝ → ℝ,
        f = halfRestartSliceSqrtSeed (u s) ∧
        Continuous f ∧
        SquareHeatSeed (intervalDomainLift (u s)) f ∧
        (∀ n, |cosineCoeffs f n| ≤ K) ∧
        Summable (fun n : ℕ => (cosineCoeffs f n) ^ 2) ∧
        ∀ r x, 0 < r → r < L → x ∈ Set.Icc (0 : ℝ) 1 →
          squareHeatBarrier (intervalDomainMLinearBarrierDiscount p M)
              f (δ + r) x ≤
            classicalClampField u (s + r) x := by
  have hsT : s < T := by linarith
  have hw_cont : Continuous (u s) :=
    Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous hsol ⟨hs, hsT⟩
  have hw_pos : ∀ x : intervalDomainPoint, 0 < u s x := by
    intro x
    exact hsol.u_pos_prime hs hsT
  have hdiscount : 0 ≤ intervalDomainMLinearBarrierDiscount p M :=
    intervalDomainMLinearBarrierDiscount_nonneg hm hM
  rcases positiveHeatShiftSliceSeedData_of_positive
      hw_cont hw_pos hdiscount hδmax with
    ⟨δ, hδ, hδlt, K, f, hf_eq, hf_cont, hseed, hcoeff, hl2, hinitial⟩
  let A : ℝ := intervalDomainMLinearDriftBound p M
  let D : ℝ := intervalDomainMLinearReactionBound p M
  have hcoeff_regular :
      NeumannLinearDriftCoefficientsRegular L
        (restartTimeShift s (intervalDomainMLinearDrift p u v))
        (restartTimeShift s (intervalDomainMLinearReaction p u v)) :=
    intervalDomainM_classical_linearCoefficientsRegular
      hm hsol hs hL.le hsLT hM hu_le
  have hsuper :
      IsClassicalNeumannLinearDriftSuperSolution L
        (restartTimeShift s (intervalDomainMLinearDrift p u v))
        (restartTimeShift s (intervalDomainMLinearReaction p u v))
        (restartTimeShift s (classicalClampField u)) :=
    intervalDomainM_classical_linearSuperSolution
      hsol hs hL.le hsLT hM hu_le
  have hB_bound :
      ∀ r x, 0 < r → r < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        |intervalDomainMLinearDrift p u v (s + r) x| ≤ A := by
    intro r x hr0 hrL hx
    have ht0 : 0 < s + r := by linarith
    have htT : s + r < T := by linarith
    have hr : r ∈ Set.Icc (0 : ℝ) L := ⟨hr0.le, hrL.le⟩
    exact
      (intervalDomainM_classical_linearCoefficients_abs_le_Icc
        hm hsol ht0 htT hM (hu_le r hr) x
          (Set.Ioo_subset_Icc_self hx)).1
  have hC_bound :
      ∀ r x, 0 < r → r < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        -intervalDomainMLinearReaction p u v (s + r) x ≤ D := by
    intro r x hr0 hrL hx
    have ht0 : 0 < s + r := by linarith
    have htT : s + r < T := by linarith
    have hr : r ∈ Set.Icc (0 : ℝ) L := ⟨hr0.le, hrL.le⟩
    have habs :=
      (intervalDomainM_classical_linearCoefficients_abs_le_Icc
        hm hsol ht0 htT hM (hu_le r hr) x
          (Set.Ioo_subset_Icc_self hx)).2
    exact (neg_le_abs _).trans habs
  have hinitial' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      squareHeatBarrier (intervalDomainMLinearBarrierDiscount p M) f δ x ≤
        classicalClampField u s x := by
    intro x hx
    simpa [classicalClampField_eq_lift (u := u) (t := s) hx] using
      hinitial x hx
  have hcompare :=
    square_heat_hbarrier_of_independent_positive_heat_shift
      hδ hf_cont hcoeff hl2 hL hcoeff_regular hsuper
      (show A ^ 2 / 2 + D ≤ intervalDomainMLinearBarrierDiscount p M by
        rfl)
      hB_bound hC_bound hinitial'
  refine ⟨δ, hδ, hδlt, K, f, hf_eq, hf_cont, hseed, hcoeff, hl2, ?_⟩
  intro r x hr0 hrL hx
  exact hcompare r x hr0 hrL hx
end Chemotaxis.Paper3
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem holderHalfSqrtSeedMassLower_pos
    {eta G : ℝ} (heta : 0 < eta) (hG : 0 ≤ G) :
    0 < holderHalfSqrtSeedMassLower eta G := by
  unfold holderHalfSqrtSeedMassLower
  have hG1 : 0 < G + 1 := by linarith
  have hden : 0 < 2 * (G + 1) := mul_pos (by norm_num) hG1
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hfrac : 0 < eta / (2 * (G + 1)) := div_pos heta hden
  apply mul_pos
  · exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  · exact lt_min hhalf (sq_pos_of_pos hfrac)
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_abs_le_supNorm
    {f : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomainPoint ↦ |f x|)))
    (x : intervalDomainPoint) :
    |f x| ≤ intervalDomainM.supNorm f := by
  change |f x| ≤ intervalDomainSupNorm f
  unfold intervalDomainSupNorm
  exact le_csSup hbdd ⟨x, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A physical restart of a faithful general-`m` classical solution admits a
positive-strip conjugate mild solution.  Its ceiling is any supplied uniform
tail ceiling; only its floor is selected from the individual compact window. -/
theorem intervalDomainM_tailRestartMildData_exists
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    {a h M : ℝ} (ha : 0 < a) (hh : 0 < h) (hM : 0 < M)
    (hub : ∀ t, a ≤ t → intervalDomainM.supNorm (u t) ≤ M) :
    ∃ D : ConjugateMildSolutionDataM p (u a),
      D.T = h ∧ D.M = M ∧ D.u = classicalRestartTrajectoryM a h u := by
  let H : ℝ := a + h + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have hahH : a + h < H := by dsimp [H]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p H u v :=
    hglobal H hH
  obtain ⟨c, _B, hc, _hcB, htwo⟩ :=
    intervalDomainM_u_two_sided_on_compact hsol ha
      (by linarith : a ≤ a + h) hahH
  have hcM : c ≤ M := by
    let x0 : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    have hca : c ≤ u a x0 := (htwo a (by constructor <;> linarith) x0).1
    have hbdd := solution_slice_abs_bddAbove hsol
      (t := a) (by constructor <;> linarith : a ∈ Ioo (0 : ℝ) H)
    have hpoint := intervalDomainM_abs_le_supNorm hbdd x0
    exact hca.trans ((le_abs_self _).trans (hpoint.trans (hub a le_rfl)))
  let w := classicalRestartTrajectoryM a h u
  refine ⟨
    { T := h
      hT := hh
      M := M
      hM := hM
      c := c
      hc := hc
      u := w
      hmild := ?_
      hbound := ?_
      hfloor := ?_
      hcont := ?_
      hmeas := ?_
      datum_bound := ?_ }, rfl, rfl, rfl⟩
  · intro r hr0 hrh x
    have hpoint := intervalDomainM_classical_bform_restart_pointwise
      hsol ha hh.le hahH hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact hpoint
  · intro r hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have ht : a + r ∈ Ioo (0 : ℝ) H := by
      constructor
      · linarith
      · exact lt_of_le_of_lt (by linarith) hahH
    have hbdd := solution_slice_abs_bddAbove hsol ht
    have hpoint := intervalDomainM_abs_le_supNorm hbdd x
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact hpoint.trans (hub (a + r) (by linarith))
  · intro r hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact (htwo (a + r) (by constructor <;> linarith) x).1
  · simpa [w] using classicalRestartTrajectoryM_hasContinuousSlices
      hsol ha hh.le hahH
  · simpa [w] using classicalRestartTrajectoryM_hasJointMeasurability
      hsol ha hh.le hahH
  · intro x
    have hbdd := solution_slice_abs_bddAbove hsol
      (t := a) (by constructor <;> linarith : a ∈ Ioo (0 : ℝ) H)
    exact (intervalDomainM_abs_le_supNorm hbdd x).trans (hub a le_rfl)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every bounded faithful general-`m` global orbit has one common spatial
Holder modulus on its positive-time tail.  The exponent is fixed at `1/2`;
the constant is independent of the window-specific positive floor. -/
theorem intervalDomainM_globalBounded_eventual_holder
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∃ T M G : ℝ, 0 < T ∧ 0 < M ∧ 0 ≤ G ∧
      (∀ t, T ≤ t → intervalDomainM.supNorm (u t) ≤ M) ∧
      ∀ t, T ≤ t → ∀ x y : intervalDomainPoint,
        |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
  rcases huv.bounded with ⟨M₀, hM₀⟩
  rcases eventually_atTop.1 hM₀ with ⟨T₀, hT₀⟩
  let M : ℝ := max M₀ 1
  let T : ℝ := max (T₀ + 1) 2
  let G : ℝ := conjugateMildMHolderConstant p M 1 ((1 : ℝ) / 2) 1
  have hM : 0 < M :=
    lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hT : 0 < T :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right (T₀ + 1) 2)
  have htail : ∀ t, T ≤ t → 0 ≤ G ∧ ∀ x y : intervalDomainPoint,
      |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
    intro t ht
    let a : ℝ := t - 1
    have ha : 0 < a := by
      dsimp [a, T] at *
      linarith [le_max_right (T₀ + 1) (2 : ℝ)]
    have hT₀a : T₀ ≤ a := by
      dsimp [a, T] at *
      linarith [le_max_left (T₀ + 1) (2 : ℝ)]
    have hub : ∀ s, a ≤ s → intervalDomainM.supNorm (u s) ≤ M := by
      intro s has
      exact (hT₀ s (le_trans hT₀a has)).trans (le_max_left M₀ 1)
    obtain ⟨D, hDT, hDM, hDu⟩ :=
      intervalDomainM_tailRestartMildData_exists p huv.classical ha
        (show (0 : ℝ) < 1 by norm_num) hM hub
    have huaBound : ∀ z, |intervalDomainLift (u a) z| ≤ D.M := by
      intro z
      by_cases hz : z ∈ Icc (0 : ℝ) 1
      · simpa [intervalDomainLift, hz, hDM]
          using D.datum_bound ⟨z, hz⟩
      · simp [intervalDomainLift, hz, hDM, hM.le]
    have huaMeas : AEStronglyMeasurable
        (intervalDomainLift (u a)) (intervalMeasure 1) := by
      have hH : 0 < a + 2 := by linarith
      have hsol := huv.classical (a + 2) hH
      exact
        (Chemotaxis.IntervalMildPicardThreshold.intervalDomainLift_measurable_of_continuous_prime
          (solutionSlice_continuous hsol ⟨ha, by linarith⟩)).aestronglyMeasurable
    have hlocal := conjugateMildM_positiveTime_holder_bound
      D huaBound huaMeas
        (θ := (1 : ℝ) / 2) (τ := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [hDT, hDM] at hlocal
    refine ⟨by simpa [G] using hlocal.1, ?_⟩
    intro x y
    have hslice : D.u 1 = u t := by
      rw [hDu, classicalRestartTrajectoryM_eq
        (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)]
      dsimp [a]
      congr 1
      ring
    have hxy := hlocal.2 1 ⟨le_rfl, le_rfl⟩ x y
    simpa [G, hslice] using hxy
  have hG : 0 ≤ G := (htail T le_rfl).1
  have hsup : ∀ t, T ≤ t → intervalDomainM.supNorm (u t) ≤ M := by
    intro t ht
    have hT₀t : T₀ ≤ t := by
      dsimp [T] at ht
      linarith [le_max_left (T₀ + 1) (2 : ℝ)]
    exact (hT₀ t hT₀t).trans (le_max_left M₀ 1)
  have hholder : ∀ t, T ≤ t → ∀ x y : intervalDomainPoint,
      |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) :=
    fun t ht ↦ (htail t ht).2
  exact ⟨T, M, G, hT, hM, hG, hsup, hholder⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Symmetric two-time form of the tail modulus. -/
theorem intervalDomainM_globalBounded_eventual_time_equi
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∃ T > 0, ∀ ε > 0, ∃ δ > 0,
      ∀ s t, T ≤ s → T ≤ t → |t - s| < δ →
        ∀ x : intervalDomainPoint, |u t x - u s x| < ε := by
  obtain ⟨T, hT, hright⟩ :=
    intervalDomainM_globalBounded_eventual_right_time_equi p huv
  refine ⟨T, hT, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := hright ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s t hs ht hst x
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have hr : 0 < t - s := sub_pos.mpr hlt
    have hraw := hmod s (t - s) hs hr (by simpa [abs_of_pos hr] using hst) x
    simpa [sub_add_cancel] using hraw
  · subst t
    simpa using hε
  · have hr : 0 < s - t := sub_pos.mpr hgt
    have hraw := hmod t (s - t) ht hr (by
      rw [abs_sub_comm, abs_of_pos hr] at hst
      exact hst) x
    simpa [sub_add_cancel, abs_sub_comm] using hraw
end
end Chemotaxis.Paper3
end

open Filter MeasureTheory Set Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.IntervalMildPicardThreshold (unitClip)
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1

theorem solution
    (p : CM2Params) (hm : 1 ≤ p.m)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    IntervalDomainMContactSmallCeiling u := by
  intro eps heps
  obtain ⟨Th, M, G, hTh, hM, hG, hsup, hholder⟩ :=
    intervalDomainM_globalBounded_eventual_holder p huv
  obtain ⟨Tt, hTt, htime⟩ :=
    intervalDomainM_globalBounded_eventual_time_equi p huv
  obtain ⟨δt, hδt, htimemod⟩ := htime (eps / 2) (by linarith)
  let τ : ℝ := min (δt / 2) (1 / 2)
  have hτ : 0 < τ := lt_min (half_pos hδt) (by norm_num)
  have hτδ : τ < δt := by
    have := min_le_left (δt / 2) (1 / 2 : ℝ)
    linarith
  let T0 : ℝ := max Th Tt + τ
  have hT0 : 0 < T0 := by
    have : 0 < max Th Tt := hTh.trans_le (le_max_left _ _)
    dsimp [T0]
    positivity
  let eta : ℝ := eps / 2
  have heta : 0 < eta := half_pos heps
  let mass0 : ℝ := holderHalfSqrtSeedMassLower eta G
  have hmass0 : 0 < mass0 :=
    holderHalfSqrtSeedMassLower_pos heta hG
  let floor0 : ℝ := positiveTimeWindowHeatKernelFloor τ
  have hfloor0 : 0 < floor0 := positiveTimeWindowHeatKernelFloor_pos hτ
  let E : ℝ := intervalDomainMLinearBarrierDiscount p M
  have hE : 0 ≤ E := intervalDomainMLinearBarrierDiscount_nonneg hm hM.le
  let d : ℝ := Real.exp (-E * (2 * τ)) * (floor0 * mass0) ^ 2
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos (Real.exp_pos _)
      (sq_pos_of_pos (mul_pos hfloor0 hmass0))
  refine ⟨T0, hT0, d / 2, half_pos hd, ?_⟩
  intro t ht hmin y
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · by_contra hnot
    have hlarge : eps < |intervalDomainLift (u t) y| := lt_of_not_ge hnot
    have htpos : 0 < t := lt_of_lt_of_le hT0 ht
    let X : intervalDomainPoint := ⟨y, hy⟩
    have hHpos : 0 < t + τ + 1 := by positivity
    have hclassNow := huv.classical (t + τ + 1) hHpos
    have hut_pos : 0 < u t X :=
      hclassNow.u_pos_prime htpos (by linarith)
    have hlargeX : eps < u t X := by
      have hlarge' : eps < |u t X| := by
        simpa [intervalDomainLift, hy, X] using hlarge
      rwa [abs_of_pos hut_pos] at hlarge'
    let s : ℝ := t - τ
    have hsTh : Th ≤ s := by
      dsimp [s, T0] at *
      linarith [le_max_left Th Tt]
    have hsTt : Tt ≤ s := by
      dsimp [s, T0] at *
      linarith [le_max_right Th Tt]
    have htTt : Tt ≤ t := hsTt.trans (by dsimp [s]; linarith)
    have htimeDist : |t - s| < δt := by
      have : t - s = τ := by dsimp [s]; ring
      rw [this, abs_of_pos hτ]
      exact hτδ
    have hback := htimemod s t hsTt htTt htimeDist X
    have hus_eta : eta ≤ u s X := by
      dsimp [eta]
      nlinarith [hlargeX, (abs_lt.mp hback).2]
    have hspos : 0 < s := lt_of_lt_of_le hTh hsTh
    have hholder_s : ∀ x z : intervalDomainPoint,
        |u s x - u s z| ≤ G * |x.1 - z.1| ^ ((1 : ℝ) / 2) :=
      hholder s hsTh
    let L : ℝ := 2 * τ
    have hL : 0 < L := by dsimp [L]; positivity
    let H : ℝ := t + τ + 1
    have hH : 0 < H := by dsimp [H]; positivity
    have hsol : IsPaper2ClassicalSolution intervalDomainM p H u v :=
      huv.classical H hH
    have hsLH : s + L < H := by
      dsimp [s, L, H]
      linarith
    have hu_le : ∀ r ∈ Set.Icc (0 : ℝ) L,
        ∀ x : intervalDomainPoint, u (s + r) x ≤ M := by
      intro r hr x
      have htimeTail : Th ≤ s + r := hsTh.trans (le_add_of_nonneg_right hr.1)
      have htimeMem : s + r ∈ Set.Ioo (0 : ℝ) H := by
        constructor
        · exact lt_of_lt_of_le hTh htimeTail
        · dsimp [H, L, s] at *
          linarith [hr.2]
      have habs := intervalDomainM_abs_lift_le_supNorm hsol htimeMem x.2
      have hlift : intervalDomainLift (u (s + r)) x.1 = u (s + r) x := by
        simp [intervalDomainLift]
      exact (le_abs_self _).trans (by
        rw [← hlift]
        exact habs.trans (hsup (s + r) htimeTail))
    rcases intervalDomainM_classical_positiveStrip_squareHeat_lower
        hm hsol hspos hL hsLH hM.le hu_le hτ with
      ⟨δ, hδ, hδτ, K, f, hf_eq, hf_cont, hseed, hcoeff, hl2, hbar⟩
    have hw_cont : Continuous (u s) :=
      Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous hsol
        ⟨hspos, by dsimp [H, s]; linarith⟩
    have hmass : mass0 ≤ ∫ z, f z ∂(intervalMeasure 1) := by
      rw [hf_eq]
      simpa [mass0, eta] using
        (halfRestartSliceSqrtSeed_integral_lower_of_holder_point
          hw_cont heta hG hholder_s hus_eta)
    have hf_bound : ∀ z, |f z| ≤ Real.sqrt M / 2 := by
      intro z
      have hUle : u s (unitClip z) ≤ M := by
        have hraw := hu_le 0 (by
          constructor
          · norm_num
          · dsimp [L]
            positivity) (unitClip z)
        simpa using hraw
      have hUnn : 0 ≤ u s (unitClip z) :=
        (hsol.u_pos_prime hspos (by dsimp [H, s]; linarith)).le
      rw [hf_eq]
      change |Real.sqrt (u s (unitClip z)) / 2| ≤ Real.sqrt M / 2
      rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hUle) (by norm_num)
    have hf_int : Integrable f (intervalMeasure 1) :=
      intervalMeasure_integrable_of_abs_bound hf_cont.aestronglyMeasurable hf_bound
    have hf_nonneg : ∀ z, z ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ f z := by
      intro z hz
      exact hseed.nonneg z hz
    have hheatTime : δ + τ ∈ Set.Icc τ (2 * τ) := by
      constructor <;> linarith
    have hSmass_pos : 0 < floor0 * mass0 := mul_pos hfloor0 hmass0
    have hexp : Real.exp (-E * (2 * τ)) ≤ Real.exp (-E * (δ + τ)) := by
      apply Real.exp_le_exp.mpr
      have hsum : δ + τ ≤ 2 * τ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsum hE]
    have hminLower : d ≤ intervalDomainSpatialMin u t := by
      let Hmin := intervalDomainM_generalM_compactMinFamily huv
      rcases Hmin.exists_min t with ⟨z, hz, hzmin⟩
      have hSzfloor : floor0 * (∫ q, f q ∂(intervalMeasure 1)) ≤
          intervalFullSemigroupOperator (δ + τ) f z := by
        simpa [floor0] using
          positiveTimeWindowHeatKernelFloor_mul_integral_le_semigroup
            hτ hheatTime hz hf_int hf_cont.aestronglyMeasurable
            hf_nonneg hf_bound
      have hSzmass : floor0 * mass0 ≤
          intervalFullSemigroupOperator (δ + τ) f z :=
        (mul_le_mul_of_nonneg_left hmass hfloor0.le).trans hSzfloor
      have hSz_nonneg : 0 ≤ intervalFullSemigroupOperator (δ + τ) f z :=
        hSmass_pos.le.trans hSzmass
      have hSqz : (floor0 * mass0) ^ 2 ≤
          (intervalFullSemigroupOperator (δ + τ) f z) ^ 2 :=
        (sq_le_sq₀ hSmass_pos.le hSz_nonneg).2 hSzmass
      have hdzbar : d ≤ squareHeatBarrier E f (δ + τ) z := by
        unfold squareHeatBarrier
        dsimp [d]
        exact mul_le_mul hexp hSqz (sq_nonneg _) (Real.exp_nonneg _)
      have hbarz := hbar τ z hτ (by dsimp [L]; linarith) hz
      have htime : s + τ = t := by dsimp [s]; ring
      have hclampMin : classicalClampField u t z =
          intervalDomainSpatialMin u t := by
        rw [classicalClampField_eq_lift (u := u) (t := t) hz]
        simpa [intervalDomainActualLinearDanskinF, htpos] using hzmin
      have hbarz' : squareHeatBarrier E f (δ + τ) z ≤
          classicalClampField u t z := by
        simpa [E, htime] using hbarz
      exact hdzbar.trans (hbarz'.trans_eq hclampMin)
    linarith
  · simp [intervalDomainLift, hy, heps.le]
