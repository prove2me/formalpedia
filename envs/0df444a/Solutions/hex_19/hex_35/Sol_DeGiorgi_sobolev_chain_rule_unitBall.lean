-- Prove2me | solution 1 for DeGiorgi.sobolev_chain_rule_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:57:43.116281+00:00
-- url     : https://prove2.me/submissions/728df364-2000-47c2-af9a-c9b922a9b2fa

import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Theorems.hex_32.hex_cd.Thm_DeGiorgi_HasWeakPartialDeriv_of_contDiff
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_98.hex_20.Thm_DeGiorgi_exists_smooth_W12_approx_on_unitBall

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Manifold
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem chain_rule_smooth_ibp
    {Ω : Set E} (hΩ : IsOpen Ω) (i : Fin d)
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (_hf_cs : HasCompactSupport f)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (_hΦ0 : Φ 0 = 0) :
    ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, (Φ (f x)) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, (deriv Φ (f x) * (fderiv ℝ f x) (EuclideanSpace.single i 1)) * φ x := by
  let _ := (inferInstance : NeZero d)
  have hΦf : ContDiff ℝ (⊤ : ℕ∞) (Φ ∘ f) := hΦ.comp hf
  have hfderiv : ∀ x, fderiv ℝ (Φ ∘ f) x =
      (fderiv ℝ Φ (f x)).comp (fderiv ℝ f x) := by
    intro x
    exact (hΦ.differentiable (by simp) (f x)).hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt |>.fderiv
  have hweak := HasWeakPartialDeriv.of_contDiff (i := i) hΩ (hΦf.of_le (by simp))
  intro φ hφ hφ_cs hφ_supp
  have hkey := hweak φ hφ hφ_cs hφ_supp
  simp only [comp_apply] at hkey
  convert hkey using 2
  congr 1
  ext x
  rw [hfderiv x, ContinuousLinearMap.comp_apply]
  have hΦ_diff : DifferentiableAt ℝ Φ (f x) := hΦ.differentiable (by simp) (f x)
  rw [hΦ_diff.hasDerivAt.hasFDerivAt.fderiv]
  simp [smul_eq_mul, mul_comm]
set_option maxHeartbeats 400000 in
omit [NeZero d] in
private theorem integral_mul_tendsto_of_eLpNorm_tendsto
    {S : Set E} (_hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict S))
    (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (h_conv : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2
      (volume.restrict S)) atTop (nhds 0))
    {ψ : E → ℝ} (hψ_bdd : ∃ C, ∀ x, |ψ x| ≤ C)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict S)) :
    Tendsto (fun n => ∫ x in S, f n x * ψ x) atTop
      (nhds (∫ x in S, g x * ψ x)) := by
  obtain ⟨C, hC⟩ := hψ_bdd
  set μ := volume.restrict S
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_lt hS_fin)
  -- Pointwise bound: ‖(f n x - g x) * ψ x‖ₑ ≤ ‖C‖ₑ * ‖f n x - g x‖ₑ
  have h_ptwise : ∀ n x, ‖(f n x - g x) * ψ x‖ₑ ≤ ‖(C : ℝ)‖ₑ * ‖f n x - g x‖ₑ := by
    intro n x
    simp only [enorm_mul]
    calc ‖f n x - g x‖ₑ * ‖ψ x‖ₑ
        = ‖ψ x‖ₑ * ‖f n x - g x‖ₑ := mul_comm _ _
      _ ≤ ‖(C : ℝ)‖ₑ * ‖f n x - g x‖ₑ := by
          gcongr
          rw [enorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
          exact (hC x).trans (le_abs_self C)
  -- ‖C‖ₑ is finite
  have hC_ne_top : ‖(C : ℝ)‖ₑ ≠ ⊤ := enorm_ne_top
  -- Bound lintegral: ∫⁻ ‖(f_n - g) * ψ‖ₑ ≤ ‖C‖ₑ * eLpNorm(f_n - g, 1, μ)
  have h_lintegral_bound : ∀ n, ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ ≤
      ‖(C : ℝ)‖ₑ * eLpNorm (fun x => f n x - g x) 1 μ := by
    intro n
    calc ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ
        ≤ ∫⁻ x, ‖(C : ℝ)‖ₑ * ‖f n x - g x‖ₑ ∂μ :=
          lintegral_mono (h_ptwise n)
      _ = ‖(C : ℝ)‖ₑ * ∫⁻ x, ‖f n x - g x‖ₑ ∂μ :=
          lintegral_const_mul' _ _ hC_ne_top
      _ = ‖(C : ℝ)‖ₑ * eLpNorm (fun x => f n x - g x) 1 μ := by
          rw [eLpNorm_one_eq_lintegral_enorm]
  -- L1 ≤ L2 * vol^{1/2}
  have h_L1_le_L2 : ∀ n, eLpNorm (fun x => f n x - g x) 1 μ ≤
      eLpNorm (fun x => f n x - g x) 2 μ * μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2) :=
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) ((hf_meas n).sub hg_meas)
  -- vol^{1/2} is finite
  have hV_ne_top : μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  -- K := ‖C‖ₑ * vol^{1/2}
  set K : ℝ≥0∞ := ‖(C : ℝ)‖ₑ * μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2)
  have hK_ne_top : K ≠ ⊤ := ENNReal.mul_ne_top hC_ne_top hV_ne_top
  -- ∫⁻ ‖(f_n-g)*ψ‖ₑ ≤ K * eLpNorm(f_n-g, 2)
  have h_bound2 : ∀ n, ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ ≤
      K * eLpNorm (fun x => f n x - g x) 2 μ := by
    intro n
    calc ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ
        ≤ ‖(C : ℝ)‖ₑ * eLpNorm (fun x => f n x - g x) 1 μ := h_lintegral_bound n
      _ ≤ ‖(C : ℝ)‖ₑ * (eLpNorm (fun x => f n x - g x) 2 μ *
            μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2)) := by gcongr; exact h_L1_le_L2 n
      _ = K * eLpNorm (fun x => f n x - g x) 2 μ := by dsimp [K]; ring
  -- Squeeze: upper bound → 0
  have h_lintegral_tendsto : Tendsto (fun n => ∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ)
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ≥0∞))) _
      (Eventually.of_forall (fun _ => (bot_le : (0 : ℝ≥0∞) ≤ _))) (Eventually.of_forall h_bound2)
    change Tendsto (fun n => K * eLpNorm (fun x => f n x - g x) 2 μ) atTop (nhds 0)
    rw [show (0 : ℝ≥0∞) = K * 0 from by simp]
    exact ENNReal.Tendsto.const_mul h_conv (Or.inr hK_ne_top)
  have h_diff_int : ∀ᶠ n in atTop,
      Integrable (fun x => (f n x - g x) * ψ x) μ := by
    have h_diff_memLp : ∀ᶠ n in atTop, MemLp (fun x => f n x - g x) 2 μ := by
      have := h_conv.eventually (gt_mem_nhds ENNReal.zero_lt_top)
      filter_upwards [this] with n hn
      exact ⟨(hf_meas n).sub hg_meas, hn⟩
    filter_upwards [h_diff_memLp] with n hn
    exact (memLp_one_iff_integrable.mp
      (hn.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))).mul_bdd
      hψ_meas (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC x))
  -- ∫ (f_n - g) * ψ → 0
  have h_diff_integral : Tendsto (fun n => ∫ x, (f n x - g x) * ψ x ∂μ) atTop (nhds 0) := by
    have htoReal : Tendsto (fun n => (∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ).toReal) atTop (nhds 0) := by
      rw [← ENNReal.toReal_zero]
      exact (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h_lintegral_tendsto
    have hnorm : Tendsto (fun n => ‖∫ x, (f n x - g x) * ψ x ∂μ‖) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htoReal
      filter_upwards [h_diff_int] with n hn
      calc ‖∫ x, (f n x - g x) * ψ x ∂μ‖
          ≤ ∫ x, ‖(f n x - g x) * ψ x‖ ∂μ := norm_integral_le_integral_norm _
        _ = (∫⁻ x, ‖(f n x - g x) * ψ x‖ₑ ∂μ).toReal :=
          integral_norm_eq_lintegral_enorm hn.aestronglyMeasurable
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  by_cases hgψ_int : Integrable (fun x => g x * ψ x) μ
  · -- g * ψ integrable
    have h_fnψ_int : ∀ᶠ n in atTop, Integrable (fun x => f n x * ψ x) μ := by
      filter_upwards [h_diff_int] with n hn
      have heq : (fun x => f n x * ψ x) = (fun x => (f n x - g x) * ψ x + g x * ψ x) := by
        ext x; ring
      rw [heq]; exact hn.add hgψ_int
    -- The sequence ∫ f_n * ψ ∂μ - ∫ g * ψ ∂μ = ∫ (f_n - g) * ψ ∂μ → 0
    have h_sub_eq : ∀ᶠ n in atTop,
        ∫ x, f n x * ψ x ∂μ - ∫ x, g x * ψ x ∂μ =
        ∫ x, (f n x - g x) * ψ x ∂μ := by
      filter_upwards [h_fnψ_int] with n hn
      rw [← integral_sub hn hgψ_int]
      congr 1; ext x; ring
    have h_sub_tendsto : Tendsto
        (fun n => ∫ x, f n x * ψ x ∂μ - ∫ x, g x * ψ x ∂μ) atTop (nhds 0) :=
      h_diff_integral.congr' (h_sub_eq.mono fun n hn => hn.symm)
    exact tendsto_sub_nhds_zero_iff.mp h_sub_tendsto
  · -- g * ψ not integrable ⟹ f_n * ψ eventually not integrable
    have h_fnψ_not_int : ∀ᶠ n in atTop, ¬Integrable (fun x => f n x * ψ x) μ := by
      filter_upwards [h_diff_int] with n hn hfn
      exact hgψ_int (show Integrable (fun x => g x * ψ x) μ from by
        have heq : (fun x => g x * ψ x) = (fun x => f n x * ψ x - (f n x - g x) * ψ x) := by
          ext x; ring
        rw [heq]; exact hfn.sub hn)
    rw [show (∫ x in S, g x * ψ x) = ∫ x, g x * ψ x ∂μ from rfl,
        show (fun n => ∫ x in S, f n x * ψ x) = (fun n => ∫ x, f n x * ψ x ∂μ) from rfl,
        integral_undef hgψ_int]
    exact tendsto_nhds_of_eventually_eq (h_fnψ_not_int.mono fun n hn => integral_undef hn)
omit [NeZero d] in
private theorem integral_bdd_mul_L1_tendsto
    {S : Set E} (_hS : MeasurableSet S) (_hS_fin : volume S < ⊤)
    {h : ℕ → E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hh_bdd : ∀ n x, |h n x| ≤ M)
    {g_diff : ℕ → E → ℝ}
    (hg_int : ∀ n, IntegrableOn (g_diff n) S volume)
    (hg_L1 : Tendsto (fun n => ∫ x in S, ‖g_diff n x‖) atTop (nhds 0))
    {ψ : E → ℝ} {C : ℝ} (hψ_bdd : ∀ x, |ψ x| ≤ C) :
    Tendsto (fun n => ∫ x in S, h n x * g_diff n x * ψ x) atTop (nhds 0) := by
  apply squeeze_zero_norm (a := fun n => M * |C| * ∫ x in S, ‖g_diff n x‖)
  · intro n
    -- Pointwise bound: ‖h n x * g_diff n x * ψ x‖ ≤ M * |C| * ‖g_diff n x‖
    have key : ∀ x, ‖h n x * g_diff n x * ψ x‖ ≤ M * |C| * ‖g_diff n x‖ := by
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |h n x| * |g_diff n x| * |ψ x|
          ≤ M * |g_diff n x| * |C| :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hh_bdd n x) (abs_nonneg _))
            ((hψ_bdd x).trans (le_abs_self C)) (abs_nonneg _) (mul_nonneg hM (abs_nonneg _))
        _ = M * |C| * |g_diff n x| := by ring
        _ = M * |C| * ‖g_diff n x‖ := by rw [Real.norm_eq_abs]
    calc ‖∫ x in S, h n x * g_diff n x * ψ x‖
        ≤ ∫ x in S, M * |C| * ‖g_diff n x‖ :=
        norm_integral_le_of_norm_le
          ((hg_int n).norm.const_mul _)
          (Eventually.of_forall (fun x => key x))
      _ = M * |C| * ∫ x in S, ‖g_diff n x‖ := integral_const_mul _ _
  · -- M * |C| * ∫_S ‖g_n‖ → 0
    have : Tendsto (fun n => M * |C| * (∫ x in S, ‖g_diff n x‖)) atTop (nhds (M * |C| * 0)) :=
      hg_L1.const_mul (M * |C|)
    simp only [mul_zero] at this; exact this
omit [NeZero d] in
private theorem integral_dominated_convergence_term
    {S : Set E} (_hS : MeasurableSet S)
    {h : ℕ → E → ℝ} {M : ℝ} (hh_bdd : ∀ n x, |h n x| ≤ M)
    (hh_meas : ∀ n, AEStronglyMeasurable (fun x => h n x) (volume.restrict S))
    (hh_ae : ∀ᵐ x ∂(volume.restrict S), Tendsto (fun n => h n x) atTop (nhds 0))
    {w : E → ℝ} (hw_int : IntegrableOn w S volume) :
    Tendsto (fun n => ∫ x in S, h n x * w x) atTop (nhds 0) := by
  rw [show (0 : ℝ) = ∫ _ in S, (0 : ℝ) from by simp]
  apply tendsto_integral_of_dominated_convergence (fun x => |M| * ‖w x‖)
    (μ := volume.restrict S)
  · intro n; exact (hh_meas n).mul hw_int.aestronglyMeasurable
  · exact hw_int.norm.const_mul _
  · intro n; filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hh_bdd n x).trans (le_abs_self M)) (abs_nonneg _)
  · filter_upwards [hh_ae] with x hx
    simpa using hx.mul_const _
omit [NeZero d] in
private theorem eLpNorm_one_tendsto_of_eLpNorm_two_tendsto
    {S : Set E} (hS_fin : volume S < ⊤)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict S))
    (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2
      (volume.restrict S)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x in S, ‖f n x - g x‖) atTop (nhds 0) := by
  set μ := volume.restrict S
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_lt hS_fin)
  set K := μ Set.univ ^ ((1 : ℝ) / 1 - 1 / 2)
  have h_L1_le_L2 : ∀ n, eLpNorm (fun x => f n x - g x) 1 μ ≤
      eLpNorm (fun x => f n x - g x) 2 μ * K :=
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      ((hf_meas n).sub hg_meas)
  have h_L1_tendsto : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 1 μ)
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ * K)
        atTop (nhds 0) from ?_)
      (Eventually.of_forall (fun _ => (bot_le : (0 : ℝ≥0∞) ≤ _)))
      (Eventually.of_forall h_L1_le_L2)
    rw [show (0 : ℝ≥0∞) = 0 * K from by simp]
    exact ENNReal.Tendsto.mul_const h (Or.inr (by
      simp only [K]
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)))
  have h_eq : ∀ n, ∫ x in S, ‖f n x - g x‖ =
      (eLpNorm (fun x => f n x - g x) 1 μ).toReal := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact integral_norm_eq_lintegral_enorm
      ((hf_meas n).sub hg_meas)
  rw [show (0 : ℝ) = (0 : ℝ≥0∞).toReal from by simp]
  exact (Filter.Tendsto.congr (fun n => (h_eq n).symm))
    ((ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h_L1_tendsto)
omit [NeZero d] in
private theorem exists_ae_tendsto_of_eLpNorm_tendsto
    {S : Set E} (_hS : MeasurableSet S)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict S))
    (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2
      (volume.restrict S)) atTop (nhds 0)) :
    ∃ (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ᵐ x ∂(volume.restrict S), Tendsto (fun k => f (ns k) x) atTop (nhds (g x)) := by
  have htim : TendstoInMeasure (volume.restrict S) f atTop g := by
    exact MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) hf_meas hg_meas h
  exact htim.exists_seq_tendsto_ae
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Manifold
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 800000
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (i : Fin d)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv' (d := d) i
      (fun x => deriv Φ (u x) * hw.weakGrad x i)
      (fun x => Φ (u x))
      (Metric.ball (0 : E) 1) := by
  obtain ⟨M, hM⟩ := hΦ'_bdd
  have hM_pos : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hB_fin : volume (Metric.ball (0 : E) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall (0 : E) 1).measure_lt_top
  obtain ⟨ψ, hψ_smooth, hψ_cs, hψ_L2, hψ_grad⟩ :=
    exists_smooth_W12_approx_on_unitBall (d := d) hw
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_ae_tendsto_of_eLpNorm_tendsto
    measurableSet_ball
    (fun n => (hψ_smooth n).continuous.aestronglyMeasurable.restrict)
    hw.memLp.aestronglyMeasurable
    hψ_L2
  intro φ hφ hφ_cs hφ_supp
  have hIBP : ∀ n,
      ∫ x in Metric.ball (0 : E) 1, Φ (ψ (ns n) x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
        (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x := by
    intro n
    exact chain_rule_smooth_ibp isOpen_ball i (hψ_smooth (ns n)) (hψ_cs (ns n)) hΦ hΦ0
      φ hφ hφ_cs hφ_supp
  -- === hLHS ===
  have hLHS : Tendsto
      (fun n => ∫ x in Metric.ball (0 : E) 1, Φ (ψ (ns n) x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      atTop
      (nhds (∫ x in Metric.ball (0 : E) 1, Φ (u x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    have hΦ_lip : LipschitzWith ⟨M, hM_pos⟩ Φ :=
      lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
        change ‖deriv Φ t‖ ≤ M
        exact (Real.norm_eq_abs _).symm ▸ hM t)
    have hΦ_ptwise : ∀ n x, ‖Φ (ψ (ns n) x) - Φ (u x)‖ ≤ M * ‖ψ (ns n) x - u x‖ := by
      intro n x
      have := hΦ_lip.dist_le_mul (ψ (ns n) x) (u x)
      rw [Real.dist_eq, Real.dist_eq] at this
      exact this
    set μ := volume.restrict (Metric.ball (0 : E) 1)
    have hΦψ_L2 : Tendsto (fun n => eLpNorm (fun x => Φ (ψ (ns n) x) - Φ (u x)) 2 μ)
        atTop (nhds 0) := by
      have hψ_sub : Tendsto (fun n => eLpNorm (fun x => ψ (ns n) x - u x) 2 μ)
          atTop (nhds 0) := hψ_L2.comp hns_mono.tendsto_atTop
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun n => ‖(M : ℝ)‖ₑ * eLpNorm (fun x => ψ (ns n) x - u x) 2 μ)
          atTop (nhds 0) from ?_)
        (Eventually.of_forall (fun _ => (bot_le : (0 : ℝ≥0∞) ≤ _)))
        (Eventually.of_forall (fun n => ?_))
      · rw [show (0 : ℝ≥0∞) = ‖(M : ℝ)‖ₑ * 0 from by simp]
        exact ENNReal.Tendsto.const_mul hψ_sub (Or.inr enorm_ne_top)
      · calc eLpNorm (fun x => Φ (ψ (ns n) x) - Φ (u x)) 2 μ
            ≤ eLpNorm (fun x => M * (ψ (ns n) x - u x)) 2 μ := by
              apply eLpNorm_mono (fun x => ?_)
              calc ‖Φ (ψ (ns n) x) - Φ (u x)‖
                  ≤ M * ‖ψ (ns n) x - u x‖ := hΦ_ptwise n x
                _ = ‖M * (ψ (ns n) x - u x)‖ := by
                    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_pos]
          _ = ‖(M : ℝ)‖ₑ * eLpNorm (fun x => ψ (ns n) x - u x) 2 μ := by
              rw [show (fun x => M * (ψ (ns n) x - u x)) = M • (fun x => ψ (ns n) x - u x)
                from by ext; simp [smul_eq_mul]]
              exact eLpNorm_const_smul M _ _ _
    have hφ_deriv_cont : Continuous (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hφ_bdd : ∃ C, ∀ x, |(fderiv ℝ φ x) (EuclideanSpace.single i 1)| ≤ C := by
      obtain ⟨C, hC⟩ := (hφ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).exists_bound_of_continuous
        hφ_deriv_cont
      exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
    exact integral_mul_tendsto_of_eLpNorm_tendsto measurableSet_ball hB_fin
      (fun n => hΦ.continuous.comp_aestronglyMeasurable
        ((hψ_smooth (ns n)).continuous.aestronglyMeasurable.restrict))
      (hΦ.continuous.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable)
      hΦψ_L2 hφ_bdd hφ_deriv_cont.aestronglyMeasurable.restrict
  -- === hRHS ===
  have hRHS : Tendsto
      (fun n => ∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
        (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x)
      atTop
      (nhds (∫ x in Metric.ball (0 : E) 1,
        (deriv Φ (u x) * hw.weakGrad x i) * φ x)) := by
    obtain ⟨C_φ, hC_φ⟩ : ∃ C, ∀ x, |φ x| ≤ C := by
      obtain ⟨C, hC⟩ := hφ_cs.exists_bound_of_continuous hφ.continuous
      exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
    have hgi_int : IntegrableOn (fun x => hw.weakGrad x i)
        (Metric.ball (0 : E) 1) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) :=
        isFiniteMeasure_restrict.mpr (ne_top_of_lt hB_fin)
      exact (hw.weakGrad_component_memLp i).integrable one_le_two
    -- Term 1: ∫ Φ'(ψ_n)·(∂ᵢψ_n - gi)·φ → 0
    have hT1 : Tendsto
        (fun n => ∫ x in Metric.ball (0 : E) 1, deriv Φ (ψ (ns n) x) *
          ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x)
        atTop (nhds 0) := by
      have hgrad_L1 : Tendsto
          (fun n => ∫ x in Metric.ball (0 : E) 1,
            ‖(fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i‖)
          atTop (nhds 0) :=
        eLpNorm_one_tendsto_of_eLpNorm_two_tendsto hB_fin
          (fun n => ((hψ_smooth (ns n)).continuous_fderiv (by norm_cast)
            |>.clm_apply continuous_const).aestronglyMeasurable.restrict)
          (hw.weakGrad_component_memLp i).aestronglyMeasurable
          ((hψ_grad i).comp hns_mono.tendsto_atTop)
      exact integral_bdd_mul_L1_tendsto measurableSet_ball hB_fin
        hM_pos (fun n x => hM _)
        (fun n =>
          Integrable.sub
            (((hψ_smooth (ns n)).continuous_fderiv (by norm_cast)
              |>.clm_apply continuous_const).continuousOn.integrableOn_compact
                (isCompact_closedBall (0 : E) 1) |>.mono_set ball_subset_closedBall)
            hgi_int)
        hgrad_L1 hC_φ
    -- Term 2: ∫ (Φ'(ψ_n) - Φ'(u))·gi·φ → 0
    have hT2 : Tendsto
        (fun n => ∫ x in Metric.ball (0 : E) 1,
          (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) * (hw.weakGrad x i * φ x))
        atTop (nhds 0) := by
      apply integral_dominated_convergence_term measurableSet_ball
      · intro n x
        have h1 : |deriv Φ (ψ (ns n) x) - deriv Φ (u x)| ≤
            |deriv Φ (ψ (ns n) x)| + |deriv Φ (u x)| := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (deriv Φ (ψ _ _)),
              ← Real.norm_eq_abs (deriv Φ (u _))]
          exact norm_sub_le _ _
        exact h1.trans (add_le_add (hM _) (hM _))
      · intro n
        have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
        exact ((hΦ'_cont.comp (hψ_smooth (ns n)).continuous).aestronglyMeasurable.restrict.sub
          (hΦ'_cont.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable))
      · filter_upwards [hns_ae] with x hx
        have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
        -- Φ'(ψ_n(x)) → Φ'(u(x)) since ψ_n(x) → u(x) and Φ' is continuous
        have h1 : Tendsto (fun k => deriv Φ (ψ (ns k) x)) atTop
            (nhds (deriv Φ (u x))) :=
          (hΦ'_cont.tendsto (u x)).comp hx
        rw [show (0 : ℝ) = deriv Φ (u x) - deriv Φ (u x) from by ring]
        exact h1.sub tendsto_const_nhds
      · exact hgi_int.mul_bdd hφ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC_φ x))
    -- Algebraic rearrangement + combine T1, T2
    -- Key identity: RHS_n(x) = target(x) + T1_integrand(x) + T2_integrand(x)
    have h_split : ∀ n,
        ∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
          (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x =
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (u x) * hw.weakGrad x i) * φ x) +
        (∫ x in Metric.ball (0 : E) 1, deriv Φ (ψ (ns n) x) *
          ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x) +
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) * (hw.weakGrad x i * φ x)) := by
      intro n
      -- Integrability of the three summands (each is bounded × L¹ × bounded on finite measure)
      have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv (by simp)
      have hgiφ_int := hgi_int.mul_bdd hφ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC_φ x))
      have hT2_int : IntegrableOn (fun x =>
          (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) * (hw.weakGrad x i * φ x))
          (Metric.ball (0 : E) 1) volume :=
        hgiφ_int.bdd_mul
          (((hΦ'_cont.comp (hψ_smooth (ns n)).continuous).aestronglyMeasurable.restrict.sub
            (hΦ'_cont.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable)))
          (Eventually.of_forall (fun x => by
            rw [Real.norm_eq_abs]
            calc |deriv Φ (ψ (ns n) x) - deriv Φ (u x)|
                = ‖deriv Φ (ψ (ns n) x) - deriv Φ (u x)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖deriv Φ (ψ (ns n) x)‖ + ‖deriv Φ (u x)‖ := norm_sub_le _ _
              _ ≤ M + M := by
                  rw [Real.norm_eq_abs, Real.norm_eq_abs]
                  exact add_le_add (hM _) (hM _)))
      have hTarget_int : IntegrableOn (fun x =>
          (deriv Φ (u x) * hw.weakGrad x i) * φ x) (Metric.ball (0 : E) 1) volume :=
        (hgi_int.bdd_mul
          (hΦ'_cont.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable)
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM _))).mul_bdd
          hφ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC_φ x))
      have hT1_int : IntegrableOn (fun x =>
          deriv Φ (ψ (ns n) x) *
            ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x)
          (Metric.ball (0 : E) 1) volume :=
        ((Integrable.sub
            (((hψ_smooth (ns n)).continuous_fderiv (by norm_cast)
              |>.clm_apply continuous_const).continuousOn.integrableOn_compact
                (isCompact_closedBall (0 : E) 1) |>.mono_set ball_subset_closedBall)
            hgi_int).bdd_mul
          ((hΦ'_cont.comp (hψ_smooth (ns n)).continuous).aestronglyMeasurable.restrict)
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM _))).mul_bdd
          hφ.continuous.aestronglyMeasurable.restrict
          (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC_φ x))
      -- Use linearity of integral + pointwise identity (as function-level equality)
      have h_eq : (fun x => (deriv Φ (ψ (ns n) x) *
          (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x) =
          ((fun x => (deriv Φ (u x) * hw.weakGrad x i) * φ x) +
          (fun x => deriv Φ (ψ (ns n) x) *
            ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x)) +
          (fun x => (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) * (hw.weakGrad x i * φ x)) := by
        ext x; simp only [Pi.add_apply]; ring
      rw [h_eq, integral_add' (hTarget_int.add hT1_int) hT2_int,
          integral_add' hTarget_int hT1_int]
    -- RHS_n = target + T1_n + T2_n, and T1_n + T2_n → 0
    -- Use sub_tendsto: show ∫ RHS_n - ∫ target = T1_n + T2_n → 0
    apply tendsto_sub_nhds_zero_iff.mp
    have h_sub_eq : ∀ n,
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
          (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x) -
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (u x) * hw.weakGrad x i) * φ x) =
        (∫ x in Metric.ball (0 : E) 1, deriv Φ (ψ (ns n) x) *
          ((fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) * φ x) +
        (∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) - deriv Φ (u x)) * (hw.weakGrad x i * φ x)) := by
      intro n; simp only [h_split n]; ring
    refine (Filter.Tendsto.congr (fun n => (h_sub_eq n).symm) ?_)
    rw [show (0 : ℝ) = 0 + 0 from by ring]
    exact hT1.add hT2
  -- Uniqueness of limits: hIBP says LHS_n = -RHS_n, so limit of LHS = -(limit of RHS)
  have hLHS2 : Tendsto
      (fun n => ∫ x in Metric.ball (0 : E) 1, Φ (ψ (ns n) x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      atTop (nhds (-∫ x in Metric.ball (0 : E) 1,
        (deriv Φ (u x) * hw.weakGrad x i) * φ x)) := by
    have hIBP' : (fun n => ∫ x in Metric.ball (0 : E) 1, Φ (ψ (ns n) x) *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      (fun n => -∫ x in Metric.ball (0 : E) 1, (deriv Φ (ψ (ns n) x) *
        (fderiv ℝ (ψ (ns n)) x) (EuclideanSpace.single i 1)) * φ x) := by
      ext n; exact hIBP n
    rw [hIBP']
    exact hRHS.neg
  exact tendsto_nhds_unique hLHS hLHS2
end DeGiorgi
