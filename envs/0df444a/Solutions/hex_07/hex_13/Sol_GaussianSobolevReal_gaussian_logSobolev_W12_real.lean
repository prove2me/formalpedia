-- Prove2me | solution 1 for GaussianSobolevReal.gaussian_logSobolev_W12_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:31.837501+00:00
-- url     : https://prove2.me/submissions/041fda6b-8826-4de2-ab9f-a5cffb53a9c4

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Theorems.hex_78.hex_a1.Thm_GaussianSobolevReal_phi_continuous
import Theorems.hex_e1.hex_f5.Thm_GaussianSobolevReal_mul_log_ge_neg_inv_exp
import Theorems.hex_59.hex_3f.Thm_GaussianSobolevReal_tendsto_eLpNorm_sub_of_sobolev
import Theorems.hex_23.hex_01.Thm_GaussianSobolevReal_tendsto_eLpNorm_sq_sub_of_tendsto_L2
import Theorems.hex_42.hex_4f.Thm_GaussianSobolevReal_tendsto_eLpNorm_fderiv_sub_of_sobolev
import Theorems.hex_46.hex_f3.Thm_GaussianSobolevReal_phi_add_inv_exp_nonneg
import Theorems.hex_bc.hex_39.Thm_GaussianSobolevReal_hasCompactSupport_sq
import Theorems.hex_71.hex_6f.Thm_GaussianSobolevReal_integrable_phi_sq_of_compactSupport
import Theorems.hex_26.hex_e2.Thm_GaussianSobolevReal_integrable_phi_sq_add_const
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_bc.hex_1b.Thm_GaussianLSI_gaussian_logSobolev_CompSmo_fderiv
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_89.hex_28.Thm_GaussianSobolevReal_exists_smooth_compactSupport_seq_tendsto_real
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
import Theorems.hex_fc.hex_80.Thm_MeasureTheory_exists_seq_tendsto_ae_of_tendsto_eLpNorm_one
import Theorems.hex_31.hex_b0.Thm_contDiff_charFun
import Theorems.hex_de.hex_ea.Thm_continuous_charFun
attribute [local fun_prop] contDiff_charFun
attribute [local fun_prop] continuous_charFun
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}
namespace GaussianSobolevReal
theorem _root_.solution {f : ℝ → ℝ}
    (hf : MemW12GaussianReal f (gaussianReal 0 1))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    LogSobolev.entropy GaussianPoincare.stdGaussianMeasure (fun x => (f x)^2) ≤
      2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂GaussianPoincare.stdGaussianMeasure := by
  classical
  let μ : Measure ℝ := gaussianReal 0 1
  have hprob : IsProbabilityMeasure μ := by infer_instance
  obtain ⟨g, hg_smooth, hg_supp, h_sob_tend⟩ :=
    exists_smooth_compactSupport_seq_tendsto_real f hf hf_diff hf_grad_cont
  let q : ℝ → ℝ := fun x => (f x)^2
  let qk : ℕ → ℝ → ℝ := fun k x => (g k x)^2
  have h_L2 : Tendsto (fun k => eLpNorm (f - g k) 2 μ) atTop (nhds 0) :=
    tendsto_eLpNorm_sub_of_sobolev f g μ h_sob_tend
  have h_L1 : Tendsto (fun k => eLpNorm (fun x => qk k x - q x) (1 : ENNReal) μ)
      atTop (nhds 0) := by
    have hf_cont : Continuous f := hf_diff.continuous
    have hg_cont : ∀ k, Continuous (g k) := fun k => (hg_smooth k).continuous
    have hf_mem : MemLp f 2 μ := hf.1
    simpa [q, qk] using
      (tendsto_eLpNorm_sq_sub_of_tendsto_L2 f g μ hf_cont hg_cont hf_mem h_L2)
  have h_int_q : Integrable q μ := hf.1.integrable_sq
  have h_int_qk : ∀ k, Integrable (qk k) μ := by
    intro k
    have hg_cont : Continuous (g k) := (hg_smooth k).continuous
    have hqk_cont : Continuous (fun x => (g k x)^2) := by
      fun_prop
    have hqk_supp : HasCompactSupport (fun x => (g k x)^2) :=
      hasCompactSupport_sq (hg_supp k)
    exact hqk_cont.integrable_of_hasCompactSupport hqk_supp
  have h_int_qk_event : ∀ᶠ k in atTop, Integrable (qk k) μ :=
    Eventually.of_forall h_int_qk
  have h_m_tend :
      Tendsto (fun k => ∫ x, qk k x ∂μ) atTop (nhds (∫ x, q x ∂μ)) := by
    have h_int_tend := tendsto_integral_of_L1' (f := q)
      h_int_q.aestronglyMeasurable h_int_qk_event h_L1
    simpa [q, qk] using h_int_tend
  have h_mlog_tend :
      Tendsto (fun k =>
        (∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ))
        atTop (nhds ((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ))) := by
    exact (Real.continuous_mul_log.continuousAt.tendsto).comp h_m_tend
  let a : ℕ → ℝ := fun k => ∫ x, phi (qk k x) ∂μ
  have h_phi_int : ∀ k, Integrable (fun x => phi (qk k x)) μ := by
    intro k
    have hg_cont : Continuous (g k) := (hg_smooth k).continuous
    exact integrable_phi_sq_of_compactSupport (μ := μ) hg_cont (hg_supp k)
  have h_a_lower : ∀ k, -(1 / Real.exp 1) ≤ a k := by
    intro k
    have h_nonneg : ∀ᵐ x ∂μ, -(1 / Real.exp 1) ≤ phi (qk k x) := by
      refine Eventually.of_forall ?_
      intro x
      have hqk : 0 ≤ qk k x := sq_nonneg _
      exact mul_log_ge_neg_inv_exp (qk k x) hqk
    have h_const_int : (∫ x, (-(1 / Real.exp 1)) ∂μ) = -(1 / Real.exp 1) := by
      simp [integral_const]
    have h_le := integral_mono_ae (integrable_const (-(1 / Real.exp 1)))
      (h_phi_int k) h_nonneg
    linarith [h_le, h_const_int]
  have h_a_bdd_below : IsBoundedUnder (· ≥ ·) atTop a :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall h_a_lower)
  have hg_compact : ∀ k, EfronSteinApp.CompactlySupportedSmooth (g k) := by
    intro k
    constructor
    · have h2_le : (2 : ℕ∞) ≤ ⊤ := le_top
      exact ContDiff.of_le (hg_smooth k) (WithTop.coe_le_coe.mpr h2_le)
    · exact hg_supp k
  have h_entropy_le :
      ∀ k, LogSobolev.entropy μ (qk k) ≤ 2 * ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ := by
    intro k
    have h :=
      GaussianLSI.gaussian_logSobolev_CompSmo_fderiv (f := g k) (hg_compact k)
    simpa [GaussianPoincare.stdGaussianMeasure, GaussianPoincare.stdGaussian, μ, qk] using h
  have h_grad_cont : ∀ k, Continuous (fun x => fderiv ℝ (g k) x) := by
    intro k
    have hg_contdiff1 : ContDiff ℝ 1 (g k) := (hg_smooth k).of_le (by simp)
    exact (contDiff_one_iff_fderiv.mp hg_contdiff1).2
  have h_grad_int_tend :
      Tendsto (fun k => ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ) atTop
        (nhds (∫ x, ‖fderiv ℝ f x‖^2 ∂μ)) := by
    have hf_mem : MemLp (fun x => ‖fderiv ℝ f x‖) 2 μ := hf.2.norm
    have hg_mem : ∀ k, MemLp (fun x => ‖fderiv ℝ (g k) x‖) 2 μ := by
      intro k
      obtain ⟨C, hC_nonneg, hC_bound⟩ := TaylorBound.deriv_bounded_of_compactlySupported (hg_compact k)
      have h_bound : ∀ x, ‖fderiv ℝ (g k) x‖ ≤ C := by
        intro x
        have h_deriv : |deriv (g k) x| ≤ C := hC_bound x
        have h_norm : ‖fderiv ℝ (g k) x‖ = |deriv (g k) x| := by
          calc
            ‖fderiv ℝ (g k) x‖ = ‖deriv (g k) x‖ := by
              simp [norm_deriv_eq_norm_fderiv (f := g k) (x := x)]
            _ = |deriv (g k) x| := by
              simp [Real.norm_eq_abs]
        simpa [h_norm] using h_deriv
      have h_aesm :
          AEStronglyMeasurable (fun x => ‖fderiv ℝ (g k) x‖) μ :=
        (h_grad_cont k).aestronglyMeasurable.norm
      have h_bdd : ∀ᵐ x ∂μ, (fun x => ‖fderiv ℝ (g k) x‖) x ∈ Set.Icc 0 C := by
        refine Eventually.of_forall ?_
        intro x
        exact ⟨norm_nonneg _, h_bound x⟩
      exact memLp_of_bounded h_bdd h_aesm 2
    have hf_grad_cont' : Continuous (fun x => ‖fderiv ℝ f x‖) :=
      continuous_norm.comp hf_grad_cont
    have hg_grad_cont' : ∀ k, Continuous (fun x => ‖fderiv ℝ (g k) x‖) :=
      fun k => continuous_norm.comp (h_grad_cont k)
    have h_norm_tend :
        Tendsto
          (fun k =>
            eLpNorm
              (fun x => (‖fderiv ℝ (g k) x‖)^2 - (‖fderiv ℝ f x‖)^2) (1 : ENNReal) μ)
          atTop (nhds 0) := by
      have h_grad_tend :
          Tendsto (fun k =>
            eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
            atTop (nhds 0) :=
        tendsto_eLpNorm_fderiv_sub_of_sobolev f g μ hf_diff (fun k => (contDiff_one_iff_fderiv.mp
          ((hg_smooth k).of_le (by simp))).1) h_sob_tend
      have h_norm_tend' :
          Tendsto (fun k =>
            eLpNorm (fun x => ‖fderiv ℝ f x‖ - ‖fderiv ℝ (g k) x‖) 2 μ)
            atTop (nhds 0) := by
        have h_le : ∀ k,
            eLpNorm (fun x => ‖fderiv ℝ f x‖ - ‖fderiv ℝ (g k) x‖) 2 μ ≤
              eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ := by
          intro k
          refine eLpNorm_mono_ae ?_
          refine Eventually.of_forall ?_
          intro x
          simpa [Real.norm_eq_abs] using
            (abs_norm_sub_norm_le (fderiv ℝ f x) (fderiv ℝ (g k) x))
        refine
          tendsto_of_tendsto_of_tendsto_of_le_of_le
            (g := fun _ => (0 : ℝ≥0∞))
            (h := fun k => eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
            (tendsto_const_nhds) h_grad_tend (by intro k; exact bot_le) h_le
      simpa using
        (tendsto_eLpNorm_sq_sub_of_tendsto_L2
          (f := fun x => ‖fderiv ℝ f x‖) (g := fun k x => ‖fderiv ℝ (g k) x‖) (μ := μ)
          hf_grad_cont' hg_grad_cont' hf_mem h_norm_tend')
    have h_int_f : Integrable (fun x => ‖fderiv ℝ f x‖^2) μ :=
      hf_mem.integrable_sq
    have h_int_g : ∀ᶠ k in atTop, Integrable (fun x => ‖fderiv ℝ (g k) x‖^2) μ :=
      Eventually.of_forall (fun k => (hg_mem k).integrable_sq)
    have h_int_tend :=
      tendsto_integral_of_L1' (f := fun x => ‖fderiv ℝ f x‖^2)
        h_int_f.aestronglyMeasurable h_int_g h_norm_tend
    simpa using h_int_tend
  have h_grad_bound : ∀ᶠ k in atTop,
      ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ ≤ ∫ x, ‖fderiv ℝ f x‖^2 ∂μ + 1 := by
    have h := (tendsto_order.1 h_grad_int_tend).2 (∫ x, ‖fderiv ℝ f x‖^2 ∂μ + 1)
      (by linarith)
    exact h.mono (fun k hk => le_of_lt hk)
  have h_mlog_bound : ∀ᶠ k in atTop,
      (∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ) ≤
        (∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ) + 1 := by
    have h := (tendsto_order.1 h_mlog_tend).2
      ((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ) + 1) (by linarith)
    exact h.mono (fun k hk => le_of_lt hk)
  have h_a_bdd_above : IsBoundedUnder (· ≤ ·) atTop a := by
    let B := 2 * (∫ x, ‖fderiv ℝ f x‖^2 ∂μ + 1) + ((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ) + 1)
    refine isBoundedUnder_of_eventually_le (a := B) ?_
    filter_upwards [h_grad_bound, h_mlog_bound] with k hk_grad hk_mlog
    have h_entropy := h_entropy_le k
    have h_expr : a k = LogSobolev.entropy μ (qk k) +
        (∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ) := by
      simp [a, LogSobolev.entropy, qk, phi, sub_eq_add_neg, add_comm]
    calc
      a k = LogSobolev.entropy μ (qk k) +
        (∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ) := h_expr
      _ ≤ 2 * (∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ) +
        (∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ) := by
          exact add_le_add h_entropy le_rfl
      _ ≤ B := by nlinarith
  have h_cobdd : IsCoboundedUnder (· ≥ ·) atTop a :=
    h_a_bdd_above.isCoboundedUnder_ge
  let L : ℝ := Filter.liminf a atTop
  have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop, a k < L + 1 / (n + 1 : ℝ) := by
    intro n
    have hlt : L < L + 1 / (n + 1 : ℝ) := by
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        exact one_div_pos.mpr hpos
      linarith
    exact frequently_lt_of_liminf_lt (f := atTop) (u := a) (b := L + 1 / (n + 1 : ℝ))
      h_cobdd hlt
  obtain ⟨φ, hφ_mono, hφ_bound⟩ := extraction_forall_of_frequently hfreq
  have h_liminf_subseq : L ≤ Filter.liminf (fun n => a (φ n)) atTop := by
    have h_map : map φ atTop ≤ (atTop : Filter ℕ) := (StrictMono.tendsto_atTop hφ_mono)
    have h_bdd_above_map : IsBoundedUnder (· ≤ ·) (map φ atTop) a := by
      obtain ⟨B, hB⟩ := h_a_bdd_above
      exact ⟨B, h_map hB⟩
    have h_cobdd_subseq : IsCoboundedUnder (· ≥ ·) (map φ atTop) a :=
      h_bdd_above_map.isCoboundedUnder_ge
    have h_le :
        Filter.liminf a atTop ≤ Filter.liminf a (map φ atTop) :=
      liminf_le_liminf_of_le h_map h_a_bdd_below h_cobdd_subseq
    calc
      L = Filter.liminf a atTop := rfl
      _ ≤ Filter.liminf a (map φ atTop) := h_le
      _ = Filter.liminf (a ∘ φ) atTop := (Filter.liminf_comp a φ atTop).symm
      _ = Filter.liminf (fun n => a (φ n)) atTop := rfl
  have h_bdd_below_subseq : IsBoundedUnder (· ≥ ·) atTop (fun n => a (φ n)) := by
    obtain ⟨B, hB⟩ := IsBoundedUnder.eventually_ge h_a_bdd_below
    have hB' : ∀ᶠ n in atTop, B ≤ a (φ n) :=
      (StrictMono.tendsto_atTop hφ_mono).eventually hB
    exact isBoundedUnder_of_eventually_ge hB'
  have h_bdd_above_subseq : IsBoundedUnder (· ≤ ·) atTop (fun n => a (φ n)) := by
    refine isBoundedUnder_of_eventually_le (a := L + 1) ?_
    refine Eventually.of_forall ?_
    intro n
    have hle : (1 / (n + 1 : ℝ)) ≤ 1 := by
      have hge : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have h := one_div_le_one_div_of_le (α := ℝ) (a := 1) (b := n + 1) one_pos hge
      simp only [one_div, inv_one] at h
      rw [one_div]
      exact h
    have := hφ_bound n
    linarith
  have h_limsup_subseq : Filter.limsup (fun n => a (φ n)) atTop ≤ L := by
    have h_cobdd_subseq : IsCoboundedUnder (· ≤ ·) atTop (fun n => a (φ n)) :=
      h_bdd_below_subseq.isCoboundedUnder_le
    have h_lim : Tendsto (fun n : ℕ => L + 1 / (n + 1 : ℝ)) atTop (nhds L) := by
      have h_tend :
          Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ))) atTop (nhds (0 : ℝ)) := by
        have h := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
        simpa using h
      simpa using (tendsto_const_nhds.add h_tend)
    have h_limsup_bound :
        Filter.limsup (fun n : ℕ => L + 1 / (n + 1 : ℝ)) atTop = L := by
      exact (Filter.Tendsto.limsup_eq h_lim)
    have h_bdd_v : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => L + 1 / (n + 1 : ℝ)) := by
      refine isBoundedUnder_of_eventually_le (a := L + 1) ?_
      refine Eventually.of_forall ?_
      intro n
      have : 1 / (n + 1 : ℝ) ≤ 1 := by
        have hge : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have h := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 1) hge
        simp only [div_one] at h
        exact h
      linarith
    have h_le := limsup_le_limsup (f := atTop)
      (Filter.Eventually.of_forall (fun n => (le_of_lt (hφ_bound n))))
      h_cobdd_subseq h_bdd_v
    calc Filter.limsup (fun n => a (φ n)) atTop
        ≤ Filter.limsup (fun n : ℕ => L + 1 / (n + 1 : ℝ)) atTop := h_le
      _ = L := h_limsup_bound
  have h_a_tend : Tendsto (fun n => a (φ n)) atTop (nhds L) :=
    tendsto_of_le_liminf_of_limsup_le h_liminf_subseq h_limsup_subseq
      h_bdd_above_subseq h_bdd_below_subseq
  have h_L1_subseq :
      Tendsto (fun n => eLpNorm (fun x => qk (φ n) x - q x) (1 : ENNReal) μ)
        atTop (nhds 0) :=
    h_L1.comp (StrictMono.tendsto_atTop hφ_mono)
  obtain ⟨ns, hns_mono, h_ae_tend⟩ :=
    exists_seq_tendsto_ae_of_tendsto_eLpNorm_one
      (f := fun n x => qk (φ n) x) (g := q)
      (hf := fun n => (hg_smooth (φ n)).continuous.aestronglyMeasurable.pow 2)
      (hg := hf_diff.continuous.aestronglyMeasurable.pow 2) h_L1_subseq
  let qk' : ℕ → ℝ → ℝ := fun n x => qk (φ (ns n)) x
  have h_ae_tend' :
      ∀ᵐ x ∂μ, Tendsto (fun i => qk' i x) atTop (nhds (q x)) := by
    filter_upwards [h_ae_tend] with x hx
    simpa [qk'] using hx
  have h_a_tend' : Tendsto (fun n => a (φ (ns n))) atTop (nhds L) :=
    h_a_tend.comp (StrictMono.tendsto_atTop hns_mono)
  let h : ℝ → ℝ := fun x => phi (q x) + 1 / Real.exp 1
  let hk : ℕ → ℝ → ℝ := fun n x => phi (qk' n x) + 1 / Real.exp 1
  have h_nonneg : 0 ≤ᵐ[μ] h := by
    refine Eventually.of_forall ?_
    intro x
    have hq : 0 ≤ q x := sq_nonneg _
    exact phi_add_inv_exp_nonneg hq
  have hk_nonneg : ∀ n, 0 ≤ᵐ[μ] hk n := by
    intro n
    refine Eventually.of_forall ?_
    intro x
    have hqk : 0 ≤ qk' n x := sq_nonneg _
    exact phi_add_inv_exp_nonneg hqk
  have h_meas : ∀ n, Measurable (fun x => ENNReal.ofReal (hk n x)) := by
    intro n
    have hk_cont : Continuous (hk n) := by
      have hqk_cont : Continuous (qk' n) := by
        have hcont : Continuous (g (φ (ns n))) := (hg_smooth (φ (ns n))).continuous
        have : Continuous (fun x => (g (φ (ns n)) x)^2) := by fun_prop
        simpa [qk', qk] using this
      exact (phi_continuous.comp hqk_cont).add continuous_const
    exact ENNReal.measurable_ofReal.comp hk_cont.measurable
  have h_tend_hk : ∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal (hk n x)) atTop
      (nhds (ENNReal.ofReal (h x))) := by
    filter_upwards [h_ae_tend'] with x hx
    have hphi : Tendsto (fun n => phi (qk' n x)) atTop (nhds (phi (q x))) :=
      (phi_continuous.tendsto _).comp hx
    have hsum : Tendsto (fun n => hk n x) atTop (nhds (h x)) := by
      simpa [hk, h, add_comm] using hphi.const_add (1 / Real.exp 1)
    exact ENNReal.tendsto_ofReal hsum
  have h_liminf_eq :
      ∀ᵐ x ∂μ, Filter.liminf (fun n => ENNReal.ofReal (hk n x)) atTop =
        ENNReal.ofReal (h x) := by
    filter_upwards [h_tend_hk] with x hx
    exact (Filter.Tendsto.liminf_eq hx)
  have h_fatou :
      ∫ x, h x ∂μ ≤ Filter.liminf (fun n => ∫ x, hk n x ∂μ) atTop := by
    have h_fatou_enn :
        ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (hk n x)) atTop ∂μ ≤
          Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (hk n x) ∂μ) atTop :=
      lintegral_liminf_le h_meas
    have h_lhs :
        (∫ x, h x ∂μ) =
          ENNReal.toReal (∫⁻ x, ENNReal.ofReal (h x) ∂μ) := by
      exact integral_eq_lintegral_of_nonneg_ae h_nonneg
        (by
          have h_cont : Continuous h := by
            have hq_cont : Continuous q := hf_diff.continuous.pow 2
            exact (phi_continuous.comp hq_cont).add continuous_const
          exact h_cont.aestronglyMeasurable)
    have h_liminf_eq' :
        (∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (hk n x)) atTop ∂μ) =
          ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
      refine lintegral_congr_ae ?_
      exact h_liminf_eq
    have h_lim_tend :
        Tendsto (fun n => ∫ x, hk n x ∂μ) atTop (nhds (L + 1 / Real.exp 1)) := by
      have h_tend' :
          Tendsto (fun n => a (φ (ns n)) + 1 / Real.exp 1) atTop (nhds (L + 1 / Real.exp 1)) := by
        simpa [a, add_comm] using h_a_tend'.const_add (1 / Real.exp 1)
      have h_eq : (fun n => ∫ x, hk n x ∂μ) =
          fun n => a (φ (ns n)) + 1 / Real.exp 1 := by
        funext n
        simp only [hk, qk', a, one_div]
        rw [integral_add (h_phi_int (φ (ns n))) (integrable_const _)]
        rw [integral_const, smul_eq_mul]
        simp
      simpa [h_eq] using h_tend'
    have h_rhs' :
        Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (hk n x) ∂μ) atTop =
          ENNReal.ofReal (L + 1 / Real.exp 1) := by
      have h_tend_enn :
          Tendsto (fun n => ENNReal.ofReal (∫ x, hk n x ∂μ)) atTop
            (nhds (ENNReal.ofReal (L + 1 / Real.exp 1))) :=
        (ENNReal.tendsto_ofReal h_lim_tend)
      have h_eq' : (fun n => ∫⁻ x, ENNReal.ofReal (hk n x) ∂μ) =
          fun n => ENNReal.ofReal (∫ x, hk n x ∂μ) := by
        funext n
        have hk_int : Integrable (hk n) μ := by
          have hqk_cont : Continuous (g (φ (ns n))) := (hg_smooth (φ (ns n))).continuous
          exact integrable_phi_sq_add_const (μ := μ) hqk_cont (hg_supp (φ (ns n)))
        have hk_eq :
            ENNReal.ofReal (∫ x, hk n x ∂μ) = ∫⁻ x, ENNReal.ofReal (hk n x) ∂μ :=
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hk_int (hk_nonneg n)
        simp [hk_eq]
      simpa [h_eq'] using (Filter.Tendsto.liminf_eq h_tend_enn)
    have h_lhs' : (∫ x, h x ∂μ) =
        ENNReal.toReal (∫⁻ x, ENNReal.ofReal (h x) ∂μ) := h_lhs
    have h_rhs'' :
        Filter.liminf (fun n => ∫ x, hk n x ∂μ) atTop = L + 1 / Real.exp 1 := by
      simpa using (Filter.Tendsto.liminf_eq h_lim_tend)
    -- finish: prove the outer h_fatou goal
    have h_le_enn : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal (L + 1 / Real.exp 1) := by
      calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ
          = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (hk n x)) atTop ∂μ := h_liminf_eq'.symm
        _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (hk n x) ∂μ) atTop := h_fatou_enn
        _ = ENNReal.ofReal (L + 1 / Real.exp 1) := h_rhs'
    have h_rhs_ne : ENNReal.ofReal (L + 1 / Real.exp 1) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h_lhs_ne : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top h_rhs_ne h_le_enn
    have h_le_real := ENNReal.toReal_le_toReal h_lhs_ne h_rhs_ne |>.mpr h_le_enn
    have h_rhs_toReal : (ENNReal.ofReal (L + 1 / Real.exp 1)).toReal = L + 1 / Real.exp 1 := by
      apply ENNReal.toReal_ofReal
      -- L is the liminf of a, and a k ≥ -1/e for all k
      have hL_lower : L ≥ -(1 / Real.exp 1) := by
        have h_lower_bdd : ∀ k, -(1 / Real.exp 1) ≤ a k := h_a_lower
        exact le_liminf_of_le h_cobdd (Eventually.of_forall h_lower_bdd)
      linarith
    rw [h_lhs', h_rhs'']
    rwa [h_rhs_toReal] at h_le_real
  have h_phi_liminf :
      ∫ x, phi (q x) ∂μ ≤ Filter.liminf (fun n => a n) atTop := by
    have h_lim_tend' :
        Tendsto (fun n => ∫ x, hk n x ∂μ) atTop (nhds (L + 1 / Real.exp 1)) := by
      have h_tend'' :
          Tendsto (fun n => a (φ (ns n)) + 1 / Real.exp 1) atTop (nhds (L + 1 / Real.exp 1)) := by
        simpa [a, add_comm] using h_a_tend'.const_add (1 / Real.exp 1)
      have h_eq' : (fun n => ∫ x, hk n x ∂μ) = fun n => a (φ (ns n)) + 1 / Real.exp 1 := by
        funext n
        simp only [hk, qk', a, one_div]
        rw [integral_add (h_phi_int (φ (ns n))) (integrable_const _)]
        rw [integral_const, smul_eq_mul]
        simp
      simpa [h_eq'] using h_tend''
    have h_liminf_hk :
        Filter.liminf (fun n => ∫ x, hk n x ∂μ) atTop = L + 1 / Real.exp 1 := by
      simpa using (Filter.Tendsto.liminf_eq h_lim_tend')
    have h_phi : ∫ x, phi (q x) ∂μ = ∫ x, h x ∂μ - 1 / Real.exp 1 := by
      have h_eq_fun : (fun x => phi (q x)) = fun x => h x - 1 / Real.exp 1 := by
        funext x
        simp [h, phi, add_comm]
      have h_int_h : Integrable h μ := by
        have h_cont : Continuous h := by
          have hq_cont : Continuous q := hf_diff.continuous.pow 2
          exact (phi_continuous.comp hq_cont).add continuous_const
        have h_asm : AEStronglyMeasurable h μ := h_cont.aestronglyMeasurable
        have h_lintegral_le : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal (L + 1 / Real.exp 1) := by
          calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ
              = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (hk n x)) atTop ∂μ := by
                refine lintegral_congr_ae ?_
                filter_upwards [h_liminf_eq] with x hx
                exact hx.symm
            _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (hk n x) ∂μ) atTop :=
                lintegral_liminf_le h_meas
            _ = Filter.liminf (fun n => ENNReal.ofReal (∫ x, hk n x ∂μ)) atTop := by
                refine Filter.liminf_congr ?_
                filter_upwards with n
                have hk_int : Integrable (hk n) μ := by
                  have hqk_cont : Continuous (g (φ (ns n))) := (hg_smooth (φ (ns n))).continuous
                  exact integrable_phi_sq_add_const (μ := μ) hqk_cont (hg_supp (φ (ns n)))
                exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hk_int (hk_nonneg n)).symm
            _ = ENNReal.ofReal (L + 1 / Real.exp 1) := by
                exact ENNReal.tendsto_ofReal h_lim_tend' |>.liminf_eq
        have h_lhs_ne : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_lintegral_le
        exact lintegral_ofReal_ne_top_iff_integrable h_asm h_nonneg |>.mp h_lhs_ne
      rw [h_eq_fun, integral_sub h_int_h (integrable_const _), integral_const, smul_eq_mul]
      simp
    linarith
  have h_b_tend :
      Tendsto (fun k =>
        (∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ))
        atTop (nhds ((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ))) := h_mlog_tend
  have h_b_liminf :
      Filter.liminf (fun k =>
        -((∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ))) atTop =
        -((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ)) := by
    have h_tend := h_b_tend.neg
    simpa using (Filter.Tendsto.liminf_eq h_tend)
  have h_entropy_liminf :
      LogSobolev.entropy μ q ≤ Filter.liminf (fun k => LogSobolev.entropy μ (qk k)) atTop := by
    have h_lim :
        Filter.liminf (fun k => a k) atTop +
            Filter.liminf (fun k =>
              -((∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ))) atTop ≤
          Filter.liminf (fun k =>
            a k - (∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ)) atTop := by
      have h_bdd_above : IsBoundedUnder (· ≤ ·) atTop a := h_a_bdd_above
      have h_bdd_below : IsBoundedUnder (· ≥ ·) atTop a := h_a_bdd_below
      have h_bdd_below' :
          IsBoundedUnder (· ≥ ·) atTop
            (fun k =>
              -((∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ))) := by
        let B' := -((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ) + 1)
        refine isBoundedUnder_of_eventually_ge (a := B') ?_
        filter_upwards [h_mlog_bound] with k hk
        linarith
      have h_cobdd :
          IsCoboundedUnder (· ≥ ·) atTop
            (fun k =>
              -((∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ))) := by
        have h_bdd_le : IsBoundedUnder (· ≤ ·) atTop
            (fun k =>
              -((∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ))) := by
          let C := -(((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ)) - 1)
          refine isBoundedUnder_of_eventually_le (a := C) ?_
          have h_event := (tendsto_order.1 h_b_tend).1
            (((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ)) - 1) (by linarith)
          filter_upwards [h_event] with k hk
          simp only [C]
          linarith
        exact h_bdd_le.isCoboundedUnder_ge
      have h := le_liminf_add (f := atTop)
        (u := a)
        (v := fun k => -((∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ)))
        h_bdd_below h_bdd_above h_bdd_below' h_cobdd
      have ha : (fun k => a k) = a := rfl
      have h_add :
          (a + fun k => -((∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ))) =
            fun k => a k + -((∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ)) := by
        funext k
        rfl
      simpa [ha, h_add, sub_eq_add_neg] using h
    have h_phi :
        LogSobolev.entropy μ q =
          ∫ x, phi (q x) ∂μ -
            (∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ) := by
      simp [LogSobolev.entropy, phi, q]
    have h_entropy_lim :
        Filter.liminf (fun k => LogSobolev.entropy μ (qk k)) atTop =
          Filter.liminf (fun k =>
            a k - (∫ x, qk k x ∂μ) * Real.log (∫ x, qk k x ∂μ)) atTop := by
      rfl
    linarith [h_phi, h_phi_liminf, h_lim, h_b_liminf]
  have h_entropy_liminf_bound :
      Filter.liminf (fun k => LogSobolev.entropy μ (qk k)) atTop ≤
        2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂μ := by
    have h_le :
        Filter.liminf (fun k => LogSobolev.entropy μ (qk k)) atTop ≤
          Filter.liminf (fun k => 2 * ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ) atTop := by
      refine liminf_le_liminf (h := Filter.Eventually.of_forall h_entropy_le) ?_ ?_
      · have h_bdd : IsBoundedUnder (· ≥ ·) atTop (fun k => LogSobolev.entropy μ (qk k)) := by
          let B := -(1 / Real.exp 1) - ((∫ x, q x ∂μ) * Real.log (∫ x, q x ∂μ) + 1)
          refine isBoundedUnder_of_eventually_ge (a := B) ?_
          filter_upwards [h_mlog_bound] with k hk_mlog
          have hk_a := h_a_lower k
          simp only [LogSobolev.entropy, phi, a] at hk_a ⊢
          linarith
        exact h_bdd
      · have h_bdd : IsCoboundedUnder (· ≥ ·) atTop
          (fun k => 2 * ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ) := by
          have h_bdd_le : IsBoundedUnder (· ≤ ·) atTop
              (fun k => 2 * ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ) := by
            let D := 2 * (∫ x, ‖fderiv ℝ f x‖^2 ∂μ + 1)
            refine isBoundedUnder_of_eventually_le (a := D) ?_
            filter_upwards [h_grad_bound] with k hk
            nlinarith
          exact h_bdd_le.isCoboundedUnder_ge
        exact h_bdd
    have h_lim :
        Filter.liminf (fun k => 2 * ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ) atTop =
          2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂μ := by
      have h_tend := h_grad_int_tend.const_mul (2 : ℝ)
      simpa using (Filter.Tendsto.liminf_eq h_tend)
    simpa [h_lim] using h_le
  have h_final :
      LogSobolev.entropy μ q ≤ 2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂μ :=
    le_trans h_entropy_liminf h_entropy_liminf_bound
  simpa [GaussianPoincare.stdGaussianMeasure, GaussianPoincare.stdGaussian, μ, q] using h_final
end GaussianSobolevReal
