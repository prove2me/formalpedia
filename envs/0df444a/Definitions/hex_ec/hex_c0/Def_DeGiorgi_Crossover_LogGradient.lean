-- Prove2me | Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
-- name    : DeGiorgi_Crossover_LogGradient
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:25:55.727638+00:00
-- url     : https://prove2.me/theorems/ecc055e1-c221-523c-bfba-42c73e17a11e
-- title:
--   Log Gradient
-- statement:
--   Definitions and structural lemmas for Log Gradient, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LogGradient.lean

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_7b.hex_76.Thm_DeGiorgi_sobolev_chain_rule
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
noncomputable def recipApprox (ε : ℝ) : ℝ → ℝ :=
  fun t => 1 / Real.sqrt (t ^ 2 + ε ^ 2) - 1 / ε
lemma exists_smooth_logApprox {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ψ : ℝ → ℝ),
      Ψ 0 = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
      (∃ M, ∀ t, |deriv Ψ t| ≤ M) ∧
      (∀ t, 0 ≤ t → Ψ t = -Real.log (t + ε) + Real.log ε) ∧
      (∀ t, 0 < t → deriv Ψ t = -(1 / (t + ε))) := by
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (1 + (2 / ε) * t)
  let g : ℝ → ℝ := fun t => -Real.log (t + ε) + Real.log ε
  let h : ℝ → ℝ := fun t => -(t / ε)
  let Ψ : ℝ → ℝ := fun t => χ t * g t + (1 - χ t) * h t
  have hχ_one : ∀ t, 0 ≤ t → χ t = 1 := by
    intro t ht
    simp only [χ]
    apply Real.smoothTransition.one_of_one_le
    have : 0 ≤ (2 / ε) * t := mul_nonneg (by positivity) ht
    linarith
  have hχ_zero : ∀ t, t ≤ -ε / 2 → χ t = 0 := by
    intro t ht
    simp only [χ]
    apply Real.smoothTransition.zero_of_nonpos
    have hmul : (2 / ε) * t ≤ (2 / ε) * (-ε / 2) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have hval : (2 / ε) * (-ε / 2) = -1 := by
      field_simp [hε.ne']
    have : (2 / ε) * t ≤ -1 := by
      simpa [hval] using hmul
    linarith
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 + (2 / ε) * t) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact Real.smoothTransition.contDiff.comp hlin
  have hΨ0 : Ψ 0 = 0 := by
    simp [Ψ, g, h, hχ_one 0 le_rfl]
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < -ε / 2
    · have harg_cont : ContinuousAt (fun s : ℝ => 1 + (2 / ε) * s) t :=
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have harg_neg : (1 + (2 / ε) * t) < 0 := by
        have hmul : (2 / ε) * t < (2 / ε) * (-ε / 2) :=
          mul_lt_mul_of_pos_left ht (by positivity)
        have hval : (2 / ε) * (-ε / 2) = -1 := by
          field_simp [hε.ne']
        have : (2 / ε) * t < -1 := by
          simpa [hval] using hmul
        linarith
      have hev : Ψ =ᶠ[nhds t] h := by
        filter_upwards [harg_cont.eventually (Iio_mem_nhds harg_neg)] with s hs
        have hχs : χ s = 0 := by
          simp only [χ]
          exact Real.smoothTransition.zero_of_nonpos hs.le
        simp [Ψ, h, hχs]
      have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
        simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          ((contDiff_const.mul contDiff_id) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (-(1 / ε : ℝ)) * t))
      have hconst : ContDiffAt ℝ (⊤ : ℕ∞) h t := hh_smooth.contDiffAt
      exact hconst.congr_of_eventuallyEq hev
    · have ht_ge : -ε / 2 ≤ t := le_of_not_gt ht
      have htε_pos : 0 < t + ε := by
        linarith
      have hg_at : ContDiffAt ℝ (⊤ : ℕ∞) g t := by
        have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => s + ε) t := by
          simpa using
            (contDiffAt_id.add contDiffAt_const :
              ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => s + ε) t)
        have hlog0 : ContDiffAt ℝ (⊤ : ℕ∞) Real.log (t + ε) :=
          (Real.contDiffAt_log).2 (by simpa using ne_of_gt htε_pos)
        have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.log (s + ε)) t := by
          change ContDiffAt ℝ (⊤ : ℕ∞) (Real.log ∘ fun s : ℝ => s + ε) t
          exact hlog0.comp t harg
        simpa [g] using hlog.neg.add contDiffAt_const
      have hh_at : ContDiffAt ℝ (⊤ : ℕ∞) h t := by
        have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
          simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
            ((contDiff_const.mul contDiff_id) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (-(1 / ε : ℝ)) * t))
        exact hh_smooth.contDiffAt
      exact (hχ_smooth.contDiffAt.mul hg_at).add
        ((contDiff_const.sub hχ_smooth).contDiffAt.mul hh_at)
  have hΨ_deriv : ∀ t, 0 < t → deriv Ψ t = -(1 / (t + ε)) := by
    intro t ht
    have hev : Ψ =ᶠ[nhds t] g := by
      apply Filter.eventuallyEq_iff_exists_mem.mpr
      refine ⟨Set.Ioi 0, Ioi_mem_nhds ht, ?_⟩
      intro s hs
      simp [Ψ, g, hχ_one s (le_of_lt hs), h]
    rw [Filter.EventuallyEq.deriv_eq hev]
    have h1 : HasDerivAt (fun s : ℝ => ε + s) 1 t := by
      have h := (hasDerivAt_const t ε).add (hasDerivAt_id t)
      rwa [zero_add] at h
    have hlog : HasDerivAt (fun s : ℝ => Real.log (ε + s)) ((ε + t)⁻¹) t := by
      simpa [one_div, add_comm] using h1.log (by simpa [add_comm] using ne_of_gt (by linarith : 0 < ε + t))
    have hg : HasDerivAt g (-(1 / (t + ε))) t := by
      have h := hlog.neg.add (hasDerivAt_const t (Real.log ε))
      have hfun : ((-fun s : ℝ => Real.log (ε + s)) + fun _ => Real.log ε) = g := by
        ext s; simp [g, add_comm]
      have hval : -(ε + t)⁻¹ + 0 = -(1 / (t + ε)) := by
        rw [add_zero, one_div, add_comm]
      rwa [hfun, hval] at h
    exact hg.deriv
  have hΨ_bdd : ∃ M, ∀ t, |deriv Ψ t| ≤ M := by
    have hderiv_cont : Continuous (deriv Ψ) := by
      exact hΨ_smooth.continuous_deriv (by simp)
    obtain ⟨Mmid, hMmid⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := deriv Ψ) (s := Set.Icc (-ε / 2) 0) hderiv_cont.continuousOn
    refine ⟨max (1 / ε) Mmid, fun t => ?_⟩
    by_cases hneg : t < -ε / 2
    · have harg_cont : ContinuousAt (fun s : ℝ => 1 + (2 / ε) * s) t :=
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have harg_neg : (1 + (2 / ε) * t) < 0 := by
        have hmul : (2 / ε) * t < (2 / ε) * (-ε / 2) :=
          mul_lt_mul_of_pos_left hneg (by positivity)
        have hval : (2 / ε) * (-ε / 2) = -1 := by
          field_simp [hε.ne']
        have : (2 / ε) * t < -1 := by
          simpa [hval] using hmul
        linarith
      have hev : Ψ =ᶠ[nhds t] h := by
        filter_upwards [harg_cont.eventually (Iio_mem_nhds harg_neg)] with s hs
        have hχs : χ s = 0 := by
          simp only [χ]
          exact Real.smoothTransition.zero_of_nonpos hs.le
        simp [Ψ, h, hχs]
      have hconst : deriv Ψ t = deriv h t := by
        simpa using (Filter.EventuallyEq.deriv_eq hev)
      rw [hconst]
      have hh : deriv h t = -(1 / ε) := by
        have hhd : HasDerivAt h (-(1 / ε)) t := by
          simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
            ((hasDerivAt_id t).const_mul (-(1 / ε : ℝ)))
        exact hhd.deriv
      rw [hh, abs_neg, abs_of_pos (by positivity)]
      exact le_max_left _ _
    · by_cases hpos : 0 < t
      · rw [hΨ_deriv t hpos, abs_neg]
        have hte : 0 < t + ε := by linarith
        have hbound : |1 / (t + ε)| ≤ 1 / ε := by
          rw [abs_of_pos (one_div_pos.mpr hte)]
          exact one_div_le_one_div_of_le hε (by linarith)
        exact le_trans hbound (le_max_left _ _)
      · have ht_mem : t ∈ Set.Icc (-ε / 2) 0 := by
          constructor
          · exact le_of_not_gt hneg
          · exact le_of_not_gt hpos
        have hmid := hMmid t ht_mem
        exact le_trans (by simpa [Real.norm_eq_abs] using hmid) (le_max_right _ _)
  refine ⟨Ψ, hΨ0, hΨ_smooth, hΨ_bdd, ?_, hΨ_deriv⟩
  intro t ht
  simp [Ψ, g, hχ_one t ht]
noncomputable def smoothLogApprox {ε : ℝ} (hε : 0 < ε) : ℝ → ℝ :=
  Classical.choose (exists_smooth_logApprox hε)
lemma smoothLogApprox_zero {ε : ℝ} (hε : 0 < ε) :
    smoothLogApprox hε 0 = 0 :=
  (Classical.choose_spec (exists_smooth_logApprox hε)).1
lemma smoothLogApprox_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothLogApprox hε) :=
  (Classical.choose_spec (exists_smooth_logApprox hε)).2.1
lemma smoothLogApprox_deriv_bdd {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ t, |deriv (smoothLogApprox hε) t| ≤ M :=
  (Classical.choose_spec (exists_smooth_logApprox hε)).2.2.1
noncomputable def comp_smooth_bounded_witness
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    MemW1pWitness 2 (fun x => Φ (u x)) Ω := by
  classical
  let M : ℝ := Classical.choose hΦ'_bdd
  have hM : ∀ t, |deriv Φ t| ≤ M := Classical.choose_spec hΦ'_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hΦ_lip : LipschitzWith ⟨M, hM_nonneg⟩ Φ :=
    lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
      change ‖deriv Φ t‖ ≤ M
      exact (Real.norm_eq_abs _).symm ▸ hM t)
  have hΦ_abs_le : ∀ t, |Φ t| ≤ M * |t| := by
    intro t; have ht := hΦ_lip.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, hΦ0, sub_zero, sub_zero] at ht
    exact ht
  exact
    { memLp := by
        refine MemLp.of_le_mul (g := u) (c := M) hu.memLp ?_ ?_
        · exact hΦ.continuous.comp_aestronglyMeasurable hu.memLp.aestronglyMeasurable
        · exact .of_forall fun x => by
            rw [Real.norm_eq_abs]
            simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_nonneg] using hΦ_abs_le (u x)
      weakGrad := fun x => WithLp.toLp 2 fun i => deriv Φ (u x) * hu.weakGrad x i
      weakGrad_component_memLp := by
        intro i
        refine MemLp.of_le_mul (g := fun x => hu.weakGrad x i) (c := M)
          (hu.weakGrad_component_memLp i) ?_ ?_
        · exact (((hΦ.continuous_deriv (by simp)).comp_aestronglyMeasurable
              hu.memLp.aestronglyMeasurable).mul
              (hu.weakGrad_component_memLp i).aestronglyMeasurable)
        · exact .of_forall fun x => by
            calc ‖deriv Φ (u x) * hu.weakGrad x i‖
                = |deriv Φ (u x)| * ‖hu.weakGrad x i‖ := by rw [norm_mul, Real.norm_eq_abs]
              _ ≤ M * ‖hu.weakGrad x i‖ := by gcongr; exact hM (u x)
      isWeakGrad := by
        intro i
        simpa [HasWeakPartialDeriv, HasWeakPartialDeriv'] using
          sobolev_chain_rule (d := d) hΩ
            (hwd := hu.isWeakGrad i) (hu := hu.memW1p)
            (hg_Lp := hu.weakGrad_component_memLp i)
            (Φ := Φ) hΦ hΦ0 hΦ'_bdd }
noncomputable def regularizedLogFun
    {u : E → ℝ} {ε : ℝ} (hε : 0 < ε) : E → ℝ :=
  fun x => smoothLogApprox hε (u x)
noncomputable def regularizedLogWitness
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ}
    (_hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hw_u : MemW1pWitness 2 u Ω)
    {ε : ℝ} (hε : 0 < ε) :
    MemW1pWitness 2 (regularizedLogFun (u := u) hε) Ω :=
  comp_smooth_bounded_witness hΩ hw_u (smoothLogApprox hε)
    (smoothLogApprox_smooth hε) (smoothLogApprox_zero hε) (smoothLogApprox_deriv_bdd hε)
end DeGiorgi


