-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GP.levi_fs_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:44:31.249149+00:00
-- url     : https://prove2.me/submissions/5d53b4f4-44e7-465d-8006-d6bead524e92

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_49.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_FsMetricFinIsSemipositive
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1a.hex_e4.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FderivAffCoordZero
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace PositivityTheory.UnitarySelfGeneration
namespace GP
open ReciprocityTheory.AnForm
private theorem fderiv_fderiv_eq_deriv_deriv_line {κ : Type} [Fintype κ] {φ : (κ → ℂ) → ℝ} {z : κ → ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (v : κ → ℂ) :
    fderiv ℝ (fderiv ℝ φ) z v v = deriv (deriv (fun t : ℝ => φ (z + t • v))) 0 := by
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hlim : Filter.Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
    simpa using (hγ 0).continuousAt.tendsto
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ (z + t • v) := hlim.eventually hd
  have h1 : deriv (fun t : ℝ => φ (z + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ φ (z + t • v) v := by
    filter_upwards [hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  rw [h1.deriv_eq]
  have h2 : HasFDerivAt (fun y => fderiv ℝ φ y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd2.hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (z + t • v) v) (fderiv ℝ (fderiv ℝ φ) z v v) 0 :=
    h2.comp_hasDerivAt_of_eq (0 : ℝ) (hγ 0) (by simp)
  exact h3.deriv.symm
private theorem deriv_deriv_half_log_quadratic_at_zero (N P C : ℝ) (hN : 0 < N) :
    deriv (deriv (fun t : ℝ => Real.log (N + 2 * t * P + t ^ 2 * C) / 2)) 0 =
      (C * N - 2 * P ^ 2) / N ^ 2 := by
  have hN' : N ≠ 0 := hN.ne'
  have hq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => N + 2 * s * P + s ^ 2 * C) (2 * P + 2 * t * C) t := by
    intro t
    have h1 := ((hasDerivAt_id' t).const_mul (2 * P)).const_add N
    have h2 := (hasDerivAt_pow 2 t).mul_const C
    have e : (fun s : ℝ => N + 2 * s * P + s ^ 2 * C) = (fun x => N + 2 * P * x) + (fun y => y ^ 2 * C) := by
      funext s
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact (h1.add h2).congr_deriv (by
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      push_cast
      ring)
  have hq0 : N + 2 * (0 : ℝ) * P + (0 : ℝ) ^ 2 * C ≠ 0 := by simpa using hN'
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), N + 2 * t * P + t ^ 2 * C ≠ 0 :=
    (hq 0).continuousAt.eventually_ne hq0
  have hd : deriv (fun t : ℝ => Real.log (N + 2 * t * P + t ^ 2 * C) / 2) =ᶠ[𝓝 0]
      fun t => (P + C * t) / (N + 2 * t * P + t ^ 2 * C) := by
    filter_upwards [hev] with t ht
    rw [(((hq t).log ht).div_const 2).deriv]
    field_simp <;> ring
  rw [hd.deriv_eq]
  have h4 := (((hasDerivAt_id' (0 : ℝ)).const_mul C).const_add P).div (hq 0) hq0
  rw [show (fun t : ℝ => (P + C * t) / (N + 2 * t * P + t ^ 2 * C)) =
    (fun x => P + C * x) / (fun s => N + 2 * s * P + s ^ 2 * C) from rfl, h4.deriv]
  simp only [mul_zero, zero_mul, add_zero, mul_one, zero_pow two_ne_zero]
  field_simp <;> ring
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end GP
end PositivityTheory.UnitarySelfGeneration
end

set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.GP
open ReciprocityTheory.AnForm
namespace PositivityTheory.UnitarySelfGeneration.GP
theorem _root_.solution {κ : Type} [Fintype κ] {z : κ → ℂ} (hz : z ≠ 0) (w : κ → ℂ)
    (h : levi (fun z => Real.log ((fsMetric κ).ρ z)) z w = 0) : ∃ c : ℂ, w = c • z := by
  have hxne : WithLp.toLp 2 z ≠ 0 := fun h => hz (by simpa using congrArg WithLp.ofLp h)
  have hN : 0 < ‖WithLp.toLp 2 z‖ ^ 2 := pow_pos (norm_pos_iff.2 hxne) 2
  have hρ : ContDiffAt ℝ 2 (fun u : κ → ℂ => (fsMetric κ).ρ u) z := by
    show ContDiffAt ℝ 2 (fun u => ‖WithLp.toLp 2 u‖) z
    exact (contDiffAt_norm ℂ hxne).comp z
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => ℂ)).symm.contDiff.contDiffAt)
  have hφ : ContDiffAt ℝ 2 (fun u => Real.log ((fsMetric κ).ρ u)) z :=
    hρ.log (ne_of_gt ((fsMetric κ).pos z hz))
  have key : ∀ v : κ → ℂ, fderiv ℝ (fderiv ℝ (fun u => Real.log ((fsMetric κ).ρ u))) z v v =
      (‖WithLp.toLp 2 v‖ ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 -
        2 * (inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 v)).re ^ 2) / (‖WithLp.toLp 2 z‖ ^ 2) ^ 2 := by
    intro v
    rw [fderiv_fderiv_eq_deriv_deriv_line hφ v]
    have hF : (fun t : ℝ => Real.log ((fsMetric κ).ρ (z + t • v))) = fun t : ℝ =>
        Real.log (‖WithLp.toLp 2 z‖ ^ 2 + 2 * t * (inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 v)).re +
          t ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) / 2 := by
      funext t
      have e : WithLp.toLp 2 (z + t • v) = WithLp.toLp 2 z + (t : ℂ) • WithLp.toLp 2 v := by
        rw [WithLp.toLp_add, WithLp.toLp_smul, Complex.coe_smul]
      show Real.log ‖WithLp.toLp 2 (z + t • v)‖ = _
      have hsq : ‖WithLp.toLp 2 z + (t : ℂ) • WithLp.toLp 2 v‖ ^ 2 =
          ‖WithLp.toLp 2 z‖ ^ 2 + 2 * t * (inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 v)).re +
            t ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
          norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      rw [e, ← hsq, Real.log_pow]
      push_cast
      ring
    rw [hF, deriv_deriv_half_log_quadratic_at_zero _ _ _ hN]
  have hI : inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 (Complex.I • w)) =
      Complex.I * inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 w) := by
    rw [WithLp.toLp_smul, inner_smul_right]
  have hIn : ‖WithLp.toLp 2 (Complex.I • w)‖ = ‖WithLp.toLp 2 w‖ := by
    rw [WithLp.toLp_smul, norm_smul]
    simp
  unfold levi at h
  rw [key, key, hI, hIn, Complex.I_mul_re, neg_sq] at h
  rw [← add_div, div_div, div_eq_zero_iff] at h
  have hsum : ‖WithLp.toLp 2 w‖ ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 =
      (inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 w)).re ^ 2 +
        (inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 w)).im ^ 2 := by
    rcases h with h | h
    · linarith
    · exfalso
      have : 0 < (‖WithLp.toLp 2 z‖ ^ 2) ^ 2 * 4 := by positivity
      linarith
  have hcs : ‖inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 w)‖ = ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 w‖ := by
    have hsq : ‖inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 w)‖ ^ 2 =
        (‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 w‖) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow]
      linear_combination -hsum
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  by_cases hw : WithLp.toLp 2 w = 0
  · refine ⟨0, ?_⟩
    simpa using congrArg WithLp.ofLp hw
  · obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hxne hw).1 hcs
    refine ⟨r, ?_⟩
    have := congrArg WithLp.ofLp hr
    simpa using this
end PositivityTheory.UnitarySelfGeneration.GP
