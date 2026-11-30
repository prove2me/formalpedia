-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_along_5097d6253b5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:59.325736+00:00
-- url     : https://prove2.me/submissions/653ee89c-27c5-4bb3-a568-35ab538716bd

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_a0.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviHolPerturb
import Theorems.hex_fd.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_line_b8369740d688
import Theorems.hex_dd.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_line_26d2c3af0ec4
import Theorems.hex_0c.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_contDiffAt_line_889284d68df2
import Theorems.hex_71.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_line_key_691011198a7a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
theorem _root_.solution {ξ : (J → ℂ) → ℝ} {a φ : (J → ℂ) → ℂ} {z : J → ℂ} (hξ : ContDiffAt ℝ 2 ξ z)
    (ha : AnalyticAt ℂ a z) (hφ : AnalyticAt ℂ φ z) (hφ0 : φ z = 0)
    (hu : ContDiffAt ℝ 2 (fun x => ξ x * (‖a x + φ x‖ ^ 2 - ‖a x‖ ^ 2)) z) (v : J → ℂ)
    (hv : fderiv ℂ φ z v = 0) :
    fderiv ℝ (fun x => ξ x * (‖a x + φ x‖ ^ 2 - ‖a x‖ ^ 2)) z v = 0 ∧
      fderiv ℝ (fderiv ℝ fun x => ξ x * (‖a x + φ x‖ ^ 2 - ‖a x‖ ^ 2)) z v v =
        2 * ξ z * inner ℝ (a z) (fderiv ℝ (fderiv ℝ φ) z v v) := by
  have haR : ContDiffAt ℝ 2 a z := ha.restrictScalars.contDiffAt
  have hφR : ContDiffAt ℝ 2 φ z := hφ.restrictScalars.contDiffAt
  have hz0 : z + (0 : ℝ) • v = z := by rw [zero_smul, add_zero]
  have h0 : (fun t : ℝ => φ (z + t • v)) 0 = 0 := by simp [hφ0]
  have h1 : deriv (fun t : ℝ => φ (z + t • v)) 0 = 0 := by
    rw [deriv_line (hφR.differentiableAt (by norm_num)) v,
      hφ.differentiableAt.fderiv_restrictScalars ℝ]
    simpa using hv
  obtain ⟨k1, k2⟩ := line_key (X := fun t => ξ (z + t • v)) (A := fun t => a (z + t • v))
    (Φ := fun t => φ (z + t • v)) (contDiffAt_line hξ v) (contDiffAt_line haR v)
    (contDiffAt_line hφR v) h0 h1
  refine ⟨?_, ?_⟩
  · rw [← deriv_line (hu.differentiableAt (by norm_num)) v]
    exact k1
  · rw [← deriv_deriv_line hu v, ← deriv_deriv_line hφR v]
    rw [show ξ z = ξ (z + (0 : ℝ) • v) by rw [hz0], show a z = a (z + (0 : ℝ) • v) by rw [hz0]]
    exact k2
end GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
