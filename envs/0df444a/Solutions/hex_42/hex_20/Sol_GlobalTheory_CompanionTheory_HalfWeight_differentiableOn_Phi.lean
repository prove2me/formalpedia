-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.differentiableOn_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:43.368484+00:00
-- url     : https://prove2.me/submissions/8c1a13a9-2de0-41b9-aad9-f7089daa88d6

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_CompanionTheory_HalfWeight_integrable_maj
import Theorems.hex_2f.hex_a8.Thm_GlobalTheory_CompanionTheory_HalfWeight_maj_anti
import Theorems.hex_cb.hex_db.Thm_GlobalTheory_CompanionTheory_HalfWeight_continuous_ee
import Theorems.hex_8e.hex_b6.Thm_GlobalTheory_CompanionTheory_HalfWeight_continuous_KK
import Theorems.hex_90.hex_d0.Thm_GlobalTheory_CompanionTheory_HalfWeight_differentiable_KK
import Theorems.hex_8a.hex_dd.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_integrand
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_differentiableOn_integral_of_holomorphic_of_locally_dominated
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution (a b ξ : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ => Phi (s / 2 + a) (s / 2 + b) ξ) (HP (1 - a - b)) := by
  have hU : IsOpen (HP (1 - a - b)) := isOpen_lt continuous_const Complex.continuous_re
  refine (GlobalTheory.differentiableOn_integral_of_holomorphic_of_locally_dominated
    (μ := (volume : Measure ℝ))
    (F := fun t s => KK (s / 2 + a) (s / 2 + b) 1 t * ee (-((ξ : ℂ) * t))) hU ?_ ?_ ?_).1
  · intro y _
    exact ((continuous_KK _ _).mul (continuous_ee ξ)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    exact ((differentiable_KK a b t).mul_const _).differentiableOn
  · intro x hx
    have hx' : 1 - a - b < x.re := hx
    refine ⟨{y | (x.re + a + b + 1) / 2 < y.re + a + b}, ?_, maj ((x.re + a + b + 1) / 2),
      integrable_maj (by linarith), Eventually.of_forall fun t y hy => ?_⟩
    · refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
      show (x.re + a + b + 1) / 2 < x.re + a + b
      linarith
    · rw [norm_integrand]
      exact maj_anti (le_of_lt hy) t
end GlobalTheory.CompanionTheory.HalfWeight
