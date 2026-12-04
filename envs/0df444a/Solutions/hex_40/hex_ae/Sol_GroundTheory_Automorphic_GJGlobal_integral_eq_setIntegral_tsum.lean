-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.integral_eq_setIntegral_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:50.305146+00:00
-- url     : https://prove2.me/submissions/34bb1f89-948c-494b-b936-68390426f38d

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
import Theorems.hex_15.hex_09.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_eq_integral_automorphize
import Theorems.hex_6c.hex_6d.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_quotientMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set ComplexConjugate
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {h : normOneGL K n → ℂ} (hh : Integrable h μ) :
    ∫ y, h y ∂μ = ∫ y in fundamentalDomain (rationalGLOne K n),
      ∑' γ : GL (Fin n) K, h (ratElt γ * y) ∂μ := by
  rw [integral_eq_integral_automorphize (Γ := rationalGLOne K n) μ hh, integral_quotientMeasure]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change ∑' γ : rationalGLOne K n, h (γ • y) = _
  rw [← (ratEquiv (K := K) (n := n)).tsum_eq]
  rfl
end GroundTheory.Automorphic.GJGlobal
