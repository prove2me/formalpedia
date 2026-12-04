-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.lintegral_eq_setLIntegral_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:14.377457+00:00
-- url     : https://prove2.me/submissions/29581511-9572-4a60-a8d2-d180e5e9144b

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
import Theorems.hex_ba.hex_95.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_eq_lintegral_automorphize
import Theorems.hex_c7.hex_76.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_quotientMeasure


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
theorem _root_.solution {h : normOneGL K n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂μ = ∫⁻ y in fundamentalDomain (rationalGLOne K n),
      ∑' γ : GL (Fin n) K, h (ratElt γ * y) ∂μ := by
  rw [lintegral_eq_lintegral_automorphize (Γ := rationalGLOne K n) μ hh.aemeasurable,
    lintegral_quotientMeasure]
  refine lintegral_congr fun y => ?_
  change ∑' γ : rationalGLOne K n, h (γ • y) = _
  rw [← (ratEquiv (K := K) (n := n)).tsum_eq]
  rfl
end GroundTheory.Automorphic.GJGlobal
