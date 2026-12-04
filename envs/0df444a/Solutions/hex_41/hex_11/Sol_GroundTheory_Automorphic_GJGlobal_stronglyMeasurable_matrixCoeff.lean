-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.stronglyMeasurable_matrixCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:18.979492+00:00
-- url     : https://prove2.me/submissions/7444c0d4-71da-4c1a-9ef7-926c8af595c5

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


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
variable {φ₁ φ₂ Ξ : AdelicGLn.AdelicGL K n → ℂ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    StronglyMeasurable (matrixCoeff μ φ₁ φ₂) := by
  have hc : Continuous (Function.uncurry fun (g : AdelicGLn.AdelicGL K n) (x : normOneGL K n) =>
      φ₁ ((x : AdelicGLn.AdelicGL K n) * g) * conj (φ₂ (x : AdelicGLn.AdelicGL K n))) :=
    (hφ₁.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
      (Complex.continuous_conj.comp (hφ₂.comp (continuous_subtype_val.comp continuous_snd)))
  exact hc.stronglyMeasurable.integral_prod_right
end GroundTheory.Automorphic.GJGlobal
