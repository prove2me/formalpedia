-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.rconv_mul_finOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:41:19.303712+00:00
-- url     : https://prove2.me/submissions/9c75b973-288d-491e-8bed-066ecddc89d2

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ}
    {u : AdelicGLn.integralFiniteGL K n} (hf : ∀ x, f (finOne K n u * x) = f x)
    (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (x : normOneGL K n) :
    rconv Γ₁ μ f φ (x * finOne K n u) = rconv Γ₁ μ f φ x := by
  unfold rconv
  congr 1
  funext y
  rw [mul_inv_rev, mul_assoc, ← hf ((finOne K n u)⁻¹ * (x⁻¹ * y)), mul_inv_cancel_left]
end GroundTheory.Automorphic.MultiplicityOne
