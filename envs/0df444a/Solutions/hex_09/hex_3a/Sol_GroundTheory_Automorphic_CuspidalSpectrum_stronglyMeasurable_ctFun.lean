-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.stronglyMeasurable_ctFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:33.361137+00:00
-- url     : https://prove2.me/submissions/8ed8bb90-ebcf-4c97-b1cb-0f09ffd9a110

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe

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
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (r : ℕ) {F : RightCosetSpace Γ₁ → ℂ} (hF : StronglyMeasurable F) :
    StronglyMeasurable (ctFun K n r F) := by
  have : StronglyMeasurable (uncurry fun (X : UPos n r → 𝔸[K]) (y : normOneGL K n) =>
      F (mk Γ₁ (unipOne K n r X * y))) :=
    hF.comp_measurable ((measurable_mk Γ₁).comp (continuous_unipOne_mul r).measurable)
  exact this.integral_prod_left (μ := (unipMeasure K n r).restrict (unipFundamentalDomain K n r))
end GroundTheory.Automorphic.CuspidalSpectrum
