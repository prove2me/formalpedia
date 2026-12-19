-- Prove2me | solution 2 for GroundTheory.Automorphic.CuspidalSpectrum.eq_integral_of_integrated_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:17:00.059969+00:00
-- url     : https://prove2.me/submissions/73b7625c-1122-4590-b46d-e7a2fe28d654

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_b2.hex_75.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_of_eq
import Theorems.hex_83.hex_27.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_unique
import Theorems.hex_20.hex_3e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isContRep_integrated_archRepT
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {v : CuspL2 μ} {Φ : normOneGL K n → ℂ}
    (hrep : IsContRep μ (toLp μ v) Φ) {C : ℝ} (hb : ∀ y, ‖Φ y‖ ≤ C) {κ : archGroup K n → ℂ}
    (hκt : (isExpLieAlgebra K n).IsTestFunction κ) (hκv : (archRepT μ).integrated ν κ v = v)
    (y : normOneGL K n) : Φ y = ∫ a, κ a * Φ (y * archP K n a) ∂ν :=
  congrFun (hrep.unique ((isContRep_integrated_archRepT μ ν hrep hb hκt.continuous hκt.2).of_eq
    (congrArg (toLp μ) hκv))) y
end GroundTheory.Automorphic.CuspidalSpectrum
