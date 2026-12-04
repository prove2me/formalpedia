-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.lift_mul_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:54:46.636576+00:00
-- url     : https://prove2.me/submissions/7a1f36c6-2d8a-4627-807d-6c14215740ee

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Theorems.hex_64.hex_04.Thm_GroundTheory_Automorphic_MultiplicityOne_retract_mul_finEmb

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
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {ϕ : normOneGL K n → ℂ} {U : Subgroup (AdelicGLn.integralFiniteGL K n)}
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (hϕ : ∀ u ∈ U, ∀ x, ϕ (x * finOne K n u) = ϕ x) (g : AdelicGLn.AdelicGL K n)
    (v : AdelicGLn.FiniteAdelicGL K n) (hv : v ∈ openSubgroupOf U hU) :
    lift ϕ (g * finEmb K n v) = lift ϕ g := by
  obtain ⟨u, hu, rfl⟩ := hv
  show ϕ (retract (g * finEmb K n (u : AdelicGLn.FiniteAdelicGL K n))) = ϕ (retract g)
  rw [retract_mul_finEmb g u.2]
  exact hϕ u hu _
end GroundTheory.Automorphic.MultiplicityOne
