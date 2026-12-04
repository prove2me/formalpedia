-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.isLeftInvariant_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:38:06.238916+00:00
-- url     : https://prove2.me/submissions/c897858a-0dfc-435e-8c82-94d52e796798

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Theorems.hex_62.hex_20.Thm_GroundTheory_Automorphic_MultiplicityOne_retract_mul_left
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL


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
theorem _root_.solution {ϕ : normOneGL K n → ℂ}
    (hϕ : ∀ γ ∈ Γ₁, ∀ x, ϕ (γ * x) = ϕ x) : IsLeftInvariant (lift ϕ) := by
  intro γ g
  have hγ1 : AdelicGLn.diagonal K n γ ∈ normOneGL K n := rationalGL_le_normOneGL ⟨γ, rfl⟩
  set γ₁ : normOneGL K n := ⟨AdelicGLn.diagonal K n γ, hγ1⟩
  have hγΓ : γ₁ ∈ Γ₁ := ⟨γ, rfl⟩
  show ϕ (retract ((γ₁ : AdelicGLn.AdelicGL K n) * g)) = ϕ (retract g)
  rw [retract_mul_left, hϕ γ₁ hγΓ]
end GroundTheory.Automorphic.MultiplicityOne
