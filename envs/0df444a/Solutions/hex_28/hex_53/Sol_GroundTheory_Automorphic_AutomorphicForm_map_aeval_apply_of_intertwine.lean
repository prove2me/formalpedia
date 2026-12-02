-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.map_aeval_apply_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:32.20454+00:00
-- url     : https://prove2.me/submissions/b337b0ba-2497-4d3f-ad85-0d37ebd62f05

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_ae.hex_27.Thm_P2M_UpperTheory_Reformulated_B_Qk13_dc_aeval_intertwine__c1ac79a317c8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : M →ₗ[ℂ] N) {A : Module.End ℂ M} {B : Module.End ℂ N}
    (hAB : ∀ m, f (A m) = B (f m)) (P : Polynomial ℂ) (m : M) :
    f (Polynomial.aeval A P m) = Polynomial.aeval B P (f m) :=
  by apply _root_.P2M_UpperTheory_Reformulated_B_Qk13_dc_aeval_intertwine__c1ac79a317c8 <;> assumption
end GroundTheory.Automorphic.AutomorphicForm
