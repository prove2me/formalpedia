-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.self_mem_zkArchSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:13:18.477784+00:00
-- url     : https://prove2.me/submissions/3ac21755-f8da-4f66-95e0-67102d7c7aa8

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_e1.hex_cd.Thm_GroundTheory_Automorphic_AutomorphicForm_self_mem_archKSpan
import Theorems.hex_68.hex_9a.Thm_GroundTheory_Automorphic_AutomorphicForm_uAction_mem_zkArchSpan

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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution : φ ∈ zkArchSpan φ := by
  have := uAction_mem_zkArchSpan φ (z := 1) (Subalgebra.one_mem _) (self_mem_archKSpan φ)
  rwa [map_one, Module.End.one_apply] at this
end GroundTheory.Automorphic.AutomorphicForm
