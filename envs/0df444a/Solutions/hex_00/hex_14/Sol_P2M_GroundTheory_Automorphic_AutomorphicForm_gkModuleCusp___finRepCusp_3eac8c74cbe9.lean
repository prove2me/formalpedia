-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___finRepCusp_3eac8c74cbe9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:43.055104+00:00
-- url     : https://prove2.me/submissions/80b9acda-d901-4f36-9cd0-9645eea357f6

import Mathlib
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Theorems.hex_bf.hex_1f.Thm_GroundTheory_Automorphic_AutomorphicForm_uActionCusp_finRepCusp
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (X : (isExpLieAlgebra K n).lieSubalgebra)
    (h : AdelicGLn.FiniteAdelicGL K n) (φ : cuspForms K n) :
    (gkModuleCusp K n).ρ X (finRepCusp K n h φ) = finRepCusp K n h ((gkModuleCusp K n).ρ X φ) :=
  uActionCusp_finRepCusp _ h φ
end GroundTheory.Automorphic.AutomorphicForm
