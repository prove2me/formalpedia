-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.uActionKZ_finRepKZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:53:23.483905+00:00
-- url     : https://prove2.me/submissions/9458061b-7560-4f4f-84fd-1869efb6bf59

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure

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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (u : UEnv K n) (h : AdelicGLn.FiniteAdelicGL K n) (φ : smoothKZ K n) :
    uActionKZ K n u (finRepKZ K n h φ) = finRepKZ K n h (uActionKZ K n u φ) := by
  apply Subtype.ext
  have := congrArg Subtype.val (uAction_rtFin u h (toArchSmooth φ))
  exact this
end GroundTheory.Automorphic.AutomorphicForm
