-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.mem_cuspForms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:16.618812+00:00
-- url     : https://prove2.me/submissions/077c5ab3-264f-40c4-bbb7-40f454df079e

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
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
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
variable (K n r)
variable {K n r}
theorem solution {φ : AdelicGLn.AdelicGL K n → ℂ} :
    φ ∈ cuspForms K n ↔ IsAutomorphicForm φ ∧ IsCuspidal φ := by 
  exact Iff.rfl
