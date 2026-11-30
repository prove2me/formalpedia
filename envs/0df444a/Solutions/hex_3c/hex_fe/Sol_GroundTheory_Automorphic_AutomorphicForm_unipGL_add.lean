-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.unipGL_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:21:05.614135+00:00
-- url     : https://prove2.me/submissions/9237ed5e-9f3b-4a81-ba91-41d13a5af8fb

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
variable {n r : ℕ} {R : Type*} [CommRing R]
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (X Y : UPos n r → R) : unipGL (X + Y) = unipGL X * unipGL Y :=
  Units.ext (unipMatrix_mul X Y).symm
end GroundTheory.Automorphic.AutomorphicForm
