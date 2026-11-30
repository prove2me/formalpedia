-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.one_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:34:50.687169+00:00
-- url     : https://prove2.me/submissions/d46f1374-cf4f-4583-bf8d-8a8bcadffdc8

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Theorems.hex_53.hex_fd.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_finprod_locHeight
import Theorems.hex_6b.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_prod_locHeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) : 1 ≤ height g :=
  one_le_mul_of_one_le_of_one_le (one_le_prod_locHeight g) (one_le_finprod_locHeight g)
end GroundTheory.Automorphic.AutomorphicForm
