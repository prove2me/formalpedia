-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.height_eq_one_of_mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:34:01.686132+00:00
-- url     : https://prove2.me/submissions/cd5a79e2-d37e-474b-9193-923d727d8741

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Theorems.hex_de.hex_f8.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_infAt_eq_one_of_mem_maxCompact
import Theorems.hex_32.hex_78.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_finAt_eq_one_of_mem_maxCompact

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
theorem _root_.solution {k : AdelicGLn.AdelicGL K n} (hk : k ∈ maxCompact) :
    height k = 1 := by
  unfold height
  rw [Finset.prod_eq_one fun w _ => by
    rw [locHeight_infAt_eq_one_of_mem_maxCompact hk w, one_pow], one_mul]
  exact finprod_eq_one_of_forall_eq_one (locHeight_finAt_eq_one_of_mem_maxCompact hk)
end GroundTheory.Automorphic.AutomorphicForm
