-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.exists_mem_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:33:59.619833+00:00
-- url     : https://prove2.me/submissions/52643354-40ba-4a63-b0ce-40cf3e812fcf

import Mathlib
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Theorems.hex_16.hex_38.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_carrier_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
theorem _root_.solution (π : CuspidalAutomorphicRepresentation K n) : ∃ φ ∈ π.carrier, φ ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot π.carrier_ne_bot
end GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
