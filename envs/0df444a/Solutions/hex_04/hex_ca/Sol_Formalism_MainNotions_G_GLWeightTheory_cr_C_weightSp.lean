-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cr_C_weightSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:21:28.105397+00:00
-- url     : https://prove2.me/submissions/3c234318-ec7e-450d-8e1a-73880d4a3e32

import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
import Definitions.hex_b8.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementB
import Definitions.hex_d2.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrCCommApply
import Theorems.hex_ef.hex_5e.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_C_comm_apply
import Theorems.hex_cb.hex_53.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_mem_weightSp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (hR : SatisfiesGLRelations E) (mu : Fin n → ℤ) (x : V) (hx : x ∈ weightSp E mu) :
    cr_C E x ∈ weightSp E mu := by
  rw [v2rep_mem_weightSp] at hx ⊢
  intro a
  rw [← cr_C_comm_apply E hR, hx a, map_smul]
end Formalism.MainNotions.G.GLWeightTheory
