-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.raising_to_column_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:49:16.697045+00:00
-- url     : https://prove2.me/submissions/e5a6c120-95ed-4ba9-83b3-a8e8e1d0d347

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
import Theorems.hex_2f.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_commutation_relation_apply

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
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) (c i j : Fin n) (hi : i < c) (hj : j < c) (y : V) :
    E i c (E j c y) = E j c (E i c y) := by
  rw [gl_commutation_relation_apply hE i c j c y, if_neg (ne_of_gt hj), if_neg (ne_of_gt hi), add_zero, sub_zero]
end Formalism.MainNotions.G.GLWeightTheory
