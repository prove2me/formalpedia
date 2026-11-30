-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypic_component_le_lower_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:15:38.272002+00:00
-- url     : https://prove2.me/submissions/72980b95-6a30-4bcd-86f6-4bdc43abdf26

import Definitions.hex_d2.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrCCommApply
import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights
import Theorems.hex_2a.hex_f4.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_WS_mono
import Theorems.hex_4e.hex_42.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_WS_of_mem
import Theorems.hex_10.hex_f0.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_Low_sub
import Theorems.hex_9c.hex_7c.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_isoIn_le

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (hR : SatisfiesGLRelations E) (Wx : Submodule K V) (lam : Fin n → ℤ) :
    isotypicPartIn E Wx lam ≤ cr_WS E (weightsBelow lam) := by
  refine (cr_isoIn_le E hR Wx lam).trans (sup_le ?_ (cr_WS_mono E (cr_Low_sub lam)))
  refine inf_le_right.trans (cr_WS_of_mem E ?_)
  show lam - lam ∈ cr_Pos n
  rw [sub_self]; exact zero_mem _
end Formalism.MainNotions.G.GLWeightTheory
