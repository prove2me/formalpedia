-- Prove2me | solution 1 for GroundTheory.Global.Modulus.congruenceSubgroup_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:12.796265+00:00
-- url     : https://prove2.me/submissions/ab49a137-e937-404f-874f-0242f4dd40e0

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Theorems.hex_6d.hex_9d.Thm_GroundTheory_Global_Modulus_congruenceSubgroup_eq_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
namespace GroundTheory.Global.Modulus
theorem _root_.solution : (one : Modulus K).congruenceSubgroup = standardOpenSubgroup K := by
  rw [congruenceSubgroup_eq_inf, idelesOneMod_one, top_inf_eq]
end GroundTheory.Global.Modulus
