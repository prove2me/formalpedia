-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_one_trivial_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:06.577428+00:00
-- url     : https://prove2.me/submissions/d7e31a04-9d71-4538-9d89-a4b420ae5c81

import Mathlib
import Definitions.hex_e5.hex_9d.Def_GroundTheory_TateCohomology_TateTheorem
import Definitions.hex_f0.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_IntScalars
import Definitions.hex_c3.hex_80.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_TateThree
import Theorems.hex_af.hex_ac.Thm_GroundTheory_ProfCoh_additive_addMonoidHom_int_eq_zero
import Theorems.hex_b3.hex_23.Thm_GroundTheory_GroupCoh_CohTrivial_of_iso
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits groupCohomology
variable {Γ : Type} [Group Γ] [Fintype Γ]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    IsZero (groupCohomology (Rep.trivial ℤ Γ ℤ) 1) := by
  refine IsZero.of_iso ?_ (H1IsoOfIsTrivial (Rep.trivial ℤ Γ ℤ))
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun f g => ?_⟩
  rw [additive_addMonoidHom_int_eq_zero f, additive_addMonoidHom_int_eq_zero g]
end GroundTheory.ProfCoh
