-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodH0Class_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:24:30.173283+00:00
-- url     : https://prove2.me/submissions/74061461-af08-485d-8ca0-fb3e3bf3fa90

import Mathlib
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_fa.hex_00.Def_GroundTheory_ProfiniteCohomology_CupProducts_CohomologyMapRightUnitorCupUnitClass
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Theorems.hex_0b.hex_b0.Thm_GroundTheory_ProfCoh_cocycles_ext
import Theorems.hex_ef.hex_99.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b
import Theorems.hex_b9.hex_c9.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
import Theorems.hex_c5.hex_ed.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Surjective (zmodH0Class (H := H) (n := n)) := by
  intro x
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective _ 0 x
  refine ⟨(cochainOf _ (cocycleι _ 0 z) (fun i => i.elim0)).down, ?_⟩
  rw [zmodH0Class, unitClass, cohomologyMap_cohomologyπ]
  congr 1
  apply cocycles_ext
  rw [cochainOf_cocycleι_cyclesMap, cochainOf_cocycleι_unitCocycle]
  funext σ
  have hσ : σ = fun i => i.elim0 := Subsingleton.elim _ _
  rw [hσ]
  exact one_smul _ _
end GroundTheory.ProfCoh
