-- Prove2me | solution 1 for GroundTheory.ProfCoh.idelesShortComplex_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:12:58.828421+00:00
-- url     : https://prove2.me/submissions/63bb6b5e-f27b-4a10-a45c-ee7ef7f9d3b5

import Mathlib
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
import Definitions.hex_68.hex_fe.Def_GroundTheory_ProfiniteCohomology_GaloisModules_Discrete
import Definitions.hex_40.hex_3c.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_ClassLimitDefs
import Theorems.hex_3c.hex_da.Thm_GroundTheory_ProfCoh_shortExact_of_injective_of_surjective
import Theorems.hex_98.hex_54.Thm_GroundTheory_ProfCoh_IdeleLimit_diag_injective
import Theorems.hex_af.hex_49.Thm_GroundTheory_ProfCoh_IdeleLimit_mem_range_diag_iff
import Theorems.hex_97.hex_89.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
universe u
open CategoryTheory NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace GroundTheory.ProfCoh
theorem _root_.solution : idelesShortComplex.ShortExact := by
  refine shortExact_of_injective_of_surjective _ (fun x y h =>
    congrArg Additive.ofMul (IdeleLimit.diag_injective (congrArg Additive.toMul h))) (fun z hz => ?_)
    (fun c => ?_)
  · obtain ⟨a, ha⟩ := (IdeleLimit.mem_range_diag_iff (Additive.toMul z)).2
      (congrArg Additive.toMul hz)
    exact ⟨Additive.ofMul a, congrArg Additive.ofMul ha⟩
  · obtain ⟨z, hz⟩ := IdeleLimit.toClassLimit_surjective (Additive.toMul c)
    exact ⟨Additive.ofMul z, congrArg Additive.ofMul hz⟩
end GroundTheory.ProfCoh
