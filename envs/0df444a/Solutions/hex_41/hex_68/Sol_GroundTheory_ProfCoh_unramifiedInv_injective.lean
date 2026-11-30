-- Prove2me | solution 1 for GroundTheory.ProfCoh.unramifiedInv_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:06:42.562164+00:00
-- url     : https://prove2.me/submissions/60bef823-5d26-46cf-ae1b-38a4b5c782e9

import Mathlib
import Definitions.hex_45.hex_58.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_IntegerUnitsToUnitsHomApply
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
import Theorems.hex_04.hex_b6.Thm_GroundTheory_ProfCoh_evalCharQZ_injective
import Theorems.hex_12.hex_82.Thm_GroundTheory_ProfCoh_h2Valuation_injective
import Theorems.hex_60.hex_93.Thm_GroundTheory_ProfCoh_forall_mem_zpowers_frob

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
open CategoryTheory Limits GroundTheory.LocalField ValuativeRel
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsUnramified K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Injective (unramifiedInv K L) :=
  (evalCharQZ_injective (forall_mem_zpowers_frob K L)).comp
  ((GroundTheory.GroupCoh.h2IntAddEquiv _).injective.comp (h2Valuation_injective K L))
end GroundTheory.ProfCoh
