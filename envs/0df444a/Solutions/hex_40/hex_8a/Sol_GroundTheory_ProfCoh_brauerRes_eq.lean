-- Prove2me | solution 1 for GroundTheory.ProfCoh.brauerRes_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:50:55.016832+00:00
-- url     : https://prove2.me/submissions/8254eede-0635-4c21-aa8b-6c157f311c2c

import Mathlib
import Definitions.hex_03.hex_c4.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantSplit
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction
import Definitions.hex_1c.hex_52.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantRes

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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F F' Ω : Type) [Field F] [Field F'] [Field Ω] [Algebra F F'] [Algebra F' Ω] [Algebra F Ω]
  [IsScalarTower F F' Ω]
variable [IsGalois F Ω] [IsGalois F' Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution : brauerRes F F' Ω = cohomologyMapAlong (AlgEquiv.restrictScalarsHom F)
    (continuous_restrictScalarsHom_of_tower F F' Ω) (galUnitsResScalars F F' Ω) 2 :=
  rfl
end GroundTheory.ProfCoh
