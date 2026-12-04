-- Prove2me | solution 1 for GroundTheory.Global.Artin.fixedFieldFun_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:46:23.355493+00:00
-- url     : https://prove2.me/submissions/e6b2a155-10e6-4be4-bd2e-9c919ad9d092

import Mathlib
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
omit [IsGalois K L]
namespace GroundTheory.Global.Artin
theorem _root_.solution (H : Subgroup Gal(L/K)) : fixedFieldFun H (1 : H → ℂ) = 1 := rfl
end GroundTheory.Global.Artin
