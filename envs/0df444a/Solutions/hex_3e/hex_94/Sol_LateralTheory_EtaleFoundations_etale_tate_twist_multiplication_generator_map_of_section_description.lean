-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tate_twist_multiplication_generator_map_of_section_description
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:05:13.352873+00:00
-- url     : https://prove2.me/submissions/d3e32804-f299-4858-b409-a68ca86a879f

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Definitions.hex_3f.hex_a1.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistMultiplicationGeneratorMapOfSectio
import Theorems.hex_86.hex_9c.Thm_LateralTheory_EtaleFoundations_TwMulGenMap_genMap_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (h : LateralTheory.EtaleFoundations.TwMulGenMap.twSec) :
    LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorCompatibleMapExists :=
  LateralTheory.EtaleFoundations.TwMulGenMap.genMap_of h
end LateralTheory.EtaleFoundations
