-- Prove2me | Definitions.hex_be.hex_7f.Def_Development_EtaleCohomology_TateTwists_FreeExt
-- name    : Development_EtaleCohomology_TateTwists_FreeExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:43.179019+00:00
-- url     : https://prove2.me/theorems/be7f02f7-5b97-5210-b7c1-4df3cb7b5daa
-- title:
--   Free Ext
-- statement:
--   Definitions and structural lemmas for Free Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/FreeExt.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e4.hex_28.Def_Development_EtaleCohomology_TateTwists_AlexanderWhitneyExistence
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations.AwExPf
variable {R : Type} [CommRing R]
end LateralTheory.EtaleFoundations.AwExPf


