-- Prove2me | Definitions.hex_60.hex_82.Def_Development_EtaleCohomology_KummerTheory_DictZeroPf
-- name    : Development_EtaleCohomology_KummerTheory_DictZeroPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:48.783259+00:00
-- url     : https://prove2.me/theorems/6082288b-8326-53af-808f-d675609fceb2
-- title:
--   Dict Zero Pf
-- statement:
--   Definitions and structural lemmas for Dict Zero Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictZeroPf.lean

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.KummerTheory.DZ
end LateralTheory.KummerTheory.DZ


