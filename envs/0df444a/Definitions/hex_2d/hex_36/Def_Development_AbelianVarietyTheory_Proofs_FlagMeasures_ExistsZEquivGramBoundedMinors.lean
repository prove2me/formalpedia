-- Prove2me | Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinors
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinors
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:47:17.425168+00:00
-- url     : https://prove2.me/theorems/2d364817-8374-587b-9927-586d327d8af5
-- title:
--   Exists ZEquiv Gram Bounded Minors
-- statement:
--   Definitions and structural lemmas for Exists ZEquiv Gram Bounded Minors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsZEquivGramBoundedMinors.lean

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
namespace GlobalTheory.ReducedGram
end GlobalTheory.ReducedGram


