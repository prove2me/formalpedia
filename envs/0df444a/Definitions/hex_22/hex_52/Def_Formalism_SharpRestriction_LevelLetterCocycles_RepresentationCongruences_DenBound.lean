-- Prove2me | Definitions.hex_22.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DenBound
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DenBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:58.837411+00:00
-- url     : https://prove2.me/theorems/22522a6e-e515-41ee-aabd-763a7ab5b6ea
-- title:
--   Den Bound
-- statement:
--   Definitions and structural lemmas for Den Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DenBound.lean

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo


