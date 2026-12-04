-- Prove2me | Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddEquivOfCard
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddEquivOfCard
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:31:41.655789+00:00
-- url     : https://prove2.me/theorems/22ed3c87-04a2-5d87-81fc-a9800b895b90
-- title:
--   Exists Add Equiv Of Card
-- statement:
--   Definitions and structural lemmas for Exists Add Equiv Of Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAddEquivOfCard.lean

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_22.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
namespace GlobalTheory.RowLev
end GlobalTheory.RowLev


