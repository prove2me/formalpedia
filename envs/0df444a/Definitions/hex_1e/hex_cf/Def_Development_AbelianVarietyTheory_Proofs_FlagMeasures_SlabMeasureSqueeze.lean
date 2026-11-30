-- Prove2me | Definitions.hex_1e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SlabMeasureSqueeze
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SlabMeasureSqueeze
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T02:36:59.119457+00:00
-- url     : https://prove2.me/theorems/1ecf5123-e6e2-53b4-bee7-2646b5f1c63f
-- title:
--   Slab Measure Squeeze
-- statement:
--   Definitions and structural lemmas for Slab Measure Squeeze, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SlabMeasureSqueeze.lean

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_10.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaNearOneCompactNearLeviIntersectionStatement
import Definitions.hex_69.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNearestPointCosetOrthogonalLieAlgebraStatement
import Definitions.hex_bc.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSlabSqueezedBetweenBallsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
namespace GlobalTheory.IwConst
end GlobalTheory.IwConst


