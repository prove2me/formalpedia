-- Prove2me | Definitions.hex_76.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGauge
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGauge
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:35:41.584832+00:00
-- url     : https://prove2.me/theorems/7695e535-84e5-5dca-b2e2-52c1b7661f22
-- title:
--   Unitary Exp Lie Ball Comparable Entry Gauge
-- statement:
--   Definitions and structural lemmas for Unitary Exp Lie Ball Comparable Entry Gauge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryExpLieBallComparableEntryGauge.lean

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
namespace GlobalTheory.ExpBallCompare
variable {P Q : ℕ}
end GlobalTheory.ExpBallCompare


