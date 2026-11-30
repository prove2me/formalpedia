-- Prove2me | Definitions.hex_44.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagPieceHeights
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagPieceHeights
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:58:24.205057+00:00
-- url     : https://prove2.me/theorems/448b23c9-f1c0-53fa-b225-8bfa675d4d53
-- title:
--   Self Dual Hermitian Flag Piece Heights
-- statement:
--   Definitions and structural lemmas for Self Dual Hermitian Flag Piece Heights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualHermitianFlagPieceHeights.lean

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
namespace GlobalTheory.RadCov
end GlobalTheory.RadCov


