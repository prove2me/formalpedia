-- Prove2me | Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCoordinatesFrameRationalIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCoordinatesFrameRationalIsometry
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T19:17:10.341643+00:00
-- url     : https://prove2.me/theorems/440242cc-bfd6-5f2f-83a9-f7d5b6bee509
-- title:
--   Period Coordinates Frame Rational Isometry
-- statement:
--   Definitions and structural lemmas for Period Coordinates Frame Rational Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCoordinatesFrameRationalIsometry.lean

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GeoLevel GlobalTheory.LevelCusp GlobalTheory.FrameUnif
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
namespace GlobalTheory.GeoLevel
end GlobalTheory.GeoLevel


