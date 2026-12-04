-- Prove2me | Definitions.hex_ab.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionSqMultiplierAlongIsometryMove
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionSqMultiplierAlongIsometryMove
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:17:07.763238+00:00
-- url     : https://prove2.me/theorems/abf19710-524c-50f3-a12c-14bf9ba9f230
-- title:
--   Theta Section Sq Multiplier Along Isometry Move
-- statement:
--   Definitions and structural lemmas for Theta Section Sq Multiplier Along Isometry Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSectionSqMultiplierAlongIsometryMove.lean

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceW0PowFourEven
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_b6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaPointsChangeLevelIsometryLinearMap
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RatioSqEqDetJAut
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_61.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSecGeneratorFibre
import Definitions.hex_df.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaSqTransformLevelEight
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
noncomputable section
namespace GlobalTheory.GeoLevel
end GlobalTheory.GeoLevel


