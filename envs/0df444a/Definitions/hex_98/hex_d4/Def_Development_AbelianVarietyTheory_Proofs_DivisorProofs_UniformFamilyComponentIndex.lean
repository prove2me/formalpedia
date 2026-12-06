-- Prove2me | Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyComponentIndex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyComponentIndex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T22:37:16.383094+00:00
-- url     : https://prove2.me/theorems/98d49841-1b73-52f6-98e6-a9b684974eff
-- title:
--   Uniform Family Component Index
-- statement:
--   Definitions and structural lemmas for Uniform Family Component Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformFamilyComponentIndex.lean

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCoordinatesFrameRationalIsometry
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


