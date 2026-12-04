-- Prove2me | Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:08:34.943104+00:00
-- url     : https://prove2.me/theorems/723ddf47-6382-59f4-b89c-83724e6e7683
-- title:
--   Cabs Gen Eq One Of Norm Pin
-- statement:
--   Definitions and structural lemmas for Cabs Gen Eq One Of Norm Pin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CabsGenEqOneOfNormPin.lean

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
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
open GlobalTheory.UnitFrameGen MeasureTheory
noncomputable section
namespace GlobalTheory.GeoLevel
end GlobalTheory.GeoLevel


