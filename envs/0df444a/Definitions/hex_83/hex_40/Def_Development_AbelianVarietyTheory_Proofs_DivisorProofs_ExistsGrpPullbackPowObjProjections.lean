-- Prove2me | Definitions.hex_83.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpPullbackPowObjProjections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpPullbackPowObjProjections
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:49:04.977281+00:00
-- url     : https://prove2.me/theorems/8340b70a-51aa-4aae-9679-e61e95fdcddf
-- title:
--   Exists Grp Pullback Pow Obj Projections
-- statement:
--   Definitions and structural lemmas for Exists Grp Pullback Pow Obj Projections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGrpPullbackPowObjProjections.lean

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.ActFin
end GlobalTheory.ActFin


