-- Prove2me | Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExistsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:03:33.358146+00:00
-- url     : https://prove2.me/theorems/e79a0bc8-a13a-54b0-837a-3f0d09f58211
-- title:
--   Power Pullback Section Exists Statement
-- statement:
--   Definitions and structural lemmas for Power Pullback Section Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerPullbackSectionExistsStatement.lean

import Mathlib
import Definitions.hex_05.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExists
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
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
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat


