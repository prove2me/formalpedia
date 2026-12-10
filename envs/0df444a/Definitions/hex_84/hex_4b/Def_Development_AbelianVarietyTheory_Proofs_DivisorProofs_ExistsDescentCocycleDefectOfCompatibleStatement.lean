-- Prove2me | Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentCocycleDefectOfCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentCocycleDefectOfCompatibleStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T08:37:10.934888+00:00
-- url     : https://prove2.me/theorems/844b110b-8d3e-57e3-89ee-b0c6ee6f5a14
-- title:
--   Exists Descent Cocycle Defect Of Compatible Statement
-- statement:
--   Definitions and structural lemmas for Exists Descent Cocycle Defect Of Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentCocycleDefectOfCompatibleStatement.lean

import Mathlib
import Definitions.hex_5a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentCocycleDefectOfCompatible
import Mathlib
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZbLeftWhiskerRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


