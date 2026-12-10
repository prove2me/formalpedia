-- Prove2me | Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogenyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogenyStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T11:19:40.656874+00:00
-- url     : https://prove2.me/theorems/173757b7-6e16-5d3d-b968-cccd3c5d369e
-- title:
--   Exists Descent Datum Additive Line Bundle Isogeny Statement
-- statement:
--   Definitions and structural lemmas for Exists Descent Datum Additive Line Bundle Isogeny Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentDatumAdditiveLineBundleIsogenyStatement.lean

import Mathlib
import Definitions.hex_2f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogeny
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


