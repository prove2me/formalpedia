-- Prove2me | Definitions.hex_68.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallySmoothStalkUnitSmoothGroupSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallySmoothStalkUnitSmoothGroupSchemeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:32.566923+00:00
-- url     : https://prove2.me/theorems/68c663f8-a198-5951-91d7-f38ec47a4fa1
-- title:
--   Formally Smooth Stalk Unit Smooth Group Scheme Statement
-- statement:
--   Definitions and structural lemmas for Formally Smooth Stalk Unit Smooth Group Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallySmoothStalkUnitSmoothGroupSchemeStatement.lean

import Mathlib
import Definitions.hex_1e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallySmoothStalkUnitSmoothGroupScheme
import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc


