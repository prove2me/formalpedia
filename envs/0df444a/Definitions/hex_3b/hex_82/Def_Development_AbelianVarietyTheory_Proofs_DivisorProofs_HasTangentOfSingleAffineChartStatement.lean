-- Prove2me | Definitions.hex_3b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTangentOfSingleAffineChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTangentOfSingleAffineChartStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:27:45.884978+00:00
-- url     : https://prove2.me/theorems/3b82b29a-8004-555d-ac3b-305d6ffc3a4b
-- title:
--   Has Tangent Of Single Affine Chart Statement
-- statement:
--   Definitions and structural lemmas for Has Tangent Of Single Affine Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTangentOfSingleAffineChartStatement.lean

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTangentOfSingleAffineChart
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


