-- Prove2me | Definitions.hex_cc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClosedPointIsCentreOfPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClosedPointIsCentreOfPlaceStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T12:53:08.473998+00:00
-- url     : https://prove2.me/theorems/cca024a0-31a1-5dc1-8ea3-e71b16fe72a3
-- title:
--   Curve Closed Point Is Centre Of Place Statement
-- statement:
--   Definitions and structural lemmas for Curve Closed Point Is Centre Of Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClosedPointIsCentreOfPlaceStatement.lean

import Mathlib
import Definitions.hex_0c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClosedPointIsCentreOfPlace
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


