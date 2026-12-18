-- Prove2me | Definitions.hex_cc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealEqSpanMonomialOfOrdersAlongCompleteDVRStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealEqSpanMonomialOfOrdersAlongCompleteDVRStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:36:44.323718+00:00
-- url     : https://prove2.me/theorems/ccbcd3c7-c63c-51f8-9699-48a79d8284f6
-- title:
--   Ideal Eq Span Monomial Of Orders Along Complete DVRStatement
-- statement:
--   Definitions and structural lemmas for Ideal Eq Span Monomial Of Orders Along Complete DVRStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealEqSpanMonomialOfOrdersAlongCompleteDVRStatement.lean

import Mathlib
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealEqSpanMonomialOfOrdersAlongCompleteDVR
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_USt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


