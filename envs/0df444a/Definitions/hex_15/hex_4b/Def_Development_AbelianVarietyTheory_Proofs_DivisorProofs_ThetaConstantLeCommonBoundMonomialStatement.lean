-- Prove2me | Definitions.hex_15.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantLeCommonBoundMonomialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantLeCommonBoundMonomialStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:57:45.93279+00:00
-- url     : https://prove2.me/theorems/154b5129-341d-5d7e-836f-888921e25889
-- title:
--   Theta Constant Le Common Bound Monomial Statement
-- statement:
--   Definitions and structural lemmas for Theta Constant Le Common Bound Monomial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantLeCommonBoundMonomialStatement.lean

import Mathlib
import Definitions.hex_fe.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantLeCommonBoundMonomial
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


