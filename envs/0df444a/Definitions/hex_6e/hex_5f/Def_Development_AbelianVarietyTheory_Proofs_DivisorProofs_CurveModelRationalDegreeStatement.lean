-- Prove2me | Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveModelRationalDegreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveModelRationalDegreeStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T18:40:36.123329+00:00
-- url     : https://prove2.me/theorems/6e5fc526-7d6b-5ad0-94f0-09f07fcdceb9
-- title:
--   Curve Model Rational Degree Statement
-- statement:
--   Definitions and structural lemmas for Curve Model Rational Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveModelRationalDegreeStatement.lean

import Mathlib
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveModelRationalDegree
import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)


