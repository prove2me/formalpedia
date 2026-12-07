-- Prove2me | Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurveStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:46:30.780928+00:00
-- url     : https://prove2.me/theorems/8b080b87-fbc3-5810-b020-50d46d1b6531
-- title:
--   Rational Fibre Projective Curve Statement
-- statement:
--   Definitions and structural lemmas for Rational Fibre Projective Curve Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFibreProjectiveCurveStatement.lean

import Mathlib
import Definitions.hex_0c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurve
import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB


