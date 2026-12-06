-- Prove2me | Definitions.hex_9d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormFrameIndep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormFrameIndep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:11.354232+00:00
-- url     : https://prove2.me/theorems/9d0bdf8e-42de-578b-8c2a-0c3770ae0612
-- title:
--   Angle Form Frame Indep
-- statement:
--   Definitions and structural lemmas for Angle Form Frame Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngleFormFrameIndep.lean

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace GlobalTheory.CurveDens.FrameIndep
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
end GlobalTheory.CurveDens.FrameIndep


