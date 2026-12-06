-- Prove2me | Definitions.hex_14.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityInequalityLogOneSubCosSq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityInequalityLogOneSubCosSq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:21:23.174922+00:00
-- url     : https://prove2.me/theorems/14de56a8-9d0a-59e9-9f21-069e1650a44b
-- title:
--   Density Inequality Log One Sub Cos Sq
-- statement:
--   Definitions and structural lemmas for Density Inequality Log One Sub Cos Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityInequalityLogOneSubCosSq.lean

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMeasureDensityExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
namespace GlobalTheory.CurveDens
section Abstract
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
end Abstract
end GlobalTheory.CurveDens


