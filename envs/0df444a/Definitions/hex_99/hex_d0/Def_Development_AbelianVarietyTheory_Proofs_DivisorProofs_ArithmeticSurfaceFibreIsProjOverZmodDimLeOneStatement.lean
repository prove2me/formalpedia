-- Prove2me | Definitions.hex_99.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSurfaceFibreIsProjOverZmodDimLeOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSurfaceFibreIsProjOverZmodDimLeOneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:17:40.09455+00:00
-- url     : https://prove2.me/theorems/99d03b4a-5c10-5a09-9dfb-82bd0f532873
-- title:
--   Arithmetic Surface Fibre Is Proj Over Zmod Dim Le One Statement
-- statement:
--   Definitions and structural lemmas for Arithmetic Surface Fibre Is Proj Over Zmod Dim Le One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticSurfaceFibreIsProjOverZmodDimLeOneStatement.lean

import Mathlib
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSurfaceFibreIsProjOverZmodDimLeOne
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


