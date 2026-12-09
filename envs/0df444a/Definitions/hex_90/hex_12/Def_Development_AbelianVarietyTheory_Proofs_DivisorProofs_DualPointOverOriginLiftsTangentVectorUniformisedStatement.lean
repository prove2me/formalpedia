-- Prove2me | Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointOverOriginLiftsTangentVectorUniformisedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointOverOriginLiftsTangentVectorUniformisedStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T18:48:56.691172+00:00
-- url     : https://prove2.me/theorems/90129368-e6a2-58ae-a743-49da20210aca
-- title:
--   Dual Point Over Origin Lifts Tangent Vector Uniformised Statement
-- statement:
--   Definitions and structural lemmas for Dual Point Over Origin Lifts Tangent Vector Uniformised Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPointOverOriginLiftsTangentVectorUniformisedStatement.lean

import Mathlib
import Definitions.hex_5b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointOverOriginLiftsTangentVectorUniformised
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix


