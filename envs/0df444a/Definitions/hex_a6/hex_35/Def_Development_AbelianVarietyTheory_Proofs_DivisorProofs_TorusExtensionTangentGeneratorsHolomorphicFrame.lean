-- Prove2me | Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTangentGeneratorsHolomorphicFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTangentGeneratorsHolomorphicFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T05:06:00.819103+00:00
-- url     : https://prove2.me/theorems/a63553d6-00cf-53b3-8d50-bb8c2c2dd7f2
-- title:
--   Torus Extension Tangent Generators Holomorphic Frame
-- statement:
--   Definitions and structural lemmas for Torus Extension Tangent Generators Holomorphic Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTangentGeneratorsHolomorphicFrame.lean

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_42.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionCharacterValueConstantTermOneStatement
import Definitions.hex_7e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionDualCharValuesMulCubeStatement
import Definitions.hex_6c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValueComplexPointsEqFrameAlternatingProductStatement
import Definitions.hex_f4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValueEqFirstJetAlternatingProductStatement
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
noncomputable section
namespace GlobalTheory.MBLow.Cl.JetGen
end GlobalTheory.MBLow.Cl.JetGen
end


