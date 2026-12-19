-- Prove2me | Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T10:41:38.40201+00:00
-- url     : https://prove2.me/theorems/e8c884a7-225b-5243-90a3-c099e9cc6a25
-- title:
--   Frozen data: ProjectedCoefficientTemplate
-- statement:
--   The exact original required data declarations. Unexported data helpers are private; no capstone is included.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ProjectedCoefficientTemplate.lean; Git blob 1560e433f794d1177afc1756d21e2e744a9bb637; source SHA-256 b2acaf7c47936afc266aff099c70dcc6b09e4b1ef69056646b36a13a6ec97e97; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def skeleton (B : Fin 503 → RatBounds) (thetaQ : ℚ) : List Node := [
  ⟨.input 0, B ⟨0, by decide⟩⟩,
  ⟨.input 1, B ⟨1, by decide⟩⟩,
  ⟨.input 2, B ⟨2, by decide⟩⟩,
  ⟨.rational (3), B ⟨3, by decide⟩⟩,
  ⟨.copy 3, B ⟨4, by decide⟩⟩,
  ⟨.rational (-1), B ⟨5, by decide⟩⟩,
  ⟨.copy 5, B ⟨6, by decide⟩⟩,
  ⟨.rational (1), B ⟨7, by decide⟩⟩,
  ⟨.copy 7, B ⟨8, by decide⟩⟩,
  ⟨.divide 8 0, B ⟨9, by decide⟩⟩,
  ⟨.mul 6 9, B ⟨10, by decide⟩⟩,
  ⟨.realPower 4 10 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨11, by decide⟩⟩,
  ⟨.realPower 1 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨12, by decide⟩⟩,
  ⟨.rational (2), B ⟨13, by decide⟩⟩,
  ⟨.copy 13, B ⟨14, by decide⟩⟩,
  ⟨.add 14 12, B ⟨15, by decide⟩⟩,
  ⟨.rational (-1), B ⟨16, by decide⟩⟩,
  ⟨.copy 16, B ⟨17, by decide⟩⟩,
  ⟨.rational (1), B ⟨18, by decide⟩⟩,
  ⟨.copy 18, B ⟨19, by decide⟩⟩,
  ⟨.divide 19 0, B ⟨20, by decide⟩⟩,
  ⟨.mul 17 20, B ⟨21, by decide⟩⟩,
  ⟨.realPower 15 21 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨22, by decide⟩⟩,
  ⟨.rational (1), B ⟨23, by decide⟩⟩,
  ⟨.copy 23, B ⟨24, by decide⟩⟩,
  ⟨.negate 1, B ⟨25, by decide⟩⟩,
  ⟨.add 24 25, B ⟨26, by decide⟩⟩,
  ⟨.rational (2), B ⟨27, by decide⟩⟩,
  ⟨.copy 27, B ⟨28, by decide⟩⟩,
  ⟨.rational (1), B ⟨29, by decide⟩⟩,
  ⟨.copy 29, B ⟨30, by decide⟩⟩,
  ⟨.divide 30 28, B ⟨31, by decide⟩⟩,
  ⟨.mul 26 31, B ⟨32, by decide⟩⟩,
  ⟨.realPower 32 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨33, by decide⟩⟩,
  ⟨.rational (2), B ⟨34, by decide⟩⟩,
  ⟨.copy 34, B ⟨35, by decide⟩⟩,
  ⟨.mul 35 33, B ⟨36, by decide⟩⟩,
  ⟨.rational (1), B ⟨37, by decide⟩⟩,
  ⟨.copy 37, B ⟨38, by decide⟩⟩,
  ⟨.add 38 36, B ⟨39, by decide⟩⟩,
  ⟨.rational (-1), B ⟨40, by decide⟩⟩,
  ⟨.copy 40, B ⟨41, by decide⟩⟩,
  ⟨.rational (1), B ⟨42, by decide⟩⟩,
  ⟨.copy 42, B ⟨43, by decide⟩⟩,
  ⟨.divide 43 0, B ⟨44, by decide⟩⟩,
  ⟨.mul 41 44, B ⟨45, by decide⟩⟩,
  ⟨.realPower 39 45 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨46, by decide⟩⟩,
  ⟨.mul 1 22, B ⟨47, by decide⟩⟩,
  ⟨.rational (2), B ⟨48, by decide⟩⟩,
  ⟨.copy 48, B ⟨49, by decide⟩⟩,
  ⟨.negate 1, B ⟨50, by decide⟩⟩,
  ⟨.add 49 50, B ⟨51, by decide⟩⟩,
  ⟨.mul 51 22, B ⟨52, by decide⟩⟩,
  ⟨.rational (1), B ⟨53, by decide⟩⟩,
  ⟨.copy 53, B ⟨54, by decide⟩⟩,
  ⟨.divide 54 52, B ⟨55, by decide⟩⟩,
  ⟨.mul 11 55, B ⟨56, by decide⟩⟩,
  ⟨.rational (2), B ⟨57, by decide⟩⟩,
  ⟨.copy 57, B ⟨58, by decide⟩⟩,
  ⟨.mul 58 11, B ⟨59, by decide⟩⟩,
  ⟨.rational (2), B ⟨60, by decide⟩⟩,
  ⟨.copy 60, B ⟨61, by decide⟩⟩,
  ⟨.negate 1, B ⟨62, by decide⟩⟩,
  ⟨.add 61 62, B ⟨63, by decide⟩⟩,
  ⟨.mul 63 46, B ⟨64, by decide⟩⟩,
  ⟨.rational (1), B ⟨65, by decide⟩⟩,
  ⟨.copy 65, B ⟨66, by decide⟩⟩,
  ⟨.divide 66 64, B ⟨67, by decide⟩⟩,
  ⟨.mul 59 67, B ⟨68, by decide⟩⟩,
  ⟨.rational (2), B ⟨69, by decide⟩⟩,
  ⟨.copy 69, B ⟨70, by decide⟩⟩,
  ⟨.mul 70 32, B ⟨71, by decide⟩⟩,
  ⟨.rational (1), B ⟨72, by decide⟩⟩,
  ⟨.copy 72, B ⟨73, by decide⟩⟩,
  ⟨.add 73 71, B ⟨74, by decide⟩⟩,
  ⟨.rational (7 / 10), B ⟨75, by decide⟩⟩,
  ⟨.copy 75, B ⟨76, by decide⟩⟩,
  ⟨.negate 76, B ⟨77, by decide⟩⟩,
  ⟨.add 1 77, B ⟨78, by decide⟩⟩,
  ⟨.rational (1), B ⟨79, by decide⟩⟩,
  ⟨.copy 79, B ⟨80, by decide⟩⟩,
  ⟨.negate 1, B ⟨81, by decide⟩⟩,
  ⟨.add 80 81, B ⟨82, by decide⟩⟩,
  ⟨.rational (1), B ⟨83, by decide⟩⟩,
  ⟨.copy 83, B ⟨84, by decide⟩⟩,
  ⟨.negate 46, B ⟨85, by decide⟩⟩,
  ⟨.add 84 85, B ⟨86, by decide⟩⟩,
  ⟨.rational (1), B ⟨87, by decide⟩⟩,
  ⟨.copy 87, B ⟨88, by decide⟩⟩,
  ⟨.negate 11, B ⟨89, by decide⟩⟩,
  ⟨.add 88 89, B ⟨90, by decide⟩⟩,
  ⟨.rational (1), B ⟨91, by decide⟩⟩,
  ⟨.copy 91, B ⟨92, by decide⟩⟩,
  ⟨.negate 22, B ⟨93, by decide⟩⟩,
  ⟨.add 92 93, B ⟨94, by decide⟩⟩,
  ⟨.rational (1), B ⟨95, by decide⟩⟩,
  ⟨.copy 95, B ⟨96, by decide⟩⟩,
  ⟨.negate 47, B ⟨97, by decide⟩⟩,
  ⟨.add 96 97, B ⟨98, by decide⟩⟩,
  ⟨.rational (2), B ⟨99, by decide⟩⟩,
  ⟨.copy 99, B ⟨100, by decide⟩⟩,
  ⟨.negate 2, B ⟨101, by decide⟩⟩,
  ⟨.add 100 101, B ⟨102, by decide⟩⟩,
  ⟨.rational thetaQ, B ⟨103, by decide⟩⟩,
  ⟨.rational (19 / 50), B ⟨104, by decide⟩⟩,
  ⟨.rational (3), B ⟨105, by decide⟩⟩,
  ⟨.mul 104 105, B ⟨106, by decide⟩⟩,
  ⟨.rational (1), B ⟨107, by decide⟩⟩,
  ⟨.sub 106 107, B ⟨108, by decide⟩⟩,
  ⟨.rational (3), B ⟨109, by decide⟩⟩,
  ⟨.copy 109, B ⟨110, by decide⟩⟩,
  ⟨.mul 110 56, B ⟨111, by decide⟩⟩,
  ⟨.mul 111 47, B ⟨112, by decide⟩⟩,
  ⟨.rational (1), B ⟨113, by decide⟩⟩,
  ⟨.copy 113, B ⟨114, by decide⟩⟩,
  ⟨.negate 114, B ⟨115, by decide⟩⟩,
  ⟨.add 112 115, B ⟨116, by decide⟩⟩,
  ⟨.copy 103, B ⟨117, by decide⟩⟩,
  ⟨.mul 117 116, B ⟨118, by decide⟩⟩,
  ⟨.copy 108, B ⟨119, by decide⟩⟩,
  ⟨.add 119 118, B ⟨120, by decide⟩⟩,
  ⟨.rational (1), B ⟨121, by decide⟩⟩,
  ⟨.copy 103, B ⟨122, by decide⟩⟩,
  ⟨.mul 122 56, B ⟨123, by decide⟩⟩,
  ⟨.copy 104, B ⟨124, by decide⟩⟩,
  ⟨.rational (1), B ⟨125, by decide⟩⟩,
  ⟨.copy 125, B ⟨126, by decide⟩⟩,
  ⟨.divide 126 124, B ⟨127, by decide⟩⟩,
  ⟨.mul 123 127, B ⟨128, by decide⟩⟩,
  ⟨.copy 104, B ⟨129, by decide⟩⟩,
  ⟨.rational (1), B ⟨130, by decide⟩⟩,
  ⟨.copy 130, B ⟨131, by decide⟩⟩,
  ⟨.divide 131 129, B ⟨132, by decide⟩⟩,
  ⟨.mul 102 132, B ⟨133, by decide⟩⟩,
  ⟨.realPower 47 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨134, by decide⟩⟩,
  ⟨.rational (1 / 4), B ⟨135, by decide⟩⟩,
  ⟨.copy 135, B ⟨136, by decide⟩⟩,
  ⟨.negate 136, B ⟨137, by decide⟩⟩,
  ⟨.add 128 137, B ⟨138, by decide⟩⟩,
  ⟨.rational (1), B ⟨139, by decide⟩⟩,
  ⟨.copy 139, B ⟨140, by decide⟩⟩,
  ⟨.negate 128, B ⟨141, by decide⟩⟩,
  ⟨.add 140 141, B ⟨142, by decide⟩⟩,
  ⟨.rational (1), B ⟨143, by decide⟩⟩,
  ⟨.copy 143, B ⟨144, by decide⟩⟩,
  ⟨.negate 144, B ⟨145, by decide⟩⟩,
  ⟨.add 0 145, B ⟨146, by decide⟩⟩,
  ⟨.rational (1), B ⟨147, by decide⟩⟩,
  ⟨.copy 147, B ⟨148, by decide⟩⟩,
  ⟨.negate 128, B ⟨149, by decide⟩⟩,
  ⟨.add 148 149, B ⟨150, by decide⟩⟩,
  ⟨.mul 146 150, B ⟨151, by decide⟩⟩,
  ⟨.rational (2), B ⟨152, by decide⟩⟩,
  ⟨.copy 152, B ⟨153, by decide⟩⟩,
  ⟨.rational (1), B ⟨154, by decide⟩⟩,
  ⟨.copy 154, B ⟨155, by decide⟩⟩,
  ⟨.divide 155 153, B ⟨156, by decide⟩⟩,
  ⟨.mul 151 156, B ⟨157, by decide⟩⟩,
  ⟨.endpoint 128 false, B ⟨158, by decide⟩⟩,
  ⟨.rational (1 / 2), B ⟨159, by decide⟩⟩,
  ⟨.sub 158 159, B ⟨160, by decide⟩⟩,
  ⟨.rational (1), B ⟨161, by decide⟩⟩,
  ⟨.copy 161, B ⟨162, by decide⟩⟩,
  ⟨.negate 162, B ⟨163, by decide⟩⟩,
  ⟨.add 0 163, B ⟨164, by decide⟩⟩,
  ⟨.rational (2), B ⟨165, by decide⟩⟩,
  ⟨.copy 165, B ⟨166, by decide⟩⟩,
  ⟨.negate 166, B ⟨167, by decide⟩⟩,
  ⟨.add 0 167, B ⟨168, by decide⟩⟩,
  ⟨.mul 164 168, B ⟨169, by decide⟩⟩,
  ⟨.rational (2), B ⟨170, by decide⟩⟩,
  ⟨.copy 170, B ⟨171, by decide⟩⟩,
  ⟨.mul 171 128, B ⟨172, by decide⟩⟩,
  ⟨.rational (1), B ⟨173, by decide⟩⟩,
  ⟨.copy 173, B ⟨174, by decide⟩⟩,
  ⟨.negate 174, B ⟨175, by decide⟩⟩,
  ⟨.add 172 175, B ⟨176, by decide⟩⟩,
  ⟨.mul 169 176, B ⟨177, by decide⟩⟩,
  ⟨.rational (6), B ⟨178, by decide⟩⟩,
  ⟨.copy 178, B ⟨179, by decide⟩⟩,
  ⟨.rational (1), B ⟨180, by decide⟩⟩,
  ⟨.copy 180, B ⟨181, by decide⟩⟩,
  ⟨.divide 181 179, B ⟨182, by decide⟩⟩,
  ⟨.mul 177 182, B ⟨183, by decide⟩⟩,
  ⟨.rational (1), B ⟨184, by decide⟩⟩,
  ⟨.copy 184, B ⟨185, by decide⟩⟩,
  ⟨.negate 185, B ⟨186, by decide⟩⟩,
  ⟨.add 0 186, B ⟨187, by decide⟩⟩,
  ⟨.rational (2), B ⟨188, by decide⟩⟩,
  ⟨.copy 188, B ⟨189, by decide⟩⟩,
  ⟨.rational (1), B ⟨190, by decide⟩⟩,
  ⟨.copy 190, B ⟨191, by decide⟩⟩,
  ⟨.divide 191 189, B ⟨192, by decide⟩⟩,
  ⟨.mul 187 192, B ⟨193, by decide⟩⟩,
  ⟨.endpoint 157 false, B ⟨194, by decide⟩⟩,
  ⟨.endpoint 183 true, B ⟨195, by decide⟩⟩,
  ⟨.endpoint 47 false, B ⟨196, by decide⟩⟩,
  ⟨.rational (1), B ⟨197, by decide⟩⟩,
  ⟨.divide 197 196, B ⟨198, by decide⟩⟩,
  ⟨.rational (1), B ⟨199, by decide⟩⟩,
  ⟨.sub 198 199, B ⟨200, by decide⟩⟩,
  ⟨.mul 195 200, B ⟨201, by decide⟩⟩,
  ⟨.sub 194 201, B ⟨202, by decide⟩⟩,
  ⟨.rational (1), B ⟨203, by decide⟩⟩,
  ⟨.copy 203, B ⟨204, by decide⟩⟩,
  ⟨.negate 47, B ⟨205, by decide⟩⟩,
  ⟨.add 204 205, B ⟨206, by decide⟩⟩,
  ⟨.endpoint 183 true, B ⟨207, by decide⟩⟩,
  ⟨.endpoint 157 false, B ⟨208, by decide⟩⟩,
  ⟨.natPower 208 2, B ⟨209, by decide⟩⟩,
  ⟨.endpoint 183 true, B ⟨210, by decide⟩⟩,
  ⟨.natPower 210 2, B ⟨211, by decide⟩⟩,
  ⟨.endpoint 134 false, B ⟨212, by decide⟩⟩,
  ⟨.endpoint 193 false, B ⟨213, by decide⟩⟩,
  ⟨.natPower 213 2, B ⟨214, by decide⟩⟩,
  ⟨.mul 212 214, B ⟨215, by decide⟩⟩,
  ⟨.divide 211 215, B ⟨216, by decide⟩⟩,
  ⟨.sub 209 216, B ⟨217, by decide⟩⟩,
  ⟨.copy 217, B ⟨218, by decide⟩⟩,
  ⟨.rootHalf 218, B ⟨219, by decide⟩⟩,
  ⟨.endpoint 157 false, B ⟨220, by decide⟩⟩,
  ⟨.endpoint 219 false, B ⟨221, by decide⟩⟩,
  ⟨.add 220 221, B ⟨222, by decide⟩⟩,
  ⟨.rational (2), B ⟨223, by decide⟩⟩,
  ⟨.divide 222 223, B ⟨224, by decide⟩⟩,
  ⟨.maximum 202 224, B ⟨225, by decide⟩⟩,
  ⟨.endpoint 157 false, B ⟨226, by decide⟩⟩,
  ⟨.sub 226 225, B ⟨227, by decide⟩⟩,
  ⟨.copy 225, B ⟨228, by decide⟩⟩,
  ⟨.mul 133 228, B ⟨229, by decide⟩⟩,
  ⟨.rational (2), B ⟨230, by decide⟩⟩,
  ⟨.copy 230, B ⟨231, by decide⟩⟩,
  ⟨.negate 231, B ⟨232, by decide⟩⟩,
  ⟨.add 0 232, B ⟨233, by decide⟩⟩,
  ⟨.realPower 47 233 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨234, by decide⟩⟩,
  ⟨.mul 229 234, B ⟨235, by decide⟩⟩,
  ⟨.mul 133 228, B ⟨236, by decide⟩⟩,
  ⟨.rational (2), B ⟨237, by decide⟩⟩,
  ⟨.copy 237, B ⟨238, by decide⟩⟩,
  ⟨.negate 238, B ⟨239, by decide⟩⟩,
  ⟨.add 0 239, B ⟨240, by decide⟩⟩,
  ⟨.realPower 22 240 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨241, by decide⟩⟩,
  ⟨.mul 236 241, B ⟨242, by decide⟩⟩,
  ⟨.copy 103, B ⟨243, by decide⟩⟩,
  ⟨.mul 243 56, B ⟨244, by decide⟩⟩,
  ⟨.copy 121, B ⟨245, by decide⟩⟩,
  ⟨.rational (1), B ⟨246, by decide⟩⟩,
  ⟨.copy 246, B ⟨247, by decide⟩⟩,
  ⟨.divide 247 245, B ⟨248, by decide⟩⟩,
  ⟨.mul 244 248, B ⟨249, by decide⟩⟩,
  ⟨.copy 121, B ⟨250, by decide⟩⟩,
  ⟨.rational (1), B ⟨251, by decide⟩⟩,
  ⟨.copy 251, B ⟨252, by decide⟩⟩,
  ⟨.divide 252 250, B ⟨253, by decide⟩⟩,
  ⟨.mul 102 253, B ⟨254, by decide⟩⟩,
  ⟨.realPower 47 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨255, by decide⟩⟩,
  ⟨.rational (1 / 4), B ⟨256, by decide⟩⟩,
  ⟨.copy 256, B ⟨257, by decide⟩⟩,
  ⟨.negate 257, B ⟨258, by decide⟩⟩,
  ⟨.add 249 258, B ⟨259, by decide⟩⟩,
  ⟨.rational (1), B ⟨260, by decide⟩⟩,
  ⟨.copy 260, B ⟨261, by decide⟩⟩,
  ⟨.negate 249, B ⟨262, by decide⟩⟩,
  ⟨.add 261 262, B ⟨263, by decide⟩⟩,
  ⟨.rational (1), B ⟨264, by decide⟩⟩,
  ⟨.copy 264, B ⟨265, by decide⟩⟩,
  ⟨.negate 265, B ⟨266, by decide⟩⟩,
  ⟨.add 0 266, B ⟨267, by decide⟩⟩,
  ⟨.rational (1), B ⟨268, by decide⟩⟩,
  ⟨.copy 268, B ⟨269, by decide⟩⟩,
  ⟨.negate 249, B ⟨270, by decide⟩⟩,
  ⟨.add 269 270, B ⟨271, by decide⟩⟩,
  ⟨.mul 267 271, B ⟨272, by decide⟩⟩,
  ⟨.rational (2), B ⟨273, by decide⟩⟩,
  ⟨.copy 273, B ⟨274, by decide⟩⟩,
  ⟨.rational (1), B ⟨275, by decide⟩⟩,
  ⟨.copy 275, B ⟨276, by decide⟩⟩,
  ⟨.divide 276 274, B ⟨277, by decide⟩⟩,
  ⟨.mul 272 277, B ⟨278, by decide⟩⟩,
  ⟨.rational (1 / 2), B ⟨279, by decide⟩⟩,
  ⟨.endpoint 249 true, B ⟨280, by decide⟩⟩,
  ⟨.sub 279 280, B ⟨281, by decide⟩⟩,
  ⟨.rational (1), B ⟨282, by decide⟩⟩,
  ⟨.copy 282, B ⟨283, by decide⟩⟩,
  ⟨.negate 283, B ⟨284, by decide⟩⟩,
  ⟨.add 0 284, B ⟨285, by decide⟩⟩,
  ⟨.rational (2), B ⟨286, by decide⟩⟩,
  ⟨.copy 286, B ⟨287, by decide⟩⟩,
  ⟨.negate 287, B ⟨288, by decide⟩⟩,
  ⟨.add 0 288, B ⟨289, by decide⟩⟩,
  ⟨.mul 285 289, B ⟨290, by decide⟩⟩,
  ⟨.rational (2), B ⟨291, by decide⟩⟩,
  ⟨.copy 291, B ⟨292, by decide⟩⟩,
  ⟨.mul 292 249, B ⟨293, by decide⟩⟩,
  ⟨.rational (1), B ⟨294, by decide⟩⟩,
  ⟨.copy 294, B ⟨295, by decide⟩⟩,
  ⟨.negate 293, B ⟨296, by decide⟩⟩,
  ⟨.add 295 296, B ⟨297, by decide⟩⟩,
  ⟨.rational (6), B ⟨298, by decide⟩⟩,
  ⟨.copy 298, B ⟨299, by decide⟩⟩,
  ⟨.rational (1), B ⟨300, by decide⟩⟩,
  ⟨.copy 300, B ⟨301, by decide⟩⟩,
  ⟨.divide 301 299, B ⟨302, by decide⟩⟩,
  ⟨.mul 297 302, B ⟨303, by decide⟩⟩,
  ⟨.rational (3), B ⟨304, by decide⟩⟩,
  ⟨.copy 304, B ⟨305, by decide⟩⟩,
  ⟨.negate 0, B ⟨306, by decide⟩⟩,
  ⟨.add 305 306, B ⟨307, by decide⟩⟩,
  ⟨.rational (3), B ⟨308, by decide⟩⟩,
  ⟨.copy 308, B ⟨309, by decide⟩⟩,
  ⟨.mul 309 249, B ⟨310, by decide⟩⟩,
  ⟨.rational (1), B ⟨311, by decide⟩⟩,
  ⟨.copy 311, B ⟨312, by decide⟩⟩,
  ⟨.negate 310, B ⟨313, by decide⟩⟩,
  ⟨.add 312 313, B ⟨314, by decide⟩⟩,
  ⟨.rational (0), B ⟨315, by decide⟩⟩,
  ⟨.copy 315, B ⟨316, by decide⟩⟩,
  ⟨.maximum 314 316, B ⟨317, by decide⟩⟩,
  ⟨.mul 307 317, B ⟨318, by decide⟩⟩,
  ⟨.rational (24), B ⟨319, by decide⟩⟩,
  ⟨.copy 319, B ⟨320, by decide⟩⟩,
  ⟨.rational (1), B ⟨321, by decide⟩⟩,
  ⟨.copy 321, B ⟨322, by decide⟩⟩,
  ⟨.divide 322 320, B ⟨323, by decide⟩⟩,
  ⟨.mul 318 323, B ⟨324, by decide⟩⟩,
  ⟨.add 303 324, B ⟨325, by decide⟩⟩,
  ⟨.mul 290 325, B ⟨326, by decide⟩⟩,
  ⟨.rational (1), B ⟨327, by decide⟩⟩,
  ⟨.copy 327, B ⟨328, by decide⟩⟩,
  ⟨.negate 328, B ⟨329, by decide⟩⟩,
  ⟨.add 0 329, B ⟨330, by decide⟩⟩,
  ⟨.rational (1), B ⟨331, by decide⟩⟩,
  ⟨.copy 331, B ⟨332, by decide⟩⟩,
  ⟨.divide 332 0, B ⟨333, by decide⟩⟩,
  ⟨.mul 330 333, B ⟨334, by decide⟩⟩,
  ⟨.endpoint 278 false, B ⟨335, by decide⟩⟩,
  ⟨.endpoint 326 true, B ⟨336, by decide⟩⟩,
  ⟨.sub 335 336, B ⟨337, by decide⟩⟩,
  ⟨.rational (1), B ⟨338, by decide⟩⟩,
  ⟨.copy 338, B ⟨339, by decide⟩⟩,
  ⟨.negate 47, B ⟨340, by decide⟩⟩,
  ⟨.add 339 340, B ⟨341, by decide⟩⟩,
  ⟨.endpoint 326 true, B ⟨342, by decide⟩⟩,
  ⟨.endpoint 278 false, B ⟨343, by decide⟩⟩,
  ⟨.natPower 343 2, B ⟨344, by decide⟩⟩,
  ⟨.endpoint 326 true, B ⟨345, by decide⟩⟩,
  ⟨.natPower 345 2, B ⟨346, by decide⟩⟩,
  ⟨.endpoint 255 false, B ⟨347, by decide⟩⟩,
  ⟨.endpoint 334 false, B ⟨348, by decide⟩⟩,
  ⟨.natPower 348 2, B ⟨349, by decide⟩⟩,
  ⟨.mul 347 349, B ⟨350, by decide⟩⟩,
  ⟨.divide 346 350, B ⟨351, by decide⟩⟩,
  ⟨.sub 344 351, B ⟨352, by decide⟩⟩,
  ⟨.copy 352, B ⟨353, by decide⟩⟩,
  ⟨.rootHalf 353, B ⟨354, by decide⟩⟩,
  ⟨.endpoint 278 false, B ⟨355, by decide⟩⟩,
  ⟨.endpoint 354 false, B ⟨356, by decide⟩⟩,
  ⟨.add 355 356, B ⟨357, by decide⟩⟩,
  ⟨.rational (2), B ⟨358, by decide⟩⟩,
  ⟨.divide 357 358, B ⟨359, by decide⟩⟩,
  ⟨.maximum 337 359, B ⟨360, by decide⟩⟩,
  ⟨.endpoint 278 false, B ⟨361, by decide⟩⟩,
  ⟨.sub 361 360, B ⟨362, by decide⟩⟩,
  ⟨.copy 360, B ⟨363, by decide⟩⟩,
  ⟨.mul 254 363, B ⟨364, by decide⟩⟩,
  ⟨.rational (2), B ⟨365, by decide⟩⟩,
  ⟨.copy 365, B ⟨366, by decide⟩⟩,
  ⟨.negate 366, B ⟨367, by decide⟩⟩,
  ⟨.add 0 367, B ⟨368, by decide⟩⟩,
  ⟨.realPower 47 368 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨369, by decide⟩⟩,
  ⟨.mul 364 369, B ⟨370, by decide⟩⟩,
  ⟨.mul 254 363, B ⟨371, by decide⟩⟩,
  ⟨.rational (2), B ⟨372, by decide⟩⟩,
  ⟨.copy 372, B ⟨373, by decide⟩⟩,
  ⟨.negate 373, B ⟨374, by decide⟩⟩,
  ⟨.add 0 374, B ⟨375, by decide⟩⟩,
  ⟨.realPower 22 375 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨376, by decide⟩⟩,
  ⟨.mul 371 376, B ⟨377, by decide⟩⟩,
  ⟨.copy 103, B ⟨378, by decide⟩⟩,
  ⟨.rational (1 / 3), B ⟨379, by decide⟩⟩,
  ⟨.copy 379, B ⟨380, by decide⟩⟩,
  ⟨.rational (1 / 4), B ⟨381, by decide⟩⟩,
  ⟨.copy 381, B ⟨382, by decide⟩⟩,
  ⟨.negate 382, B ⟨383, by decide⟩⟩,
  ⟨.add 378 383, B ⟨384, by decide⟩⟩,
  ⟨.rational (1), B ⟨385, by decide⟩⟩,
  ⟨.copy 385, B ⟨386, by decide⟩⟩,
  ⟨.negate 378, B ⟨387, by decide⟩⟩,
  ⟨.add 386 387, B ⟨388, by decide⟩⟩,
  ⟨.rational (1), B ⟨389, by decide⟩⟩,
  ⟨.copy 389, B ⟨390, by decide⟩⟩,
  ⟨.negate 390, B ⟨391, by decide⟩⟩,
  ⟨.add 0 391, B ⟨392, by decide⟩⟩,
  ⟨.rational (1), B ⟨393, by decide⟩⟩,
  ⟨.copy 393, B ⟨394, by decide⟩⟩,
  ⟨.negate 378, B ⟨395, by decide⟩⟩,
  ⟨.add 394 395, B ⟨396, by decide⟩⟩,
  ⟨.mul 392 396, B ⟨397, by decide⟩⟩,
  ⟨.rational (2), B ⟨398, by decide⟩⟩,
  ⟨.copy 398, B ⟨399, by decide⟩⟩,
  ⟨.rational (1), B ⟨400, by decide⟩⟩,
  ⟨.copy 400, B ⟨401, by decide⟩⟩,
  ⟨.divide 401 399, B ⟨402, by decide⟩⟩,
  ⟨.mul 397 402, B ⟨403, by decide⟩⟩,
  ⟨.rational (1 / 2), B ⟨404, by decide⟩⟩,
  ⟨.endpoint 378 true, B ⟨405, by decide⟩⟩,
  ⟨.sub 404 405, B ⟨406, by decide⟩⟩,
  ⟨.rational (1), B ⟨407, by decide⟩⟩,
  ⟨.copy 407, B ⟨408, by decide⟩⟩,
  ⟨.negate 408, B ⟨409, by decide⟩⟩,
  ⟨.add 0 409, B ⟨410, by decide⟩⟩,
  ⟨.rational (2), B ⟨411, by decide⟩⟩,
  ⟨.copy 411, B ⟨412, by decide⟩⟩,
  ⟨.negate 412, B ⟨413, by decide⟩⟩,
  ⟨.add 0 413, B ⟨414, by decide⟩⟩,
  ⟨.mul 410 414, B ⟨415, by decide⟩⟩,
  ⟨.rational (2), B ⟨416, by decide⟩⟩,
  ⟨.copy 416, B ⟨417, by decide⟩⟩,
  ⟨.mul 417 378, B ⟨418, by decide⟩⟩,
  ⟨.rational (1), B ⟨419, by decide⟩⟩,
  ⟨.copy 419, B ⟨420, by decide⟩⟩,
  ⟨.negate 418, B ⟨421, by decide⟩⟩,
  ⟨.add 420 421, B ⟨422, by decide⟩⟩,
  ⟨.rational (6), B ⟨423, by decide⟩⟩,
  ⟨.copy 423, B ⟨424, by decide⟩⟩,
  ⟨.rational (1), B ⟨425, by decide⟩⟩,
  ⟨.copy 425, B ⟨426, by decide⟩⟩,
  ⟨.divide 426 424, B ⟨427, by decide⟩⟩,
  ⟨.mul 422 427, B ⟨428, by decide⟩⟩,
  ⟨.rational (3), B ⟨429, by decide⟩⟩,
  ⟨.copy 429, B ⟨430, by decide⟩⟩,
  ⟨.negate 0, B ⟨431, by decide⟩⟩,
  ⟨.add 430 431, B ⟨432, by decide⟩⟩,
  ⟨.rational (3), B ⟨433, by decide⟩⟩,
  ⟨.copy 433, B ⟨434, by decide⟩⟩,
  ⟨.mul 434 378, B ⟨435, by decide⟩⟩,
  ⟨.rational (1), B ⟨436, by decide⟩⟩,
  ⟨.copy 436, B ⟨437, by decide⟩⟩,
  ⟨.negate 435, B ⟨438, by decide⟩⟩,
  ⟨.add 437 438, B ⟨439, by decide⟩⟩,
  ⟨.rational (0), B ⟨440, by decide⟩⟩,
  ⟨.copy 440, B ⟨441, by decide⟩⟩,
  ⟨.maximum 439 441, B ⟨442, by decide⟩⟩,
  ⟨.mul 432 442, B ⟨443, by decide⟩⟩,
  ⟨.rational (24), B ⟨444, by decide⟩⟩,
  ⟨.copy 444, B ⟨445, by decide⟩⟩,
  ⟨.rational (1), B ⟨446, by decide⟩⟩,
  ⟨.copy 446, B ⟨447, by decide⟩⟩,
  ⟨.divide 447 445, B ⟨448, by decide⟩⟩,
  ⟨.mul 443 448, B ⟨449, by decide⟩⟩,
  ⟨.add 428 449, B ⟨450, by decide⟩⟩,
  ⟨.mul 415 450, B ⟨451, by decide⟩⟩,
  ⟨.rational (1), B ⟨452, by decide⟩⟩,
  ⟨.copy 452, B ⟨453, by decide⟩⟩,
  ⟨.negate 453, B ⟨454, by decide⟩⟩,
  ⟨.add 0 454, B ⟨455, by decide⟩⟩,
  ⟨.rational (1), B ⟨456, by decide⟩⟩,
  ⟨.copy 456, B ⟨457, by decide⟩⟩,
  ⟨.divide 457 0, B ⟨458, by decide⟩⟩,
  ⟨.mul 455 458, B ⟨459, by decide⟩⟩,
  ⟨.endpoint 403 false, B ⟨460, by decide⟩⟩,
  ⟨.endpoint 451 true, B ⟨461, by decide⟩⟩,
  ⟨.sub 460 461, B ⟨462, by decide⟩⟩,
  ⟨.rational (1), B ⟨463, by decide⟩⟩,
  ⟨.copy 463, B ⟨464, by decide⟩⟩,
  ⟨.negate 11, B ⟨465, by decide⟩⟩,
  ⟨.add 464 465, B ⟨466, by decide⟩⟩,
  ⟨.endpoint 451 true, B ⟨467, by decide⟩⟩,
  ⟨.endpoint 403 false, B ⟨468, by decide⟩⟩,
  ⟨.natPower 468 2, B ⟨469, by decide⟩⟩,
  ⟨.endpoint 451 true, B ⟨470, by decide⟩⟩,
  ⟨.natPower 470 2, B ⟨471, by decide⟩⟩,
  ⟨.endpoint 380 false, B ⟨472, by decide⟩⟩,
  ⟨.endpoint 459 false, B ⟨473, by decide⟩⟩,
  ⟨.natPower 473 2, B ⟨474, by decide⟩⟩,
  ⟨.mul 472 474, B ⟨475, by decide⟩⟩,
  ⟨.divide 471 475, B ⟨476, by decide⟩⟩,
  ⟨.sub 469 476, B ⟨477, by decide⟩⟩,
  ⟨.copy 477, B ⟨478, by decide⟩⟩,
  ⟨.rootHalf 478, B ⟨479, by decide⟩⟩,
  ⟨.endpoint 403 false, B ⟨480, by decide⟩⟩,
  ⟨.endpoint 479 false, B ⟨481, by decide⟩⟩,
  ⟨.add 480 481, B ⟨482, by decide⟩⟩,
  ⟨.rational (2), B ⟨483, by decide⟩⟩,
  ⟨.divide 482 483, B ⟨484, by decide⟩⟩,
  ⟨.maximum 462 484, B ⟨485, by decide⟩⟩,
  ⟨.endpoint 403 false, B ⟨486, by decide⟩⟩,
  ⟨.sub 486 485, B ⟨487, by decide⟩⟩,
  ⟨.copy 485, B ⟨488, by decide⟩⟩,
  ⟨.mul 2 488, B ⟨489, by decide⟩⟩,
  ⟨.rational (2), B ⟨490, by decide⟩⟩,
  ⟨.copy 490, B ⟨491, by decide⟩⟩,
  ⟨.negate 491, B ⟨492, by decide⟩⟩,
  ⟨.add 0 492, B ⟨493, by decide⟩⟩,
  ⟨.realPower 11 493 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨494, by decide⟩⟩,
  ⟨.mul 489 494, B ⟨495, by decide⟩⟩,
  ⟨.endpoint 235 false, B ⟨496, by decide⟩⟩,
  ⟨.endpoint 370 false, B ⟨497, by decide⟩⟩,
  ⟨.minimum 496 497, B ⟨498, by decide⟩⟩,
  ⟨.endpoint 242 false, B ⟨499, by decide⟩⟩,
  ⟨.endpoint 377 false, B ⟨500, by decide⟩⟩,
  ⟨.minimum 499 500, B ⟨501, by decide⟩⟩,
  ⟨.endpoint 495 false, B ⟨502, by decide⟩⟩]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v103 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (thetaQ : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v104 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((19 / 50) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v105 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v106 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v104 B thetaQ p tau mu) * (v105 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v107 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v108 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v106 B thetaQ p tau mu) - (v107 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v109 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v110 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v109 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v111 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v110 B thetaQ p tau mu) * (EndpointNormalizedModel541.v56 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v112 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v111 B thetaQ p tau mu) * (EndpointNormalizedModel541.v47 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v113 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v114 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v113 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v115 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v114 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v116 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v112 B thetaQ p tau mu) + (v115 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v117 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v103 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v118 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v117 B thetaQ p tau mu) * (v116 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v119 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v108 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v120 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v119 B thetaQ p tau mu) + (v118 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v121 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v122 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v103 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v123 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v122 B thetaQ p tau mu) * (EndpointNormalizedModel541.v56 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v124 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v104 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v125 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v126 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v125 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v127 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v126 B thetaQ p tau mu) / (v124 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v128 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v123 B thetaQ p tau mu) * (v127 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v129 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v104 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v130 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v131 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v130 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v132 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v131 B thetaQ p tau mu) / (v129 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v133 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v102 p tau mu) * (v132 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v134 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v47 p tau mu) ^ (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v135 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 4) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v136 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v135 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v137 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v136 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v138 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v128 B thetaQ p tau mu) + (v137 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v139 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v140 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v139 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v141 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v128 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v142 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v140 B thetaQ p tau mu) + (v141 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v143 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v144 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v143 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v145 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v144 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v146 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v145 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v147 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v148 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v147 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v149 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v128 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v150 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v148 B thetaQ p tau mu) + (v149 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v151 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v146 B thetaQ p tau mu) * (v150 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v152 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v153 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v152 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v154 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v155 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v154 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v156 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v155 B thetaQ p tau mu) / (v153 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v157 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v151 B thetaQ p tau mu) * (v156 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v158 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨128, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v159 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v160 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v158 B thetaQ p tau mu) - (v159 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v161 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v162 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v161 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v163 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v162 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v164 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v163 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v165 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v166 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v165 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v167 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v166 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v168 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v167 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v169 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v164 B thetaQ p tau mu) * (v168 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v170 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v171 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v170 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v172 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v171 B thetaQ p tau mu) * (v128 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v173 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v174 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v173 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v175 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v174 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v176 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v172 B thetaQ p tau mu) + (v175 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v177 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v169 B thetaQ p tau mu) * (v176 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v178 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((6) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v179 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v178 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v180 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v181 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v180 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v182 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v181 B thetaQ p tau mu) / (v179 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v183 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v177 B thetaQ p tau mu) * (v182 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v184 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v185 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v184 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v186 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v185 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v187 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v186 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v188 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v189 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v188 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v190 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v191 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v190 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v192 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v191 B thetaQ p tau mu) / (v189 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v193 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v187 B thetaQ p tau mu) * (v192 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v194 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨157, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v195 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨183, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v196 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v197 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v198 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v197 B thetaQ p tau mu) / (v196 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v199 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v200 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v198 B thetaQ p tau mu) - (v199 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v201 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v195 B thetaQ p tau mu) * (v200 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v202 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v194 B thetaQ p tau mu) - (v201 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v203 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v204 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v203 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v205 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v47 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v206 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v204 B thetaQ p tau mu) + (v205 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v207 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨183, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v208 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨157, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v209 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v208 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v210 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨183, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v211 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v210 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v212 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨134, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v213 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨193, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v214 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v213 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v215 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v212 B thetaQ p tau mu) * (v214 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v216 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v211 B thetaQ p tau mu) / (v215 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v217 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v209 B thetaQ p tau mu) - (v216 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v218 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v217 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v219 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v218 B thetaQ p tau mu) ^ (1/2 : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v220 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨157, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v221 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨219, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v222 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v220 B thetaQ p tau mu) + (v221 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v223 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v224 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v222 B thetaQ p tau mu) / (v223 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v225 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := max (v202 B thetaQ p tau mu) (v224 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v226 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨157, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v227 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v226 B thetaQ p tau mu) - (v225 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v228 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v225 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v229 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v133 B thetaQ p tau mu) * (v228 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v230 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v231 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v230 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v232 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v231 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v233 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v232 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v234 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v47 p tau mu) ^ (v233 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v235 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v229 B thetaQ p tau mu) * (v234 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v236 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v133 B thetaQ p tau mu) * (v228 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v237 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v238 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v237 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v239 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v238 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v240 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v239 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v241 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v22 p tau mu) ^ (v240 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v242 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v236 B thetaQ p tau mu) * (v241 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v243 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v103 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v244 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v243 B thetaQ p tau mu) * (EndpointNormalizedModel541.v56 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v245 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v121 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v246 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v247 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v246 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v248 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v247 B thetaQ p tau mu) / (v245 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v249 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v244 B thetaQ p tau mu) * (v248 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v250 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v121 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v251 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v252 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v251 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v253 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v252 B thetaQ p tau mu) / (v250 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v254 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v102 p tau mu) * (v253 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v255 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v47 p tau mu) ^ (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v256 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 4) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v257 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v256 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v258 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v257 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v259 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v249 B thetaQ p tau mu) + (v258 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v260 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v261 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v260 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v262 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v249 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v263 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v261 B thetaQ p tau mu) + (v262 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v264 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v265 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v264 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v266 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v265 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v267 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v266 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v268 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v269 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v268 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v270 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v249 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v271 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v269 B thetaQ p tau mu) + (v270 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v272 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v267 B thetaQ p tau mu) * (v271 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v273 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v274 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v273 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v275 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v276 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v275 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v277 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v276 B thetaQ p tau mu) / (v274 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v278 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v272 B thetaQ p tau mu) * (v277 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v279 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v280 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨249, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v281 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v279 B thetaQ p tau mu) - (v280 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v282 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v283 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v282 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v284 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v283 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v285 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v284 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v286 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v287 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v286 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v288 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v287 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v289 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v288 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v290 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v285 B thetaQ p tau mu) * (v289 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v291 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v292 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v291 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v293 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v292 B thetaQ p tau mu) * (v249 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v294 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v295 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v294 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v296 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v293 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v297 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v295 B thetaQ p tau mu) + (v296 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v298 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((6) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v299 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v298 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v300 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v301 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v300 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v302 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v301 B thetaQ p tau mu) / (v299 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v303 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v297 B thetaQ p tau mu) * (v302 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v304 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v305 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v304 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v306 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v307 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v305 B thetaQ p tau mu) + (v306 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v308 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v309 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v308 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v310 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v309 B thetaQ p tau mu) * (v249 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v311 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v312 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v311 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v313 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v310 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v314 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v312 B thetaQ p tau mu) + (v313 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v315 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((0) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v316 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v315 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v317 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := max (v314 B thetaQ p tau mu) (v316 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v318 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v307 B thetaQ p tau mu) * (v317 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v319 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((24) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v320 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v319 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v321 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v322 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v321 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v323 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v322 B thetaQ p tau mu) / (v320 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v324 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v318 B thetaQ p tau mu) * (v323 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v325 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v303 B thetaQ p tau mu) + (v324 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v326 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v290 B thetaQ p tau mu) * (v325 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v327 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v328 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v327 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v329 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v328 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v330 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v329 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v331 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v332 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v331 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v333 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v332 B thetaQ p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v334 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v330 B thetaQ p tau mu) * (v333 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v335 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨278, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v336 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨326, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v337 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v335 B thetaQ p tau mu) - (v336 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v338 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v339 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v338 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v340 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v47 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v341 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v339 B thetaQ p tau mu) + (v340 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v342 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨326, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v343 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨278, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v344 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v343 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v345 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨326, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v346 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v345 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v347 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨255, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v348 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨334, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v349 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v348 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v350 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v347 B thetaQ p tau mu) * (v349 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v351 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v346 B thetaQ p tau mu) / (v350 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v352 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v344 B thetaQ p tau mu) - (v351 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v353 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v352 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v354 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v353 B thetaQ p tau mu) ^ (1/2 : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v355 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨278, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v356 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨354, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v357 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v355 B thetaQ p tau mu) + (v356 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v358 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v359 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v357 B thetaQ p tau mu) / (v358 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v360 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := max (v337 B thetaQ p tau mu) (v359 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v361 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨278, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v362 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v361 B thetaQ p tau mu) - (v360 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v363 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v360 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v364 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v254 B thetaQ p tau mu) * (v363 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v365 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v366 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v365 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v367 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v366 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v368 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v367 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v369 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v47 p tau mu) ^ (v368 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v370 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v364 B thetaQ p tau mu) * (v369 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v371 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v254 B thetaQ p tau mu) * (v363 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v372 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v373 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v372 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v374 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v373 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v375 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v374 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v376 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v22 p tau mu) ^ (v375 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v377 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v371 B thetaQ p tau mu) * (v376 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v378 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v103 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v379 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v380 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v379 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v381 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 4) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v382 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v381 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v383 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v382 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v384 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v378 B thetaQ p tau mu) + (v383 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v385 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v386 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v385 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v387 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v378 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v388 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v386 B thetaQ p tau mu) + (v387 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v389 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v390 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v389 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v391 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v390 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v392 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v391 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v393 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v394 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v393 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v395 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v378 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v396 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v394 B thetaQ p tau mu) + (v395 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v397 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v392 B thetaQ p tau mu) * (v396 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v398 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v399 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v398 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v400 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v401 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v400 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v402 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v401 B thetaQ p tau mu) / (v399 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v403 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v397 B thetaQ p tau mu) * (v402 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v404 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v405 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨378, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v406 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v404 B thetaQ p tau mu) - (v405 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v407 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v408 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v407 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v409 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v408 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v410 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v409 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v411 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v412 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v411 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v413 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v412 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v414 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v413 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v415 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v410 B thetaQ p tau mu) * (v414 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v416 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v417 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v416 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v418 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v417 B thetaQ p tau mu) * (v378 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v419 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v420 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v419 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v421 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v418 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v422 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v420 B thetaQ p tau mu) + (v421 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v423 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((6) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v424 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v423 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v425 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v426 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v425 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v427 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v426 B thetaQ p tau mu) / (v424 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v428 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v422 B thetaQ p tau mu) * (v427 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v429 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v430 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v429 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v431 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v432 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v430 B thetaQ p tau mu) + (v431 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v433 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v434 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v433 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v435 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v434 B thetaQ p tau mu) * (v378 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v436 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v437 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v436 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v438 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v435 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v439 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v437 B thetaQ p tau mu) + (v438 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v440 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((0) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v441 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v440 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v442 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := max (v439 B thetaQ p tau mu) (v441 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v443 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v432 B thetaQ p tau mu) * (v442 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v444 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((24) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v445 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v444 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v446 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v447 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v446 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v448 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v447 B thetaQ p tau mu) / (v445 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v449 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v443 B thetaQ p tau mu) * (v448 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v450 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v428 B thetaQ p tau mu) + (v449 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v451 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v415 B thetaQ p tau mu) * (v450 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v452 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v453 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v452 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v454 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v453 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v455 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v454 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v456 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v457 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v456 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v458 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v457 B thetaQ p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v459 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v455 B thetaQ p tau mu) * (v458 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v460 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨403, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v461 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨451, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v462 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v460 B thetaQ p tau mu) - (v461 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v463 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v464 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v463 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v465 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v11 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v466 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v464 B thetaQ p tau mu) + (v465 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v467 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨451, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v468 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨403, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v469 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v468 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v470 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨451, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v471 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v470 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v472 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨380, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v473 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨459, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v474 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v473 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v475 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v472 B thetaQ p tau mu) * (v474 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v476 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v471 B thetaQ p tau mu) / (v475 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v477 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v469 B thetaQ p tau mu) - (v476 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v478 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v477 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v479 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v478 B thetaQ p tau mu) ^ (1/2 : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v480 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨403, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v481 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨479, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v482 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v480 B thetaQ p tau mu) + (v481 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v483 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v484 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v482 B thetaQ p tau mu) / (v483 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v485 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := max (v462 B thetaQ p tau mu) (v484 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v486 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨403, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v487 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v486 B thetaQ p tau mu) - (v485 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v488 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v485 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v489 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v2 p tau mu) * (v488 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v490 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v491 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v490 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v492 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v491 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v493 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v492 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v494 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v11 p tau mu) ^ (v493 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v495 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v489 B thetaQ p tau mu) * (v494 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v496 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨235, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v497 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨370, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v498 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v496 B thetaQ p tau mu) (v497 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v499 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨242, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v500 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨377, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v501 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v499 B thetaQ p tau mu) (v500 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v502 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨495, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def values (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : List ℝ := [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu), (EndpointNormalizedModel541.v55 p tau mu), (EndpointNormalizedModel541.v56 p tau mu), (EndpointNormalizedModel541.v57 p tau mu), (EndpointNormalizedModel541.v58 p tau mu), (EndpointNormalizedModel541.v59 p tau mu), (EndpointNormalizedModel541.v60 p tau mu), (EndpointNormalizedModel541.v61 p tau mu), (EndpointNormalizedModel541.v62 p tau mu), (EndpointNormalizedModel541.v63 p tau mu), (EndpointNormalizedModel541.v64 p tau mu), (EndpointNormalizedModel541.v65 p tau mu), (EndpointNormalizedModel541.v66 p tau mu), (EndpointNormalizedModel541.v67 p tau mu), (EndpointNormalizedModel541.v68 p tau mu), (EndpointNormalizedModel541.v69 p tau mu), (EndpointNormalizedModel541.v70 p tau mu), (EndpointNormalizedModel541.v71 p tau mu), (EndpointNormalizedModel541.v72 p tau mu), (EndpointNormalizedModel541.v73 p tau mu), (EndpointNormalizedModel541.v74 p tau mu), (EndpointNormalizedModel541.v75 p tau mu), (EndpointNormalizedModel541.v76 p tau mu), (EndpointNormalizedModel541.v77 p tau mu), (EndpointNormalizedModel541.v78 p tau mu), (EndpointNormalizedModel541.v79 p tau mu), (EndpointNormalizedModel541.v80 p tau mu), (EndpointNormalizedModel541.v81 p tau mu), (EndpointNormalizedModel541.v82 p tau mu), (EndpointNormalizedModel541.v83 p tau mu), (EndpointNormalizedModel541.v84 p tau mu), (EndpointNormalizedModel541.v85 p tau mu), (EndpointNormalizedModel541.v86 p tau mu), (EndpointNormalizedModel541.v87 p tau mu), (EndpointNormalizedModel541.v88 p tau mu), (EndpointNormalizedModel541.v89 p tau mu), (EndpointNormalizedModel541.v90 p tau mu), (EndpointNormalizedModel541.v91 p tau mu), (EndpointNormalizedModel541.v92 p tau mu), (EndpointNormalizedModel541.v93 p tau mu), (EndpointNormalizedModel541.v94 p tau mu), (EndpointNormalizedModel541.v95 p tau mu), (EndpointNormalizedModel541.v96 p tau mu), (EndpointNormalizedModel541.v97 p tau mu), (EndpointNormalizedModel541.v98 p tau mu), (EndpointNormalizedModel541.v99 p tau mu), (EndpointNormalizedModel541.v100 p tau mu), (EndpointNormalizedModel541.v101 p tau mu), (EndpointNormalizedModel541.v102 p tau mu), (v103 B thetaQ p tau mu), (v104 B thetaQ p tau mu), (v105 B thetaQ p tau mu), (v106 B thetaQ p tau mu), (v107 B thetaQ p tau mu), (v108 B thetaQ p tau mu), (v109 B thetaQ p tau mu), (v110 B thetaQ p tau mu), (v111 B thetaQ p tau mu), (v112 B thetaQ p tau mu), (v113 B thetaQ p tau mu), (v114 B thetaQ p tau mu), (v115 B thetaQ p tau mu), (v116 B thetaQ p tau mu), (v117 B thetaQ p tau mu), (v118 B thetaQ p tau mu), (v119 B thetaQ p tau mu), (v120 B thetaQ p tau mu), (v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu), (v196 B thetaQ p tau mu), (v197 B thetaQ p tau mu), (v198 B thetaQ p tau mu), (v199 B thetaQ p tau mu), (v200 B thetaQ p tau mu), (v201 B thetaQ p tau mu), (v202 B thetaQ p tau mu), (v203 B thetaQ p tau mu), (v204 B thetaQ p tau mu), (v205 B thetaQ p tau mu), (v206 B thetaQ p tau mu), (v207 B thetaQ p tau mu), (v208 B thetaQ p tau mu), (v209 B thetaQ p tau mu), (v210 B thetaQ p tau mu), (v211 B thetaQ p tau mu), (v212 B thetaQ p tau mu), (v213 B thetaQ p tau mu), (v214 B thetaQ p tau mu), (v215 B thetaQ p tau mu), (v216 B thetaQ p tau mu), (v217 B thetaQ p tau mu), (v218 B thetaQ p tau mu), (v219 B thetaQ p tau mu), (v220 B thetaQ p tau mu), (v221 B thetaQ p tau mu), (v222 B thetaQ p tau mu), (v223 B thetaQ p tau mu), (v224 B thetaQ p tau mu), (v225 B thetaQ p tau mu), (v226 B thetaQ p tau mu), (v227 B thetaQ p tau mu), (v228 B thetaQ p tau mu), (v229 B thetaQ p tau mu), (v230 B thetaQ p tau mu), (v231 B thetaQ p tau mu), (v232 B thetaQ p tau mu), (v233 B thetaQ p tau mu), (v234 B thetaQ p tau mu), (v235 B thetaQ p tau mu), (v236 B thetaQ p tau mu), (v237 B thetaQ p tau mu), (v238 B thetaQ p tau mu), (v239 B thetaQ p tau mu), (v240 B thetaQ p tau mu), (v241 B thetaQ p tau mu), (v242 B thetaQ p tau mu), (v243 B thetaQ p tau mu), (v244 B thetaQ p tau mu), (v245 B thetaQ p tau mu), (v246 B thetaQ p tau mu), (v247 B thetaQ p tau mu), (v248 B thetaQ p tau mu), (v249 B thetaQ p tau mu), (v250 B thetaQ p tau mu), (v251 B thetaQ p tau mu), (v252 B thetaQ p tau mu), (v253 B thetaQ p tau mu), (v254 B thetaQ p tau mu), (v255 B thetaQ p tau mu), (v256 B thetaQ p tau mu), (v257 B thetaQ p tau mu), (v258 B thetaQ p tau mu), (v259 B thetaQ p tau mu), (v260 B thetaQ p tau mu), (v261 B thetaQ p tau mu), (v262 B thetaQ p tau mu), (v263 B thetaQ p tau mu), (v264 B thetaQ p tau mu), (v265 B thetaQ p tau mu), (v266 B thetaQ p tau mu), (v267 B thetaQ p tau mu), (v268 B thetaQ p tau mu), (v269 B thetaQ p tau mu), (v270 B thetaQ p tau mu), (v271 B thetaQ p tau mu), (v272 B thetaQ p tau mu), (v273 B thetaQ p tau mu), (v274 B thetaQ p tau mu), (v275 B thetaQ p tau mu), (v276 B thetaQ p tau mu), (v277 B thetaQ p tau mu), (v278 B thetaQ p tau mu), (v279 B thetaQ p tau mu), (v280 B thetaQ p tau mu), (v281 B thetaQ p tau mu), (v282 B thetaQ p tau mu), (v283 B thetaQ p tau mu), (v284 B thetaQ p tau mu), (v285 B thetaQ p tau mu), (v286 B thetaQ p tau mu), (v287 B thetaQ p tau mu), (v288 B thetaQ p tau mu), (v289 B thetaQ p tau mu), (v290 B thetaQ p tau mu), (v291 B thetaQ p tau mu), (v292 B thetaQ p tau mu), (v293 B thetaQ p tau mu), (v294 B thetaQ p tau mu), (v295 B thetaQ p tau mu), (v296 B thetaQ p tau mu), (v297 B thetaQ p tau mu), (v298 B thetaQ p tau mu), (v299 B thetaQ p tau mu), (v300 B thetaQ p tau mu), (v301 B thetaQ p tau mu), (v302 B thetaQ p tau mu), (v303 B thetaQ p tau mu), (v304 B thetaQ p tau mu), (v305 B thetaQ p tau mu), (v306 B thetaQ p tau mu), (v307 B thetaQ p tau mu), (v308 B thetaQ p tau mu), (v309 B thetaQ p tau mu), (v310 B thetaQ p tau mu), (v311 B thetaQ p tau mu), (v312 B thetaQ p tau mu), (v313 B thetaQ p tau mu), (v314 B thetaQ p tau mu), (v315 B thetaQ p tau mu), (v316 B thetaQ p tau mu), (v317 B thetaQ p tau mu), (v318 B thetaQ p tau mu), (v319 B thetaQ p tau mu), (v320 B thetaQ p tau mu), (v321 B thetaQ p tau mu), (v322 B thetaQ p tau mu), (v323 B thetaQ p tau mu), (v324 B thetaQ p tau mu), (v325 B thetaQ p tau mu), (v326 B thetaQ p tau mu), (v327 B thetaQ p tau mu), (v328 B thetaQ p tau mu), (v329 B thetaQ p tau mu), (v330 B thetaQ p tau mu), (v331 B thetaQ p tau mu), (v332 B thetaQ p tau mu), (v333 B thetaQ p tau mu), (v334 B thetaQ p tau mu), (v335 B thetaQ p tau mu), (v336 B thetaQ p tau mu), (v337 B thetaQ p tau mu), (v338 B thetaQ p tau mu), (v339 B thetaQ p tau mu), (v340 B thetaQ p tau mu), (v341 B thetaQ p tau mu), (v342 B thetaQ p tau mu), (v343 B thetaQ p tau mu), (v344 B thetaQ p tau mu), (v345 B thetaQ p tau mu), (v346 B thetaQ p tau mu), (v347 B thetaQ p tau mu), (v348 B thetaQ p tau mu), (v349 B thetaQ p tau mu), (v350 B thetaQ p tau mu), (v351 B thetaQ p tau mu), (v352 B thetaQ p tau mu), (v353 B thetaQ p tau mu), (v354 B thetaQ p tau mu), (v355 B thetaQ p tau mu), (v356 B thetaQ p tau mu), (v357 B thetaQ p tau mu), (v358 B thetaQ p tau mu), (v359 B thetaQ p tau mu), (v360 B thetaQ p tau mu), (v361 B thetaQ p tau mu), (v362 B thetaQ p tau mu), (v363 B thetaQ p tau mu), (v364 B thetaQ p tau mu), (v365 B thetaQ p tau mu), (v366 B thetaQ p tau mu), (v367 B thetaQ p tau mu), (v368 B thetaQ p tau mu), (v369 B thetaQ p tau mu), (v370 B thetaQ p tau mu), (v371 B thetaQ p tau mu), (v372 B thetaQ p tau mu), (v373 B thetaQ p tau mu), (v374 B thetaQ p tau mu), (v375 B thetaQ p tau mu), (v376 B thetaQ p tau mu), (v377 B thetaQ p tau mu), (v378 B thetaQ p tau mu), (v379 B thetaQ p tau mu), (v380 B thetaQ p tau mu), (v381 B thetaQ p tau mu), (v382 B thetaQ p tau mu), (v383 B thetaQ p tau mu), (v384 B thetaQ p tau mu), (v385 B thetaQ p tau mu), (v386 B thetaQ p tau mu), (v387 B thetaQ p tau mu), (v388 B thetaQ p tau mu), (v389 B thetaQ p tau mu), (v390 B thetaQ p tau mu), (v391 B thetaQ p tau mu), (v392 B thetaQ p tau mu), (v393 B thetaQ p tau mu), (v394 B thetaQ p tau mu), (v395 B thetaQ p tau mu), (v396 B thetaQ p tau mu), (v397 B thetaQ p tau mu), (v398 B thetaQ p tau mu), (v399 B thetaQ p tau mu), (v400 B thetaQ p tau mu), (v401 B thetaQ p tau mu), (v402 B thetaQ p tau mu), (v403 B thetaQ p tau mu), (v404 B thetaQ p tau mu), (v405 B thetaQ p tau mu), (v406 B thetaQ p tau mu), (v407 B thetaQ p tau mu), (v408 B thetaQ p tau mu), (v409 B thetaQ p tau mu), (v410 B thetaQ p tau mu), (v411 B thetaQ p tau mu), (v412 B thetaQ p tau mu), (v413 B thetaQ p tau mu), (v414 B thetaQ p tau mu), (v415 B thetaQ p tau mu), (v416 B thetaQ p tau mu), (v417 B thetaQ p tau mu), (v418 B thetaQ p tau mu), (v419 B thetaQ p tau mu), (v420 B thetaQ p tau mu), (v421 B thetaQ p tau mu), (v422 B thetaQ p tau mu), (v423 B thetaQ p tau mu), (v424 B thetaQ p tau mu), (v425 B thetaQ p tau mu), (v426 B thetaQ p tau mu), (v427 B thetaQ p tau mu), (v428 B thetaQ p tau mu), (v429 B thetaQ p tau mu), (v430 B thetaQ p tau mu), (v431 B thetaQ p tau mu), (v432 B thetaQ p tau mu), (v433 B thetaQ p tau mu), (v434 B thetaQ p tau mu), (v435 B thetaQ p tau mu), (v436 B thetaQ p tau mu), (v437 B thetaQ p tau mu), (v438 B thetaQ p tau mu), (v439 B thetaQ p tau mu), (v440 B thetaQ p tau mu), (v441 B thetaQ p tau mu), (v442 B thetaQ p tau mu), (v443 B thetaQ p tau mu), (v444 B thetaQ p tau mu), (v445 B thetaQ p tau mu), (v446 B thetaQ p tau mu), (v447 B thetaQ p tau mu), (v448 B thetaQ p tau mu), (v449 B thetaQ p tau mu), (v450 B thetaQ p tau mu), (v451 B thetaQ p tau mu), (v452 B thetaQ p tau mu), (v453 B thetaQ p tau mu), (v454 B thetaQ p tau mu), (v455 B thetaQ p tau mu), (v456 B thetaQ p tau mu), (v457 B thetaQ p tau mu), (v458 B thetaQ p tau mu), (v459 B thetaQ p tau mu), (v460 B thetaQ p tau mu), (v461 B thetaQ p tau mu), (v462 B thetaQ p tau mu), (v463 B thetaQ p tau mu), (v464 B thetaQ p tau mu), (v465 B thetaQ p tau mu), (v466 B thetaQ p tau mu), (v467 B thetaQ p tau mu), (v468 B thetaQ p tau mu), (v469 B thetaQ p tau mu), (v470 B thetaQ p tau mu), (v471 B thetaQ p tau mu), (v472 B thetaQ p tau mu), (v473 B thetaQ p tau mu), (v474 B thetaQ p tau mu), (v475 B thetaQ p tau mu), (v476 B thetaQ p tau mu), (v477 B thetaQ p tau mu), (v478 B thetaQ p tau mu), (v479 B thetaQ p tau mu), (v480 B thetaQ p tau mu), (v481 B thetaQ p tau mu), (v482 B thetaQ p tau mu), (v483 B thetaQ p tau mu), (v484 B thetaQ p tau mu), (v485 B thetaQ p tau mu), (v486 B thetaQ p tau mu), (v487 B thetaQ p tau mu), (v488 B thetaQ p tau mu), (v489 B thetaQ p tau mu), (v490 B thetaQ p tau mu), (v491 B thetaQ p tau mu), (v492 B thetaQ p tau mu), (v493 B thetaQ p tau mu), (v494 B thetaQ p tau mu), (v495 B thetaQ p tau mu), (v496 B thetaQ p tau mu), (v497 B thetaQ p tau mu), (v498 B thetaQ p tau mu), (v499 B thetaQ p tau mu), (v500 B thetaQ p tau mu), (v501 B thetaQ p tau mu), (v502 B thetaQ p tau mu)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate


