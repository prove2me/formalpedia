-- Prove2me | Definitions.hex_6f.hex_e7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T10:41:31.351851+00:00
-- url     : https://prove2.me/theorems/6fe7d4ff-b906-536d-a4bb-e636c389d777
-- title:
--   Frozen data: LocalTrialTemplate
-- statement:
--   The exact original required data declarations. Unexported data helpers are private; no capstone is included.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/LocalTrialTemplate.lean; Git blob 524aabce521c558e318ab267c2b8b974ecd8ae73; source SHA-256 05311ba56132ed657269b4d3581e41feedc2c7840d2f120681e652d29cddbb69; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_55.hex_36.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate_Parameters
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
inductive Mode where
  | short | medium | full
  deriving DecidableEq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def Mode.size : Mode → ℕ
  | .short => 140
  | .medium => 151
  | .full => 257
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def skeleton (B : Fin 257 → RatBounds) (P : Parameters) : List Node := [
  ⟨.rational (3), B ⟨0, by decide⟩⟩,
  ⟨.copy 0, B ⟨1, by decide⟩⟩,
  ⟨.rational ((P.E)⁻¹), B ⟨2, by decide⟩⟩,
  ⟨.copy 2, B ⟨3, by decide⟩⟩,
  ⟨.realPower 1 3 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨4, by decide⟩⟩,
  ⟨.endpoint 4 false, B ⟨5, by decide⟩⟩,
  ⟨.rational (3), B ⟨6, by decide⟩⟩,
  ⟨.divide 5 6, B ⟨7, by decide⟩⟩,
  ⟨.rational (3), B ⟨8, by decide⟩⟩,
  ⟨.copy 8, B ⟨9, by decide⟩⟩,
  ⟨.rational ((P.e)⁻¹), B ⟨10, by decide⟩⟩,
  ⟨.copy 10, B ⟨11, by decide⟩⟩,
  ⟨.realPower 9 11 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨12, by decide⟩⟩,
  ⟨.endpoint 12 true, B ⟨13, by decide⟩⟩,
  ⟨.rational (3), B ⟨14, by decide⟩⟩,
  ⟨.divide 13 14, B ⟨15, by decide⟩⟩,
  ⟨.rational (P.A), B ⟨16, by decide⟩⟩,
  ⟨.copy 16, B ⟨17, by decide⟩⟩,
  ⟨.rational (P.E), B ⟨18, by decide⟩⟩,
  ⟨.copy 18, B ⟨19, by decide⟩⟩,
  ⟨.realPower 17 19 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨20, by decide⟩⟩,
  ⟨.rational (2), B ⟨21, by decide⟩⟩,
  ⟨.copy 21, B ⟨22, by decide⟩⟩,
  ⟨.add 22 20, B ⟨23, by decide⟩⟩,
  ⟨.rational ((P.E)⁻¹), B ⟨24, by decide⟩⟩,
  ⟨.copy 24, B ⟨25, by decide⟩⟩,
  ⟨.realPower 23 25 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨26, by decide⟩⟩,
  ⟨.endpoint 26 false, B ⟨27, by decide⟩⟩,
  ⟨.rational (P.A), B ⟨28, by decide⟩⟩,
  ⟨.copy 28, B ⟨29, by decide⟩⟩,
  ⟨.rational (P.e), B ⟨30, by decide⟩⟩,
  ⟨.copy 30, B ⟨31, by decide⟩⟩,
  ⟨.realPower 29 31 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨32, by decide⟩⟩,
  ⟨.rational (2), B ⟨33, by decide⟩⟩,
  ⟨.copy 33, B ⟨34, by decide⟩⟩,
  ⟨.add 34 32, B ⟨35, by decide⟩⟩,
  ⟨.rational ((P.e)⁻¹), B ⟨36, by decide⟩⟩,
  ⟨.copy 36, B ⟨37, by decide⟩⟩,
  ⟨.realPower 35 37 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨38, by decide⟩⟩,
  ⟨.endpoint 38 true, B ⟨39, by decide⟩⟩,
  ⟨.rational (((1-P.A)/2)), B ⟨40, by decide⟩⟩,
  ⟨.copy 40, B ⟨41, by decide⟩⟩,
  ⟨.rational (P.E), B ⟨42, by decide⟩⟩,
  ⟨.copy 42, B ⟨43, by decide⟩⟩,
  ⟨.realPower 41 43 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨44, by decide⟩⟩,
  ⟨.rational (2), B ⟨45, by decide⟩⟩,
  ⟨.copy 45, B ⟨46, by decide⟩⟩,
  ⟨.mul 46 44, B ⟨47, by decide⟩⟩,
  ⟨.rational (1), B ⟨48, by decide⟩⟩,
  ⟨.copy 48, B ⟨49, by decide⟩⟩,
  ⟨.add 49 47, B ⟨50, by decide⟩⟩,
  ⟨.rational ((P.E)⁻¹), B ⟨51, by decide⟩⟩,
  ⟨.copy 51, B ⟨52, by decide⟩⟩,
  ⟨.realPower 50 52 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨53, by decide⟩⟩,
  ⟨.endpoint 53 false, B ⟨54, by decide⟩⟩,
  ⟨.rational (((1-P.A)/2)), B ⟨55, by decide⟩⟩,
  ⟨.copy 55, B ⟨56, by decide⟩⟩,
  ⟨.rational (P.e), B ⟨57, by decide⟩⟩,
  ⟨.copy 57, B ⟨58, by decide⟩⟩,
  ⟨.realPower 56 58 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨59, by decide⟩⟩,
  ⟨.rational (2), B ⟨60, by decide⟩⟩,
  ⟨.copy 60, B ⟨61, by decide⟩⟩,
  ⟨.mul 61 59, B ⟨62, by decide⟩⟩,
  ⟨.rational (1), B ⟨63, by decide⟩⟩,
  ⟨.copy 63, B ⟨64, by decide⟩⟩,
  ⟨.add 64 62, B ⟨65, by decide⟩⟩,
  ⟨.rational ((P.e)⁻¹), B ⟨66, by decide⟩⟩,
  ⟨.copy 66, B ⟨67, by decide⟩⟩,
  ⟨.realPower 65 67 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨68, by decide⟩⟩,
  ⟨.endpoint 68 true, B ⟨69, by decide⟩⟩,
  ⟨.rational (P.A), B ⟨70, by decide⟩⟩,
  ⟨.copy 70, B ⟨71, by decide⟩⟩,
  ⟨.copy 39, B ⟨72, by decide⟩⟩,
  ⟨.rational (1), B ⟨73, by decide⟩⟩,
  ⟨.copy 73, B ⟨74, by decide⟩⟩,
  ⟨.divide 74 72, B ⟨75, by decide⟩⟩,
  ⟨.mul 71 75, B ⟨76, by decide⟩⟩,
  ⟨.rational ((P.E-1)), B ⟨77, by decide⟩⟩,
  ⟨.copy 77, B ⟨78, by decide⟩⟩,
  ⟨.realPower 76 78 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨79, by decide⟩⟩,
  ⟨.endpoint 79 false, B ⟨80, by decide⟩⟩,
  ⟨.rational (P.A), B ⟨81, by decide⟩⟩,
  ⟨.copy 81, B ⟨82, by decide⟩⟩,
  ⟨.copy 27, B ⟨83, by decide⟩⟩,
  ⟨.rational (1), B ⟨84, by decide⟩⟩,
  ⟨.copy 84, B ⟨85, by decide⟩⟩,
  ⟨.divide 85 83, B ⟨86, by decide⟩⟩,
  ⟨.mul 82 86, B ⟨87, by decide⟩⟩,
  ⟨.rational ((P.e-1)), B ⟨88, by decide⟩⟩,
  ⟨.copy 88, B ⟨89, by decide⟩⟩,
  ⟨.realPower 87 89 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨90, by decide⟩⟩,
  ⟨.endpoint 90 true, B ⟨91, by decide⟩⟩,
  ⟨.rational (((1-P.A)/2)), B ⟨92, by decide⟩⟩,
  ⟨.copy 92, B ⟨93, by decide⟩⟩,
  ⟨.copy 69, B ⟨94, by decide⟩⟩,
  ⟨.rational (1), B ⟨95, by decide⟩⟩,
  ⟨.copy 95, B ⟨96, by decide⟩⟩,
  ⟨.divide 96 94, B ⟨97, by decide⟩⟩,
  ⟨.mul 93 97, B ⟨98, by decide⟩⟩,
  ⟨.rational ((P.E-1)), B ⟨99, by decide⟩⟩,
  ⟨.copy 99, B ⟨100, by decide⟩⟩,
  ⟨.realPower 98 100 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨101, by decide⟩⟩,
  ⟨.endpoint 101 false, B ⟨102, by decide⟩⟩,
  ⟨.rational (((1-P.A)/2)), B ⟨103, by decide⟩⟩,
  ⟨.copy 103, B ⟨104, by decide⟩⟩,
  ⟨.copy 54, B ⟨105, by decide⟩⟩,
  ⟨.rational (1), B ⟨106, by decide⟩⟩,
  ⟨.copy 106, B ⟨107, by decide⟩⟩,
  ⟨.divide 107 105, B ⟨108, by decide⟩⟩,
  ⟨.mul 104 108, B ⟨109, by decide⟩⟩,
  ⟨.rational ((P.e-1)), B ⟨110, by decide⟩⟩,
  ⟨.copy 110, B ⟨111, by decide⟩⟩,
  ⟨.realPower 109 111 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨112, by decide⟩⟩,
  ⟨.endpoint 112 true, B ⟨113, by decide⟩⟩,
  ⟨.rational (P.l), B ⟨114, by decide⟩⟩,
  ⟨.rational (P.u), B ⟨115, by decide⟩⟩,
  ⟨.rational (P.A), B ⟨116, by decide⟩⟩,
  ⟨.rational (P.B), B ⟨117, by decide⟩⟩,
  ⟨.rational (2), B ⟨118, by decide⟩⟩,
  ⟨.sub 118 114, B ⟨119, by decide⟩⟩,
  ⟨.sub 117 116, B ⟨120, by decide⟩⟩,
  ⟨.mul 80 120, B ⟨121, by decide⟩⟩,
  ⟨.add 27 121, B ⟨122, by decide⟩⟩,
  ⟨.mul 119 122, B ⟨123, by decide⟩⟩,
  ⟨.mul 114 7, B ⟨124, by decide⟩⟩,
  ⟨.rational (2), B ⟨125, by decide⟩⟩,
  ⟨.sub 125 117, B ⟨126, by decide⟩⟩,
  ⟨.mul 124 126, B ⟨127, by decide⟩⟩,
  ⟨.add 123 127, B ⟨128, by decide⟩⟩,
  ⟨.rational (2), B ⟨129, by decide⟩⟩,
  ⟨.mul 69 129, B ⟨130, by decide⟩⟩,
  ⟨.sub 128 130, B ⟨131, by decide⟩⟩,
  ⟨.mul 114 7, B ⟨132, by decide⟩⟩,
  ⟨.rational (2), B ⟨133, by decide⟩⟩,
  ⟨.sub 133 114, B ⟨134, by decide⟩⟩,
  ⟨.mul 134 91, B ⟨135, by decide⟩⟩,
  ⟨.sub 132 135, B ⟨136, by decide⟩⟩,
  ⟨.rational (2), B ⟨137, by decide⟩⟩,
  ⟨.mul 113 137, B ⟨138, by decide⟩⟩,
  ⟨.sub 136 138, B ⟨139, by decide⟩⟩,
  ⟨.rational (2), B ⟨140, by decide⟩⟩,
  ⟨.mul 54 140, B ⟨141, by decide⟩⟩,
  ⟨.rational (2), B ⟨142, by decide⟩⟩,
  ⟨.sub 142 115, B ⟨143, by decide⟩⟩,
  ⟨.mul 143 39, B ⟨144, by decide⟩⟩,
  ⟨.sub 141 144, B ⟨145, by decide⟩⟩,
  ⟨.mul 115 15, B ⟨146, by decide⟩⟩,
  ⟨.rational (2), B ⟨147, by decide⟩⟩,
  ⟨.sub 147 116, B ⟨148, by decide⟩⟩,
  ⟨.mul 146 148, B ⟨149, by decide⟩⟩,
  ⟨.sub 145 149, B ⟨150, by decide⟩⟩,
  ⟨.rational (P.B), B ⟨151, by decide⟩⟩,
  ⟨.copy 151, B ⟨152, by decide⟩⟩,
  ⟨.rational (P.E), B ⟨153, by decide⟩⟩,
  ⟨.copy 153, B ⟨154, by decide⟩⟩,
  ⟨.realPower 152 154 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨155, by decide⟩⟩,
  ⟨.rational (2), B ⟨156, by decide⟩⟩,
  ⟨.copy 156, B ⟨157, by decide⟩⟩,
  ⟨.add 157 155, B ⟨158, by decide⟩⟩,
  ⟨.rational ((P.E)⁻¹), B ⟨159, by decide⟩⟩,
  ⟨.copy 159, B ⟨160, by decide⟩⟩,
  ⟨.realPower 158 160 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨161, by decide⟩⟩,
  ⟨.endpoint 161 false, B ⟨162, by decide⟩⟩,
  ⟨.rational (P.B), B ⟨163, by decide⟩⟩,
  ⟨.copy 163, B ⟨164, by decide⟩⟩,
  ⟨.rational (P.e), B ⟨165, by decide⟩⟩,
  ⟨.copy 165, B ⟨166, by decide⟩⟩,
  ⟨.realPower 164 166 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨167, by decide⟩⟩,
  ⟨.rational (2), B ⟨168, by decide⟩⟩,
  ⟨.copy 168, B ⟨169, by decide⟩⟩,
  ⟨.add 169 167, B ⟨170, by decide⟩⟩,
  ⟨.rational ((P.e)⁻¹), B ⟨171, by decide⟩⟩,
  ⟨.copy 171, B ⟨172, by decide⟩⟩,
  ⟨.realPower 170 172 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨173, by decide⟩⟩,
  ⟨.endpoint 173 true, B ⟨174, by decide⟩⟩,
  ⟨.rational (((1-P.B)/2)), B ⟨175, by decide⟩⟩,
  ⟨.copy 175, B ⟨176, by decide⟩⟩,
  ⟨.rational (P.E), B ⟨177, by decide⟩⟩,
  ⟨.copy 177, B ⟨178, by decide⟩⟩,
  ⟨.realPower 176 178 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨179, by decide⟩⟩,
  ⟨.rational (2), B ⟨180, by decide⟩⟩,
  ⟨.copy 180, B ⟨181, by decide⟩⟩,
  ⟨.mul 181 179, B ⟨182, by decide⟩⟩,
  ⟨.rational (1), B ⟨183, by decide⟩⟩,
  ⟨.copy 183, B ⟨184, by decide⟩⟩,
  ⟨.add 184 182, B ⟨185, by decide⟩⟩,
  ⟨.rational ((P.E)⁻¹), B ⟨186, by decide⟩⟩,
  ⟨.copy 186, B ⟨187, by decide⟩⟩,
  ⟨.realPower 185 187 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨188, by decide⟩⟩,
  ⟨.endpoint 188 false, B ⟨189, by decide⟩⟩,
  ⟨.rational (((1-P.B)/2)), B ⟨190, by decide⟩⟩,
  ⟨.copy 190, B ⟨191, by decide⟩⟩,
  ⟨.rational (P.e), B ⟨192, by decide⟩⟩,
  ⟨.copy 192, B ⟨193, by decide⟩⟩,
  ⟨.realPower 191 193 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨194, by decide⟩⟩,
  ⟨.rational (2), B ⟨195, by decide⟩⟩,
  ⟨.copy 195, B ⟨196, by decide⟩⟩,
  ⟨.mul 196 194, B ⟨197, by decide⟩⟩,
  ⟨.rational (1), B ⟨198, by decide⟩⟩,
  ⟨.copy 198, B ⟨199, by decide⟩⟩,
  ⟨.add 199 197, B ⟨200, by decide⟩⟩,
  ⟨.rational ((P.e)⁻¹), B ⟨201, by decide⟩⟩,
  ⟨.copy 201, B ⟨202, by decide⟩⟩,
  ⟨.realPower 200 202 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨203, by decide⟩⟩,
  ⟨.endpoint 203 true, B ⟨204, by decide⟩⟩,
  ⟨.rational (P.B), B ⟨205, by decide⟩⟩,
  ⟨.copy 205, B ⟨206, by decide⟩⟩,
  ⟨.copy 174, B ⟨207, by decide⟩⟩,
  ⟨.rational (1), B ⟨208, by decide⟩⟩,
  ⟨.copy 208, B ⟨209, by decide⟩⟩,
  ⟨.divide 209 207, B ⟨210, by decide⟩⟩,
  ⟨.mul 206 210, B ⟨211, by decide⟩⟩,
  ⟨.rational ((P.E-1)), B ⟨212, by decide⟩⟩,
  ⟨.copy 212, B ⟨213, by decide⟩⟩,
  ⟨.realPower 211 213 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨214, by decide⟩⟩,
  ⟨.endpoint 214 false, B ⟨215, by decide⟩⟩,
  ⟨.rational (P.B), B ⟨216, by decide⟩⟩,
  ⟨.copy 216, B ⟨217, by decide⟩⟩,
  ⟨.copy 162, B ⟨218, by decide⟩⟩,
  ⟨.rational (1), B ⟨219, by decide⟩⟩,
  ⟨.copy 219, B ⟨220, by decide⟩⟩,
  ⟨.divide 220 218, B ⟨221, by decide⟩⟩,
  ⟨.mul 217 221, B ⟨222, by decide⟩⟩,
  ⟨.rational ((P.e-1)), B ⟨223, by decide⟩⟩,
  ⟨.copy 223, B ⟨224, by decide⟩⟩,
  ⟨.realPower 222 224 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨225, by decide⟩⟩,
  ⟨.endpoint 225 true, B ⟨226, by decide⟩⟩,
  ⟨.rational (((1-P.B)/2)), B ⟨227, by decide⟩⟩,
  ⟨.copy 227, B ⟨228, by decide⟩⟩,
  ⟨.copy 204, B ⟨229, by decide⟩⟩,
  ⟨.rational (1), B ⟨230, by decide⟩⟩,
  ⟨.copy 230, B ⟨231, by decide⟩⟩,
  ⟨.divide 231 229, B ⟨232, by decide⟩⟩,
  ⟨.mul 228 232, B ⟨233, by decide⟩⟩,
  ⟨.rational ((P.E-1)), B ⟨234, by decide⟩⟩,
  ⟨.copy 234, B ⟨235, by decide⟩⟩,
  ⟨.realPower 233 235 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨236, by decide⟩⟩,
  ⟨.endpoint 236 false, B ⟨237, by decide⟩⟩,
  ⟨.rational (((1-P.B)/2)), B ⟨238, by decide⟩⟩,
  ⟨.copy 238, B ⟨239, by decide⟩⟩,
  ⟨.copy 189, B ⟨240, by decide⟩⟩,
  ⟨.rational (1), B ⟨241, by decide⟩⟩,
  ⟨.copy 241, B ⟨242, by decide⟩⟩,
  ⟨.divide 242 240, B ⟨243, by decide⟩⟩,
  ⟨.mul 239 243, B ⟨244, by decide⟩⟩,
  ⟨.rational ((P.e-1)), B ⟨245, by decide⟩⟩,
  ⟨.copy 245, B ⟨246, by decide⟩⟩,
  ⟨.realPower 244 246 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨247, by decide⟩⟩,
  ⟨.endpoint 247 true, B ⟨248, by decide⟩⟩,
  ⟨.rational (2), B ⟨249, by decide⟩⟩,
  ⟨.sub 249 115, B ⟨250, by decide⟩⟩,
  ⟨.mul 250 215, B ⟨251, by decide⟩⟩,
  ⟨.rational (2), B ⟨252, by decide⟩⟩,
  ⟨.mul 237 252, B ⟨253, by decide⟩⟩,
  ⟨.add 251 253, B ⟨254, by decide⟩⟩,
  ⟨.mul 115 15, B ⟨255, by decide⟩⟩,
  ⟨.sub 254 255, B ⟨256, by decide⟩⟩]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v0 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v1 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v0 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v2 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v3 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v2 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v4 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v1 B P) ^ (v3 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v5 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨4, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v6 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v7 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v5 B P) / (v6 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v8 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v9 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v8 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v10 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v11 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v10 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v12 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v9 B P) ^ (v11 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v13 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨12, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v14 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v15 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v13 B P) / (v14 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v16 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.A : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v17 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v16 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v18 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.E : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v19 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v18 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v20 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v17 B P) ^ (v19 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v21 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v22 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v21 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v23 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v22 B P) + (v20 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v24 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v25 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v24 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v26 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v23 B P) ^ (v25 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v27 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨26, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v28 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.A : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v29 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v28 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v30 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.e : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v31 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v30 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v32 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v29 B P) ^ (v31 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v33 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v34 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v33 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v35 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v34 B P) + (v32 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v36 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v37 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v36 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v38 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v35 B P) ^ (v37 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v39 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨38, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v40 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((((1-P.A)/2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v41 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v40 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v42 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.E : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v43 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v42 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v44 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v41 B P) ^ (v43 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v45 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v46 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v45 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v47 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v46 B P) * (v44 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v48 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v49 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v48 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v50 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v49 B P) + (v47 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v51 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v52 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v51 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v53 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v50 B P) ^ (v52 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v54 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨53, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v55 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((((1-P.A)/2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v56 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v55 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v57 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.e : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v58 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v57 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v59 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v56 B P) ^ (v58 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v60 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v61 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v60 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v62 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v61 B P) * (v59 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v63 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v64 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v63 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v65 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v64 B P) + (v62 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v66 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v67 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v66 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v68 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v65 B P) ^ (v67 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v69 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨68, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v70 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.A : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v71 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v70 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v72 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v39 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v73 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v74 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v73 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v75 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v74 B P) / (v72 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v76 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v71 B P) * (v75 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v77 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E-1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v78 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v77 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v79 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v76 B P) ^ (v78 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v80 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨79, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v81 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.A : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v82 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v81 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v83 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v27 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v84 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v85 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v84 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v86 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v85 B P) / (v83 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v87 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v82 B P) * (v86 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v88 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e-1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v89 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v88 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v90 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v87 B P) ^ (v89 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v91 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨90, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v92 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((((1-P.A)/2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v93 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v92 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v94 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v69 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v95 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v96 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v95 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v97 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v96 B P) / (v94 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v98 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v93 B P) * (v97 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v99 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E-1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v100 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v99 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v101 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v98 B P) ^ (v100 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v102 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨101, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v103 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((((1-P.A)/2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v104 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v103 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v105 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v54 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v106 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v107 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v106 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v108 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v107 B P) / (v105 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v109 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v104 B P) * (v108 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v110 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e-1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v111 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v110 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v112 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v109 B P) ^ (v111 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v113 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨112, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v114 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.l : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v115 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.u : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v116 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.A : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v117 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.B : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v118 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v119 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v118 B P) - (v114 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v120 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v117 B P) - (v116 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v121 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v80 B P) * (v120 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v122 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v27 B P) + (v121 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v123 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v119 B P) * (v122 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v124 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v114 B P) * (v7 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v125 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v126 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v125 B P) - (v117 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v127 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v124 B P) * (v126 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v128 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v123 B P) + (v127 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v129 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v130 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v69 B P) * (v129 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v131 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v128 B P) - (v130 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v132 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v114 B P) * (v7 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v133 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v134 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v133 B P) - (v114 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v135 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v134 B P) * (v91 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v136 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v132 B P) - (v135 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v137 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v138 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v113 B P) * (v137 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v139 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v136 B P) - (v138 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v140 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v141 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v54 B P) * (v140 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v142 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v143 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v142 B P) - (v115 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v144 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v143 B P) * (v39 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v145 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v141 B P) - (v144 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v146 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v115 B P) * (v15 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v147 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v148 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v147 B P) - (v116 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v149 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v146 B P) * (v148 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v150 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v145 B P) - (v149 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v151 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.B : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v152 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v151 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v153 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.E : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v154 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v153 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v155 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v152 B P) ^ (v154 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v156 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v157 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v156 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v158 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v157 B P) + (v155 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v159 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v160 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v159 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v161 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v158 B P) ^ (v160 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v162 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨161, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v163 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.B : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v164 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v163 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v165 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.e : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v166 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v165 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v167 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v164 B P) ^ (v166 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v168 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v169 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v168 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v170 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v169 B P) + (v167 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v171 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v172 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v171 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v173 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v170 B P) ^ (v172 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v174 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨173, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v175 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((((1-P.B)/2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v176 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v175 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v177 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.E : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v178 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v177 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v179 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v176 B P) ^ (v178 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v180 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v181 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v180 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v182 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v181 B P) * (v179 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v183 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v184 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v183 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v185 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v184 B P) + (v182 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v186 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v187 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v186 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v188 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v185 B P) ^ (v187 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v189 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨188, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v190 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((((1-P.B)/2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v191 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v190 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v192 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.e : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v193 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v192 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v194 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v191 B P) ^ (v193 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v195 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v196 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v195 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v197 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v196 B P) * (v194 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v198 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v199 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v198 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v200 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v199 B P) + (v197 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v201 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e)⁻¹ : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v202 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v201 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v203 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v200 B P) ^ (v202 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v204 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨203, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v205 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.B : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v206 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v205 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v207 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v174 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v208 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v209 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v208 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v210 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v209 B P) / (v207 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v211 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v206 B P) * (v210 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v212 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E-1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v213 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v212 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v214 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v211 B P) ^ (v213 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v215 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨214, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v216 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((P.B : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v217 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v216 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v218 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v162 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v219 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v220 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v219 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v221 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v220 B P) / (v218 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v222 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v217 B P) * (v221 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v223 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e-1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v224 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v223 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v225 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v222 B P) ^ (v224 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v226 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨225, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v227 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((((1-P.B)/2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v228 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v227 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v229 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v204 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v230 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v231 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v230 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v232 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v231 B P) / (v229 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v233 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v228 B P) * (v232 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v234 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.E-1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v235 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v234 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v236 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v233 B P) ^ (v235 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v237 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨236, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v238 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((((1-P.B)/2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v239 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v238 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v240 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v189 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v241 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v242 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v241 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v243 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v242 B P) / (v240 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v244 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v239 B P) * (v243 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v245 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((P.e-1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v246 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v245 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v247 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v244 B P) ^ (v246 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v248 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := ((B ⟨247, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v249 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v250 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v249 B P) - (v115 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v251 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v250 B P) * (v215 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v252 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v253 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v237 B P) * (v252 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v254 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v251 B P) + (v253 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v255 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v115 B P) * (v15 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v256 (B : Fin 257 → RatBounds) (P : Parameters) : ℝ := (v254 B P) - (v255 B P)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def values (B : Fin 257 → RatBounds) (P : Parameters) : List ℝ := [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P), (v141 B P), (v142 B P), (v143 B P), (v144 B P), (v145 B P), (v146 B P), (v147 B P), (v148 B P), (v149 B P), (v150 B P), (v151 B P), (v152 B P), (v153 B P), (v154 B P), (v155 B P), (v156 B P), (v157 B P), (v158 B P), (v159 B P), (v160 B P), (v161 B P), (v162 B P), (v163 B P), (v164 B P), (v165 B P), (v166 B P), (v167 B P), (v168 B P), (v169 B P), (v170 B P), (v171 B P), (v172 B P), (v173 B P), (v174 B P), (v175 B P), (v176 B P), (v177 B P), (v178 B P), (v179 B P), (v180 B P), (v181 B P), (v182 B P), (v183 B P), (v184 B P), (v185 B P), (v186 B P), (v187 B P), (v188 B P), (v189 B P), (v190 B P), (v191 B P), (v192 B P), (v193 B P), (v194 B P), (v195 B P), (v196 B P), (v197 B P), (v198 B P), (v199 B P), (v200 B P), (v201 B P), (v202 B P), (v203 B P), (v204 B P), (v205 B P), (v206 B P), (v207 B P), (v208 B P), (v209 B P), (v210 B P), (v211 B P), (v212 B P), (v213 B P), (v214 B P), (v215 B P), (v216 B P), (v217 B P), (v218 B P), (v219 B P), (v220 B P), (v221 B P), (v222 B P), (v223 B P), (v224 B P), (v225 B P), (v226 B P), (v227 B P), (v228 B P), (v229 B P), (v230 B P), (v231 B P), (v232 B P), (v233 B P), (v234 B P), (v235 B P), (v236 B P), (v237 B P), (v238 B P), (v239 B P), (v240 B P), (v241 B P), (v242 B P), (v243 B P), (v244 B P), (v245 B P), (v246 B P), (v247 B P), (v248 B P), (v249 B P), (v250 B P), (v251 B P), (v252 B P), (v253 B P), (v254 B P), (v255 B P), (v256 B P)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate


