-- Prove2me | Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T10:45:48.821168+00:00
-- url     : https://prove2.me/theorems/13d33a75-0753-50b1-a4a4-bd9f5b3b7728
-- title:
--   Frozen data: DirectCoefficientTemplateV2
-- statement:
--   The exact original required data declarations. Unexported data helpers are private; no capstone is included.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/DirectCoefficientTemplateV2.lean; Git blob cf890202698b022cf2bb4dd80ca235345af5fa0d; source SHA-256 ab4d63e3a4afcc2b7aed593936a185ab13e115078a0fb31b70d47aa88bfc0a00; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def prefixBounds (B : Fin 754 → RatBounds) (i : Fin 503) : RatBounds := B ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def tailNodes (B : Fin 754 → RatBounds) : List Node := [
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
  ⟨.endpoint 47 false, B ⟨134, by decide⟩⟩,
  ⟨.rational (B ⟨47, by decide⟩).lo, B ⟨135, by decide⟩⟩,
  ⟨.copy 135, B ⟨136, by decide⟩⟩,
  ⟨.rational (1), B ⟨137, by decide⟩⟩,
  ⟨.copy 137, B ⟨138, by decide⟩⟩,
  ⟨.negate 128, B ⟨139, by decide⟩⟩,
  ⟨.add 138 139, B ⟨140, by decide⟩⟩,
  ⟨.rational (2), B ⟨141, by decide⟩⟩,
  ⟨.copy 141, B ⟨142, by decide⟩⟩,
  ⟨.negate 142, B ⟨143, by decide⟩⟩,
  ⟨.add 0 143, B ⟨144, by decide⟩⟩,
  ⟨.mul 128 144, B ⟨145, by decide⟩⟩,
  ⟨.rational (2), B ⟨146, by decide⟩⟩,
  ⟨.copy 146, B ⟨147, by decide⟩⟩,
  ⟨.negate 145, B ⟨148, by decide⟩⟩,
  ⟨.add 147 148, B ⟨149, by decide⟩⟩,
  ⟨.rational (1), B ⟨150, by decide⟩⟩,
  ⟨.copy 150, B ⟨151, by decide⟩⟩,
  ⟨.negate 151, B ⟨152, by decide⟩⟩,
  ⟨.add 0 152, B ⟨153, by decide⟩⟩,
  ⟨.negate 128, B ⟨154, by decide⟩⟩,
  ⟨.add 153 154, B ⟨155, by decide⟩⟩,
  ⟨.rational (2), B ⟨156, by decide⟩⟩,
  ⟨.copy 156, B ⟨157, by decide⟩⟩,
  ⟨.negate 157, B ⟨158, by decide⟩⟩,
  ⟨.add 0 158, B ⟨159, by decide⟩⟩,
  ⟨.realPower 136 159 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨160, by decide⟩⟩,
  ⟨.mul 155 160, B ⟨161, by decide⟩⟩,
  ⟨.rational (1), B ⟨162, by decide⟩⟩,
  ⟨.copy 162, B ⟨163, by decide⟩⟩,
  ⟨.divide 163 0, B ⟨164, by decide⟩⟩,
  ⟨.mul 161 164, B ⟨165, by decide⟩⟩,
  ⟨.rational (1), B ⟨166, by decide⟩⟩,
  ⟨.copy 166, B ⟨167, by decide⟩⟩,
  ⟨.negate 167, B ⟨168, by decide⟩⟩,
  ⟨.add 0 168, B ⟨169, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨170, by decide⟩⟩,
  ⟨.copy 170, B ⟨171, by decide⟩⟩,
  ⟨.rational (1), B ⟨172, by decide⟩⟩,
  ⟨.copy 172, B ⟨173, by decide⟩⟩,
  ⟨.rational (B ⟨47, by decide⟩).lo, B ⟨174, by decide⟩⟩,
  ⟨.copy 174, B ⟨175, by decide⟩⟩,
  ⟨.realPower 173 171 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨176, by decide⟩⟩,
  ⟨.realPower 175 171 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨177, by decide⟩⟩,
  ⟨.negate 177, B ⟨178, by decide⟩⟩,
  ⟨.add 176 178, B ⟨179, by decide⟩⟩,
  ⟨.rational (1), B ⟨180, by decide⟩⟩,
  ⟨.copy 180, B ⟨181, by decide⟩⟩,
  ⟨.negate 181, B ⟨182, by decide⟩⟩,
  ⟨.add 171 182, B ⟨183, by decide⟩⟩,
  ⟨.realPower 175 183 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨184, by decide⟩⟩,
  ⟨.mul 171 184, B ⟨185, by decide⟩⟩,
  ⟨.negate 175, B ⟨186, by decide⟩⟩,
  ⟨.add 173 186, B ⟨187, by decide⟩⟩,
  ⟨.mul 185 187, B ⟨188, by decide⟩⟩,
  ⟨.negate 188, B ⟨189, by decide⟩⟩,
  ⟨.add 179 189, B ⟨190, by decide⟩⟩,
  ⟨.negate 175, B ⟨191, by decide⟩⟩,
  ⟨.add 173 191, B ⟨192, by decide⟩⟩,
  ⟨.square 192, B ⟨193, by decide⟩⟩,
  ⟨.mul 171 193, B ⟨194, by decide⟩⟩,
  ⟨.rational (1), B ⟨195, by decide⟩⟩,
  ⟨.copy 195, B ⟨196, by decide⟩⟩,
  ⟨.divide 196 194, B ⟨197, by decide⟩⟩,
  ⟨.mul 190 197, B ⟨198, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨199, by decide⟩⟩,
  ⟨.copy 199, B ⟨200, by decide⟩⟩,
  ⟨.rational (1), B ⟨201, by decide⟩⟩,
  ⟨.copy 201, B ⟨202, by decide⟩⟩,
  ⟨.negate 202, B ⟨203, by decide⟩⟩,
  ⟨.add 200 203, B ⟨204, by decide⟩⟩,
  ⟨.rational (1), B ⟨205, by decide⟩⟩,
  ⟨.copy 205, B ⟨206, by decide⟩⟩,
  ⟨.divide 206 204, B ⟨207, by decide⟩⟩,
  ⟨.mul 198 207, B ⟨208, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨209, by decide⟩⟩,
  ⟨.copy 209, B ⟨210, by decide⟩⟩,
  ⟨.rational (B ⟨47, by decide⟩).lo, B ⟨211, by decide⟩⟩,
  ⟨.copy 211, B ⟨212, by decide⟩⟩,
  ⟨.rational (1), B ⟨213, by decide⟩⟩,
  ⟨.copy 213, B ⟨214, by decide⟩⟩,
  ⟨.realPower 212 210 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨215, by decide⟩⟩,
  ⟨.realPower 214 210 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨216, by decide⟩⟩,
  ⟨.negate 216, B ⟨217, by decide⟩⟩,
  ⟨.add 215 217, B ⟨218, by decide⟩⟩,
  ⟨.rational (1), B ⟨219, by decide⟩⟩,
  ⟨.copy 219, B ⟨220, by decide⟩⟩,
  ⟨.negate 220, B ⟨221, by decide⟩⟩,
  ⟨.add 210 221, B ⟨222, by decide⟩⟩,
  ⟨.realPower 214 222 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨223, by decide⟩⟩,
  ⟨.mul 210 223, B ⟨224, by decide⟩⟩,
  ⟨.negate 214, B ⟨225, by decide⟩⟩,
  ⟨.add 212 225, B ⟨226, by decide⟩⟩,
  ⟨.mul 224 226, B ⟨227, by decide⟩⟩,
  ⟨.negate 227, B ⟨228, by decide⟩⟩,
  ⟨.add 218 228, B ⟨229, by decide⟩⟩,
  ⟨.negate 214, B ⟨230, by decide⟩⟩,
  ⟨.add 212 230, B ⟨231, by decide⟩⟩,
  ⟨.square 231, B ⟨232, by decide⟩⟩,
  ⟨.mul 210 232, B ⟨233, by decide⟩⟩,
  ⟨.rational (1), B ⟨234, by decide⟩⟩,
  ⟨.copy 234, B ⟨235, by decide⟩⟩,
  ⟨.divide 235 233, B ⟨236, by decide⟩⟩,
  ⟨.mul 229 236, B ⟨237, by decide⟩⟩,
  ⟨.mul 128 237, B ⟨238, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨239, by decide⟩⟩,
  ⟨.copy 239, B ⟨240, by decide⟩⟩,
  ⟨.rational (1), B ⟨241, by decide⟩⟩,
  ⟨.copy 241, B ⟨242, by decide⟩⟩,
  ⟨.negate 242, B ⟨243, by decide⟩⟩,
  ⟨.add 240 243, B ⟨244, by decide⟩⟩,
  ⟨.rational (1), B ⟨245, by decide⟩⟩,
  ⟨.copy 245, B ⟨246, by decide⟩⟩,
  ⟨.divide 246 244, B ⟨247, by decide⟩⟩,
  ⟨.mul 238 247, B ⟨248, by decide⟩⟩,
  ⟨.negate 248, B ⟨249, by decide⟩⟩,
  ⟨.add 208 249, B ⟨250, by decide⟩⟩,
  ⟨.mul 169 250, B ⟨251, by decide⟩⟩,
  ⟨.minimum 165 251, B ⟨252, by decide⟩⟩,
  ⟨.mul 133 252, B ⟨253, by decide⟩⟩,
  ⟨.endpoint 22 false, B ⟨254, by decide⟩⟩,
  ⟨.rational (B ⟨22, by decide⟩).lo, B ⟨255, by decide⟩⟩,
  ⟨.copy 255, B ⟨256, by decide⟩⟩,
  ⟨.rational (1), B ⟨257, by decide⟩⟩,
  ⟨.copy 257, B ⟨258, by decide⟩⟩,
  ⟨.negate 128, B ⟨259, by decide⟩⟩,
  ⟨.add 258 259, B ⟨260, by decide⟩⟩,
  ⟨.rational (2), B ⟨261, by decide⟩⟩,
  ⟨.copy 261, B ⟨262, by decide⟩⟩,
  ⟨.negate 262, B ⟨263, by decide⟩⟩,
  ⟨.add 0 263, B ⟨264, by decide⟩⟩,
  ⟨.mul 128 264, B ⟨265, by decide⟩⟩,
  ⟨.rational (2), B ⟨266, by decide⟩⟩,
  ⟨.copy 266, B ⟨267, by decide⟩⟩,
  ⟨.negate 265, B ⟨268, by decide⟩⟩,
  ⟨.add 267 268, B ⟨269, by decide⟩⟩,
  ⟨.rational (1), B ⟨270, by decide⟩⟩,
  ⟨.copy 270, B ⟨271, by decide⟩⟩,
  ⟨.negate 271, B ⟨272, by decide⟩⟩,
  ⟨.add 0 272, B ⟨273, by decide⟩⟩,
  ⟨.negate 128, B ⟨274, by decide⟩⟩,
  ⟨.add 273 274, B ⟨275, by decide⟩⟩,
  ⟨.rational (2), B ⟨276, by decide⟩⟩,
  ⟨.copy 276, B ⟨277, by decide⟩⟩,
  ⟨.negate 277, B ⟨278, by decide⟩⟩,
  ⟨.add 0 278, B ⟨279, by decide⟩⟩,
  ⟨.realPower 256 279 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨280, by decide⟩⟩,
  ⟨.mul 275 280, B ⟨281, by decide⟩⟩,
  ⟨.rational (1), B ⟨282, by decide⟩⟩,
  ⟨.copy 282, B ⟨283, by decide⟩⟩,
  ⟨.divide 283 0, B ⟨284, by decide⟩⟩,
  ⟨.mul 281 284, B ⟨285, by decide⟩⟩,
  ⟨.rational (1), B ⟨286, by decide⟩⟩,
  ⟨.copy 286, B ⟨287, by decide⟩⟩,
  ⟨.negate 287, B ⟨288, by decide⟩⟩,
  ⟨.add 0 288, B ⟨289, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨290, by decide⟩⟩,
  ⟨.copy 290, B ⟨291, by decide⟩⟩,
  ⟨.rational (1), B ⟨292, by decide⟩⟩,
  ⟨.copy 292, B ⟨293, by decide⟩⟩,
  ⟨.rational (B ⟨22, by decide⟩).lo, B ⟨294, by decide⟩⟩,
  ⟨.copy 294, B ⟨295, by decide⟩⟩,
  ⟨.realPower 293 291 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨296, by decide⟩⟩,
  ⟨.realPower 295 291 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨297, by decide⟩⟩,
  ⟨.negate 297, B ⟨298, by decide⟩⟩,
  ⟨.add 296 298, B ⟨299, by decide⟩⟩,
  ⟨.rational (1), B ⟨300, by decide⟩⟩,
  ⟨.copy 300, B ⟨301, by decide⟩⟩,
  ⟨.negate 301, B ⟨302, by decide⟩⟩,
  ⟨.add 291 302, B ⟨303, by decide⟩⟩,
  ⟨.realPower 295 303 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨304, by decide⟩⟩,
  ⟨.mul 291 304, B ⟨305, by decide⟩⟩,
  ⟨.negate 295, B ⟨306, by decide⟩⟩,
  ⟨.add 293 306, B ⟨307, by decide⟩⟩,
  ⟨.mul 305 307, B ⟨308, by decide⟩⟩,
  ⟨.negate 308, B ⟨309, by decide⟩⟩,
  ⟨.add 299 309, B ⟨310, by decide⟩⟩,
  ⟨.negate 295, B ⟨311, by decide⟩⟩,
  ⟨.add 293 311, B ⟨312, by decide⟩⟩,
  ⟨.square 312, B ⟨313, by decide⟩⟩,
  ⟨.mul 291 313, B ⟨314, by decide⟩⟩,
  ⟨.rational (1), B ⟨315, by decide⟩⟩,
  ⟨.copy 315, B ⟨316, by decide⟩⟩,
  ⟨.divide 316 314, B ⟨317, by decide⟩⟩,
  ⟨.mul 310 317, B ⟨318, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨319, by decide⟩⟩,
  ⟨.copy 319, B ⟨320, by decide⟩⟩,
  ⟨.rational (1), B ⟨321, by decide⟩⟩,
  ⟨.copy 321, B ⟨322, by decide⟩⟩,
  ⟨.negate 322, B ⟨323, by decide⟩⟩,
  ⟨.add 320 323, B ⟨324, by decide⟩⟩,
  ⟨.rational (1), B ⟨325, by decide⟩⟩,
  ⟨.copy 325, B ⟨326, by decide⟩⟩,
  ⟨.divide 326 324, B ⟨327, by decide⟩⟩,
  ⟨.mul 318 327, B ⟨328, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨329, by decide⟩⟩,
  ⟨.copy 329, B ⟨330, by decide⟩⟩,
  ⟨.rational (B ⟨22, by decide⟩).lo, B ⟨331, by decide⟩⟩,
  ⟨.copy 331, B ⟨332, by decide⟩⟩,
  ⟨.rational (1), B ⟨333, by decide⟩⟩,
  ⟨.copy 333, B ⟨334, by decide⟩⟩,
  ⟨.realPower 332 330 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨335, by decide⟩⟩,
  ⟨.realPower 334 330 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨336, by decide⟩⟩,
  ⟨.negate 336, B ⟨337, by decide⟩⟩,
  ⟨.add 335 337, B ⟨338, by decide⟩⟩,
  ⟨.rational (1), B ⟨339, by decide⟩⟩,
  ⟨.copy 339, B ⟨340, by decide⟩⟩,
  ⟨.negate 340, B ⟨341, by decide⟩⟩,
  ⟨.add 330 341, B ⟨342, by decide⟩⟩,
  ⟨.realPower 334 342 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨343, by decide⟩⟩,
  ⟨.mul 330 343, B ⟨344, by decide⟩⟩,
  ⟨.negate 334, B ⟨345, by decide⟩⟩,
  ⟨.add 332 345, B ⟨346, by decide⟩⟩,
  ⟨.mul 344 346, B ⟨347, by decide⟩⟩,
  ⟨.negate 347, B ⟨348, by decide⟩⟩,
  ⟨.add 338 348, B ⟨349, by decide⟩⟩,
  ⟨.negate 334, B ⟨350, by decide⟩⟩,
  ⟨.add 332 350, B ⟨351, by decide⟩⟩,
  ⟨.square 351, B ⟨352, by decide⟩⟩,
  ⟨.mul 330 352, B ⟨353, by decide⟩⟩,
  ⟨.rational (1), B ⟨354, by decide⟩⟩,
  ⟨.copy 354, B ⟨355, by decide⟩⟩,
  ⟨.divide 355 353, B ⟨356, by decide⟩⟩,
  ⟨.mul 349 356, B ⟨357, by decide⟩⟩,
  ⟨.mul 128 357, B ⟨358, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨359, by decide⟩⟩,
  ⟨.copy 359, B ⟨360, by decide⟩⟩,
  ⟨.rational (1), B ⟨361, by decide⟩⟩,
  ⟨.copy 361, B ⟨362, by decide⟩⟩,
  ⟨.negate 362, B ⟨363, by decide⟩⟩,
  ⟨.add 360 363, B ⟨364, by decide⟩⟩,
  ⟨.rational (1), B ⟨365, by decide⟩⟩,
  ⟨.copy 365, B ⟨366, by decide⟩⟩,
  ⟨.divide 366 364, B ⟨367, by decide⟩⟩,
  ⟨.mul 358 367, B ⟨368, by decide⟩⟩,
  ⟨.negate 368, B ⟨369, by decide⟩⟩,
  ⟨.add 328 369, B ⟨370, by decide⟩⟩,
  ⟨.mul 289 370, B ⟨371, by decide⟩⟩,
  ⟨.minimum 285 371, B ⟨372, by decide⟩⟩,
  ⟨.mul 133 372, B ⟨373, by decide⟩⟩,
  ⟨.copy 103, B ⟨374, by decide⟩⟩,
  ⟨.mul 374 56, B ⟨375, by decide⟩⟩,
  ⟨.copy 121, B ⟨376, by decide⟩⟩,
  ⟨.rational (1), B ⟨377, by decide⟩⟩,
  ⟨.copy 377, B ⟨378, by decide⟩⟩,
  ⟨.divide 378 376, B ⟨379, by decide⟩⟩,
  ⟨.mul 375 379, B ⟨380, by decide⟩⟩,
  ⟨.copy 121, B ⟨381, by decide⟩⟩,
  ⟨.rational (1), B ⟨382, by decide⟩⟩,
  ⟨.copy 382, B ⟨383, by decide⟩⟩,
  ⟨.divide 383 381, B ⟨384, by decide⟩⟩,
  ⟨.mul 102 384, B ⟨385, by decide⟩⟩,
  ⟨.endpoint 47 false, B ⟨386, by decide⟩⟩,
  ⟨.rational (B ⟨47, by decide⟩).lo, B ⟨387, by decide⟩⟩,
  ⟨.copy 387, B ⟨388, by decide⟩⟩,
  ⟨.rational (1), B ⟨389, by decide⟩⟩,
  ⟨.copy 389, B ⟨390, by decide⟩⟩,
  ⟨.negate 380, B ⟨391, by decide⟩⟩,
  ⟨.add 390 391, B ⟨392, by decide⟩⟩,
  ⟨.rational (2), B ⟨393, by decide⟩⟩,
  ⟨.copy 393, B ⟨394, by decide⟩⟩,
  ⟨.negate 394, B ⟨395, by decide⟩⟩,
  ⟨.add 0 395, B ⟨396, by decide⟩⟩,
  ⟨.mul 380 396, B ⟨397, by decide⟩⟩,
  ⟨.rational (2), B ⟨398, by decide⟩⟩,
  ⟨.copy 398, B ⟨399, by decide⟩⟩,
  ⟨.negate 397, B ⟨400, by decide⟩⟩,
  ⟨.add 399 400, B ⟨401, by decide⟩⟩,
  ⟨.rational (1), B ⟨402, by decide⟩⟩,
  ⟨.copy 402, B ⟨403, by decide⟩⟩,
  ⟨.negate 403, B ⟨404, by decide⟩⟩,
  ⟨.add 0 404, B ⟨405, by decide⟩⟩,
  ⟨.negate 380, B ⟨406, by decide⟩⟩,
  ⟨.add 405 406, B ⟨407, by decide⟩⟩,
  ⟨.rational (2), B ⟨408, by decide⟩⟩,
  ⟨.copy 408, B ⟨409, by decide⟩⟩,
  ⟨.negate 409, B ⟨410, by decide⟩⟩,
  ⟨.add 0 410, B ⟨411, by decide⟩⟩,
  ⟨.realPower 388 411 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨412, by decide⟩⟩,
  ⟨.mul 407 412, B ⟨413, by decide⟩⟩,
  ⟨.rational (1), B ⟨414, by decide⟩⟩,
  ⟨.copy 414, B ⟨415, by decide⟩⟩,
  ⟨.divide 415 0, B ⟨416, by decide⟩⟩,
  ⟨.mul 413 416, B ⟨417, by decide⟩⟩,
  ⟨.rational (1), B ⟨418, by decide⟩⟩,
  ⟨.copy 418, B ⟨419, by decide⟩⟩,
  ⟨.negate 419, B ⟨420, by decide⟩⟩,
  ⟨.add 0 420, B ⟨421, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨422, by decide⟩⟩,
  ⟨.copy 422, B ⟨423, by decide⟩⟩,
  ⟨.rational (1), B ⟨424, by decide⟩⟩,
  ⟨.copy 424, B ⟨425, by decide⟩⟩,
  ⟨.rational (B ⟨47, by decide⟩).lo, B ⟨426, by decide⟩⟩,
  ⟨.copy 426, B ⟨427, by decide⟩⟩,
  ⟨.realPower 425 423 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨428, by decide⟩⟩,
  ⟨.realPower 427 423 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨429, by decide⟩⟩,
  ⟨.negate 429, B ⟨430, by decide⟩⟩,
  ⟨.add 428 430, B ⟨431, by decide⟩⟩,
  ⟨.rational (1), B ⟨432, by decide⟩⟩,
  ⟨.copy 432, B ⟨433, by decide⟩⟩,
  ⟨.negate 433, B ⟨434, by decide⟩⟩,
  ⟨.add 423 434, B ⟨435, by decide⟩⟩,
  ⟨.realPower 427 435 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨436, by decide⟩⟩,
  ⟨.mul 423 436, B ⟨437, by decide⟩⟩,
  ⟨.negate 427, B ⟨438, by decide⟩⟩,
  ⟨.add 425 438, B ⟨439, by decide⟩⟩,
  ⟨.mul 437 439, B ⟨440, by decide⟩⟩,
  ⟨.negate 440, B ⟨441, by decide⟩⟩,
  ⟨.add 431 441, B ⟨442, by decide⟩⟩,
  ⟨.negate 427, B ⟨443, by decide⟩⟩,
  ⟨.add 425 443, B ⟨444, by decide⟩⟩,
  ⟨.square 444, B ⟨445, by decide⟩⟩,
  ⟨.mul 423 445, B ⟨446, by decide⟩⟩,
  ⟨.rational (1), B ⟨447, by decide⟩⟩,
  ⟨.copy 447, B ⟨448, by decide⟩⟩,
  ⟨.divide 448 446, B ⟨449, by decide⟩⟩,
  ⟨.mul 442 449, B ⟨450, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨451, by decide⟩⟩,
  ⟨.copy 451, B ⟨452, by decide⟩⟩,
  ⟨.rational (1), B ⟨453, by decide⟩⟩,
  ⟨.copy 453, B ⟨454, by decide⟩⟩,
  ⟨.negate 454, B ⟨455, by decide⟩⟩,
  ⟨.add 452 455, B ⟨456, by decide⟩⟩,
  ⟨.rational (1), B ⟨457, by decide⟩⟩,
  ⟨.copy 457, B ⟨458, by decide⟩⟩,
  ⟨.divide 458 456, B ⟨459, by decide⟩⟩,
  ⟨.mul 450 459, B ⟨460, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨461, by decide⟩⟩,
  ⟨.copy 461, B ⟨462, by decide⟩⟩,
  ⟨.rational (B ⟨47, by decide⟩).lo, B ⟨463, by decide⟩⟩,
  ⟨.copy 463, B ⟨464, by decide⟩⟩,
  ⟨.rational (1), B ⟨465, by decide⟩⟩,
  ⟨.copy 465, B ⟨466, by decide⟩⟩,
  ⟨.realPower 464 462 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨467, by decide⟩⟩,
  ⟨.realPower 466 462 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨468, by decide⟩⟩,
  ⟨.negate 468, B ⟨469, by decide⟩⟩,
  ⟨.add 467 469, B ⟨470, by decide⟩⟩,
  ⟨.rational (1), B ⟨471, by decide⟩⟩,
  ⟨.copy 471, B ⟨472, by decide⟩⟩,
  ⟨.negate 472, B ⟨473, by decide⟩⟩,
  ⟨.add 462 473, B ⟨474, by decide⟩⟩,
  ⟨.realPower 466 474 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨475, by decide⟩⟩,
  ⟨.mul 462 475, B ⟨476, by decide⟩⟩,
  ⟨.negate 466, B ⟨477, by decide⟩⟩,
  ⟨.add 464 477, B ⟨478, by decide⟩⟩,
  ⟨.mul 476 478, B ⟨479, by decide⟩⟩,
  ⟨.negate 479, B ⟨480, by decide⟩⟩,
  ⟨.add 470 480, B ⟨481, by decide⟩⟩,
  ⟨.negate 466, B ⟨482, by decide⟩⟩,
  ⟨.add 464 482, B ⟨483, by decide⟩⟩,
  ⟨.square 483, B ⟨484, by decide⟩⟩,
  ⟨.mul 462 484, B ⟨485, by decide⟩⟩,
  ⟨.rational (1), B ⟨486, by decide⟩⟩,
  ⟨.copy 486, B ⟨487, by decide⟩⟩,
  ⟨.divide 487 485, B ⟨488, by decide⟩⟩,
  ⟨.mul 481 488, B ⟨489, by decide⟩⟩,
  ⟨.mul 380 489, B ⟨490, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨491, by decide⟩⟩,
  ⟨.copy 491, B ⟨492, by decide⟩⟩,
  ⟨.rational (1), B ⟨493, by decide⟩⟩,
  ⟨.copy 493, B ⟨494, by decide⟩⟩,
  ⟨.negate 494, B ⟨495, by decide⟩⟩,
  ⟨.add 492 495, B ⟨496, by decide⟩⟩,
  ⟨.rational (1), B ⟨497, by decide⟩⟩,
  ⟨.copy 497, B ⟨498, by decide⟩⟩,
  ⟨.divide 498 496, B ⟨499, by decide⟩⟩,
  ⟨.mul 490 499, B ⟨500, by decide⟩⟩,
  ⟨.negate 500, B ⟨501, by decide⟩⟩,
  ⟨.add 460 501, B ⟨502, by decide⟩⟩,
  ⟨.mul 421 502, B ⟨503, by decide⟩⟩,
  ⟨.minimum 417 503, B ⟨504, by decide⟩⟩,
  ⟨.mul 385 504, B ⟨505, by decide⟩⟩,
  ⟨.endpoint 22 false, B ⟨506, by decide⟩⟩,
  ⟨.rational (B ⟨22, by decide⟩).lo, B ⟨507, by decide⟩⟩,
  ⟨.copy 507, B ⟨508, by decide⟩⟩,
  ⟨.rational (1), B ⟨509, by decide⟩⟩,
  ⟨.copy 509, B ⟨510, by decide⟩⟩,
  ⟨.negate 380, B ⟨511, by decide⟩⟩,
  ⟨.add 510 511, B ⟨512, by decide⟩⟩,
  ⟨.rational (2), B ⟨513, by decide⟩⟩,
  ⟨.copy 513, B ⟨514, by decide⟩⟩,
  ⟨.negate 514, B ⟨515, by decide⟩⟩,
  ⟨.add 0 515, B ⟨516, by decide⟩⟩,
  ⟨.mul 380 516, B ⟨517, by decide⟩⟩,
  ⟨.rational (2), B ⟨518, by decide⟩⟩,
  ⟨.copy 518, B ⟨519, by decide⟩⟩,
  ⟨.negate 517, B ⟨520, by decide⟩⟩,
  ⟨.add 519 520, B ⟨521, by decide⟩⟩,
  ⟨.rational (1), B ⟨522, by decide⟩⟩,
  ⟨.copy 522, B ⟨523, by decide⟩⟩,
  ⟨.negate 523, B ⟨524, by decide⟩⟩,
  ⟨.add 0 524, B ⟨525, by decide⟩⟩,
  ⟨.negate 380, B ⟨526, by decide⟩⟩,
  ⟨.add 525 526, B ⟨527, by decide⟩⟩,
  ⟨.rational (2), B ⟨528, by decide⟩⟩,
  ⟨.copy 528, B ⟨529, by decide⟩⟩,
  ⟨.negate 529, B ⟨530, by decide⟩⟩,
  ⟨.add 0 530, B ⟨531, by decide⟩⟩,
  ⟨.realPower 508 531 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨532, by decide⟩⟩,
  ⟨.mul 527 532, B ⟨533, by decide⟩⟩,
  ⟨.rational (1), B ⟨534, by decide⟩⟩,
  ⟨.copy 534, B ⟨535, by decide⟩⟩,
  ⟨.divide 535 0, B ⟨536, by decide⟩⟩,
  ⟨.mul 533 536, B ⟨537, by decide⟩⟩,
  ⟨.rational (1), B ⟨538, by decide⟩⟩,
  ⟨.copy 538, B ⟨539, by decide⟩⟩,
  ⟨.negate 539, B ⟨540, by decide⟩⟩,
  ⟨.add 0 540, B ⟨541, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨542, by decide⟩⟩,
  ⟨.copy 542, B ⟨543, by decide⟩⟩,
  ⟨.rational (1), B ⟨544, by decide⟩⟩,
  ⟨.copy 544, B ⟨545, by decide⟩⟩,
  ⟨.rational (B ⟨22, by decide⟩).lo, B ⟨546, by decide⟩⟩,
  ⟨.copy 546, B ⟨547, by decide⟩⟩,
  ⟨.realPower 545 543 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨548, by decide⟩⟩,
  ⟨.realPower 547 543 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨549, by decide⟩⟩,
  ⟨.negate 549, B ⟨550, by decide⟩⟩,
  ⟨.add 548 550, B ⟨551, by decide⟩⟩,
  ⟨.rational (1), B ⟨552, by decide⟩⟩,
  ⟨.copy 552, B ⟨553, by decide⟩⟩,
  ⟨.negate 553, B ⟨554, by decide⟩⟩,
  ⟨.add 543 554, B ⟨555, by decide⟩⟩,
  ⟨.realPower 547 555 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨556, by decide⟩⟩,
  ⟨.mul 543 556, B ⟨557, by decide⟩⟩,
  ⟨.negate 547, B ⟨558, by decide⟩⟩,
  ⟨.add 545 558, B ⟨559, by decide⟩⟩,
  ⟨.mul 557 559, B ⟨560, by decide⟩⟩,
  ⟨.negate 560, B ⟨561, by decide⟩⟩,
  ⟨.add 551 561, B ⟨562, by decide⟩⟩,
  ⟨.negate 547, B ⟨563, by decide⟩⟩,
  ⟨.add 545 563, B ⟨564, by decide⟩⟩,
  ⟨.square 564, B ⟨565, by decide⟩⟩,
  ⟨.mul 543 565, B ⟨566, by decide⟩⟩,
  ⟨.rational (1), B ⟨567, by decide⟩⟩,
  ⟨.copy 567, B ⟨568, by decide⟩⟩,
  ⟨.divide 568 566, B ⟨569, by decide⟩⟩,
  ⟨.mul 562 569, B ⟨570, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨571, by decide⟩⟩,
  ⟨.copy 571, B ⟨572, by decide⟩⟩,
  ⟨.rational (1), B ⟨573, by decide⟩⟩,
  ⟨.copy 573, B ⟨574, by decide⟩⟩,
  ⟨.negate 574, B ⟨575, by decide⟩⟩,
  ⟨.add 572 575, B ⟨576, by decide⟩⟩,
  ⟨.rational (1), B ⟨577, by decide⟩⟩,
  ⟨.copy 577, B ⟨578, by decide⟩⟩,
  ⟨.divide 578 576, B ⟨579, by decide⟩⟩,
  ⟨.mul 570 579, B ⟨580, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨581, by decide⟩⟩,
  ⟨.copy 581, B ⟨582, by decide⟩⟩,
  ⟨.rational (B ⟨22, by decide⟩).lo, B ⟨583, by decide⟩⟩,
  ⟨.copy 583, B ⟨584, by decide⟩⟩,
  ⟨.rational (1), B ⟨585, by decide⟩⟩,
  ⟨.copy 585, B ⟨586, by decide⟩⟩,
  ⟨.realPower 584 582 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨587, by decide⟩⟩,
  ⟨.realPower 586 582 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨588, by decide⟩⟩,
  ⟨.negate 588, B ⟨589, by decide⟩⟩,
  ⟨.add 587 589, B ⟨590, by decide⟩⟩,
  ⟨.rational (1), B ⟨591, by decide⟩⟩,
  ⟨.copy 591, B ⟨592, by decide⟩⟩,
  ⟨.negate 592, B ⟨593, by decide⟩⟩,
  ⟨.add 582 593, B ⟨594, by decide⟩⟩,
  ⟨.realPower 586 594 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨595, by decide⟩⟩,
  ⟨.mul 582 595, B ⟨596, by decide⟩⟩,
  ⟨.negate 586, B ⟨597, by decide⟩⟩,
  ⟨.add 584 597, B ⟨598, by decide⟩⟩,
  ⟨.mul 596 598, B ⟨599, by decide⟩⟩,
  ⟨.negate 599, B ⟨600, by decide⟩⟩,
  ⟨.add 590 600, B ⟨601, by decide⟩⟩,
  ⟨.negate 586, B ⟨602, by decide⟩⟩,
  ⟨.add 584 602, B ⟨603, by decide⟩⟩,
  ⟨.square 603, B ⟨604, by decide⟩⟩,
  ⟨.mul 582 604, B ⟨605, by decide⟩⟩,
  ⟨.rational (1), B ⟨606, by decide⟩⟩,
  ⟨.copy 606, B ⟨607, by decide⟩⟩,
  ⟨.divide 607 605, B ⟨608, by decide⟩⟩,
  ⟨.mul 601 608, B ⟨609, by decide⟩⟩,
  ⟨.mul 380 609, B ⟨610, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨611, by decide⟩⟩,
  ⟨.copy 611, B ⟨612, by decide⟩⟩,
  ⟨.rational (1), B ⟨613, by decide⟩⟩,
  ⟨.copy 613, B ⟨614, by decide⟩⟩,
  ⟨.negate 614, B ⟨615, by decide⟩⟩,
  ⟨.add 612 615, B ⟨616, by decide⟩⟩,
  ⟨.rational (1), B ⟨617, by decide⟩⟩,
  ⟨.copy 617, B ⟨618, by decide⟩⟩,
  ⟨.divide 618 616, B ⟨619, by decide⟩⟩,
  ⟨.mul 610 619, B ⟨620, by decide⟩⟩,
  ⟨.negate 620, B ⟨621, by decide⟩⟩,
  ⟨.add 580 621, B ⟨622, by decide⟩⟩,
  ⟨.mul 541 622, B ⟨623, by decide⟩⟩,
  ⟨.minimum 537 623, B ⟨624, by decide⟩⟩,
  ⟨.mul 385 624, B ⟨625, by decide⟩⟩,
  ⟨.copy 103, B ⟨626, by decide⟩⟩,
  ⟨.endpoint 11 false, B ⟨627, by decide⟩⟩,
  ⟨.rational (B ⟨11, by decide⟩).lo, B ⟨628, by decide⟩⟩,
  ⟨.copy 628, B ⟨629, by decide⟩⟩,
  ⟨.rational (1), B ⟨630, by decide⟩⟩,
  ⟨.copy 630, B ⟨631, by decide⟩⟩,
  ⟨.negate 626, B ⟨632, by decide⟩⟩,
  ⟨.add 631 632, B ⟨633, by decide⟩⟩,
  ⟨.rational (2), B ⟨634, by decide⟩⟩,
  ⟨.copy 634, B ⟨635, by decide⟩⟩,
  ⟨.negate 635, B ⟨636, by decide⟩⟩,
  ⟨.add 0 636, B ⟨637, by decide⟩⟩,
  ⟨.mul 626 637, B ⟨638, by decide⟩⟩,
  ⟨.rational (2), B ⟨639, by decide⟩⟩,
  ⟨.copy 639, B ⟨640, by decide⟩⟩,
  ⟨.negate 638, B ⟨641, by decide⟩⟩,
  ⟨.add 640 641, B ⟨642, by decide⟩⟩,
  ⟨.rational (1), B ⟨643, by decide⟩⟩,
  ⟨.copy 643, B ⟨644, by decide⟩⟩,
  ⟨.negate 644, B ⟨645, by decide⟩⟩,
  ⟨.add 0 645, B ⟨646, by decide⟩⟩,
  ⟨.negate 626, B ⟨647, by decide⟩⟩,
  ⟨.add 646 647, B ⟨648, by decide⟩⟩,
  ⟨.rational (2), B ⟨649, by decide⟩⟩,
  ⟨.copy 649, B ⟨650, by decide⟩⟩,
  ⟨.negate 650, B ⟨651, by decide⟩⟩,
  ⟨.add 0 651, B ⟨652, by decide⟩⟩,
  ⟨.realPower 629 652 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨653, by decide⟩⟩,
  ⟨.mul 648 653, B ⟨654, by decide⟩⟩,
  ⟨.rational (1), B ⟨655, by decide⟩⟩,
  ⟨.copy 655, B ⟨656, by decide⟩⟩,
  ⟨.divide 656 0, B ⟨657, by decide⟩⟩,
  ⟨.mul 654 657, B ⟨658, by decide⟩⟩,
  ⟨.rational (1), B ⟨659, by decide⟩⟩,
  ⟨.copy 659, B ⟨660, by decide⟩⟩,
  ⟨.negate 660, B ⟨661, by decide⟩⟩,
  ⟨.add 0 661, B ⟨662, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨663, by decide⟩⟩,
  ⟨.copy 663, B ⟨664, by decide⟩⟩,
  ⟨.rational (1), B ⟨665, by decide⟩⟩,
  ⟨.copy 665, B ⟨666, by decide⟩⟩,
  ⟨.rational (B ⟨11, by decide⟩).lo, B ⟨667, by decide⟩⟩,
  ⟨.copy 667, B ⟨668, by decide⟩⟩,
  ⟨.realPower 666 664 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨669, by decide⟩⟩,
  ⟨.realPower 668 664 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨670, by decide⟩⟩,
  ⟨.negate 670, B ⟨671, by decide⟩⟩,
  ⟨.add 669 671, B ⟨672, by decide⟩⟩,
  ⟨.rational (1), B ⟨673, by decide⟩⟩,
  ⟨.copy 673, B ⟨674, by decide⟩⟩,
  ⟨.negate 674, B ⟨675, by decide⟩⟩,
  ⟨.add 664 675, B ⟨676, by decide⟩⟩,
  ⟨.realPower 668 676 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨677, by decide⟩⟩,
  ⟨.mul 664 677, B ⟨678, by decide⟩⟩,
  ⟨.negate 668, B ⟨679, by decide⟩⟩,
  ⟨.add 666 679, B ⟨680, by decide⟩⟩,
  ⟨.mul 678 680, B ⟨681, by decide⟩⟩,
  ⟨.negate 681, B ⟨682, by decide⟩⟩,
  ⟨.add 672 682, B ⟨683, by decide⟩⟩,
  ⟨.negate 668, B ⟨684, by decide⟩⟩,
  ⟨.add 666 684, B ⟨685, by decide⟩⟩,
  ⟨.square 685, B ⟨686, by decide⟩⟩,
  ⟨.mul 664 686, B ⟨687, by decide⟩⟩,
  ⟨.rational (1), B ⟨688, by decide⟩⟩,
  ⟨.copy 688, B ⟨689, by decide⟩⟩,
  ⟨.divide 689 687, B ⟨690, by decide⟩⟩,
  ⟨.mul 683 690, B ⟨691, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).hi, B ⟨692, by decide⟩⟩,
  ⟨.copy 692, B ⟨693, by decide⟩⟩,
  ⟨.rational (1), B ⟨694, by decide⟩⟩,
  ⟨.copy 694, B ⟨695, by decide⟩⟩,
  ⟨.negate 695, B ⟨696, by decide⟩⟩,
  ⟨.add 693 696, B ⟨697, by decide⟩⟩,
  ⟨.rational (1), B ⟨698, by decide⟩⟩,
  ⟨.copy 698, B ⟨699, by decide⟩⟩,
  ⟨.divide 699 697, B ⟨700, by decide⟩⟩,
  ⟨.mul 691 700, B ⟨701, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨702, by decide⟩⟩,
  ⟨.copy 702, B ⟨703, by decide⟩⟩,
  ⟨.rational (B ⟨11, by decide⟩).lo, B ⟨704, by decide⟩⟩,
  ⟨.copy 704, B ⟨705, by decide⟩⟩,
  ⟨.rational (1), B ⟨706, by decide⟩⟩,
  ⟨.copy 706, B ⟨707, by decide⟩⟩,
  ⟨.realPower 705 703 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨708, by decide⟩⟩,
  ⟨.realPower 707 703 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨709, by decide⟩⟩,
  ⟨.negate 709, B ⟨710, by decide⟩⟩,
  ⟨.add 708 710, B ⟨711, by decide⟩⟩,
  ⟨.rational (1), B ⟨712, by decide⟩⟩,
  ⟨.copy 712, B ⟨713, by decide⟩⟩,
  ⟨.negate 713, B ⟨714, by decide⟩⟩,
  ⟨.add 703 714, B ⟨715, by decide⟩⟩,
  ⟨.realPower 707 715 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨716, by decide⟩⟩,
  ⟨.mul 703 716, B ⟨717, by decide⟩⟩,
  ⟨.negate 707, B ⟨718, by decide⟩⟩,
  ⟨.add 705 718, B ⟨719, by decide⟩⟩,
  ⟨.mul 717 719, B ⟨720, by decide⟩⟩,
  ⟨.negate 720, B ⟨721, by decide⟩⟩,
  ⟨.add 711 721, B ⟨722, by decide⟩⟩,
  ⟨.negate 707, B ⟨723, by decide⟩⟩,
  ⟨.add 705 723, B ⟨724, by decide⟩⟩,
  ⟨.square 724, B ⟨725, by decide⟩⟩,
  ⟨.mul 703 725, B ⟨726, by decide⟩⟩,
  ⟨.rational (1), B ⟨727, by decide⟩⟩,
  ⟨.copy 727, B ⟨728, by decide⟩⟩,
  ⟨.divide 728 726, B ⟨729, by decide⟩⟩,
  ⟨.mul 722 729, B ⟨730, by decide⟩⟩,
  ⟨.mul 626 730, B ⟨731, by decide⟩⟩,
  ⟨.rational (B ⟨0, by decide⟩).lo, B ⟨732, by decide⟩⟩,
  ⟨.copy 732, B ⟨733, by decide⟩⟩,
  ⟨.rational (1), B ⟨734, by decide⟩⟩,
  ⟨.copy 734, B ⟨735, by decide⟩⟩,
  ⟨.negate 735, B ⟨736, by decide⟩⟩,
  ⟨.add 733 736, B ⟨737, by decide⟩⟩,
  ⟨.rational (1), B ⟨738, by decide⟩⟩,
  ⟨.copy 738, B ⟨739, by decide⟩⟩,
  ⟨.divide 739 737, B ⟨740, by decide⟩⟩,
  ⟨.mul 731 740, B ⟨741, by decide⟩⟩,
  ⟨.negate 741, B ⟨742, by decide⟩⟩,
  ⟨.add 701 742, B ⟨743, by decide⟩⟩,
  ⟨.mul 662 743, B ⟨744, by decide⟩⟩,
  ⟨.minimum 658 744, B ⟨745, by decide⟩⟩,
  ⟨.mul 2 745, B ⟨746, by decide⟩⟩,
  ⟨.endpoint 253 false, B ⟨747, by decide⟩⟩,
  ⟨.endpoint 505 false, B ⟨748, by decide⟩⟩,
  ⟨.minimum 747 748, B ⟨749, by decide⟩⟩,
  ⟨.endpoint 373 false, B ⟨750, by decide⟩⟩,
  ⟨.endpoint 625 false, B ⟨751, by decide⟩⟩,
  ⟨.minimum 750 751, B ⟨752, by decide⟩⟩,
  ⟨.endpoint 746 false, B ⟨753, by decide⟩⟩]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def skeleton (B : Fin 754 → RatBounds) (thetaQ : ℚ) : List Node :=
  (ProjectedCoefficientTemplate.skeleton (prefixBounds B) thetaQ).take 121 ++ tailNodes B
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v121 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v122 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v103 (prefixBounds B) thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v123 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v122 B thetaQ p tau mu) * (EndpointNormalizedModel541.v56 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v124 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v104 (prefixBounds B) thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v125 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v126 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v125 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v127 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v126 B thetaQ p tau mu) / (v124 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v128 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v123 B thetaQ p tau mu) * (v127 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v129 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v104 (prefixBounds B) thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v130 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v131 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v130 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v132 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v131 B thetaQ p tau mu) / (v129 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v133 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v102 p tau mu) * (v132 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v134 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v135 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v136 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v135 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v137 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v138 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v137 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v139 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v128 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v140 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v138 B thetaQ p tau mu) + (v139 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v141 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v142 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v141 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v143 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v142 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v144 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v143 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v145 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v128 B thetaQ p tau mu) * (v144 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v146 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v147 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v146 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v148 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v145 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v149 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v147 B thetaQ p tau mu) + (v148 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v150 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v151 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v150 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v152 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v151 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v153 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v152 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v154 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v128 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v155 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v153 B thetaQ p tau mu) + (v154 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v156 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v157 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v156 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v158 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v157 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v159 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v158 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v160 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v136 B thetaQ p tau mu) ^ (v159 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v161 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v155 B thetaQ p tau mu) * (v160 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v162 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v163 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v162 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v164 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v163 B thetaQ p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v165 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v161 B thetaQ p tau mu) * (v164 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v166 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v167 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v166 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v168 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v167 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v169 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v168 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v170 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v171 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v170 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v172 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v173 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v172 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v174 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v175 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v174 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v176 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v173 B thetaQ p tau mu) ^ (v171 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v177 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v175 B thetaQ p tau mu) ^ (v171 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v178 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v177 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v179 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v176 B thetaQ p tau mu) + (v178 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v180 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v181 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v180 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v182 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v181 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v183 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v171 B thetaQ p tau mu) + (v182 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v184 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v175 B thetaQ p tau mu) ^ (v183 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v185 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v171 B thetaQ p tau mu) * (v184 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v186 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v175 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v187 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v173 B thetaQ p tau mu) + (v186 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v188 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v185 B thetaQ p tau mu) * (v187 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v189 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v188 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v190 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v179 B thetaQ p tau mu) + (v189 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v191 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v175 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v192 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v173 B thetaQ p tau mu) + (v191 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v193 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v192 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v194 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v171 B thetaQ p tau mu) * (v193 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v195 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v196 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v195 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v197 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v196 B thetaQ p tau mu) / (v194 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v198 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v190 B thetaQ p tau mu) * (v197 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v199 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v200 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v199 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v201 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v202 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v201 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v203 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v202 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v204 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v200 B thetaQ p tau mu) + (v203 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v205 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v206 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v205 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v207 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v206 B thetaQ p tau mu) / (v204 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v208 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v198 B thetaQ p tau mu) * (v207 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v209 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v210 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v209 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v211 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v212 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v211 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v213 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v214 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v213 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v215 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v212 B thetaQ p tau mu) ^ (v210 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v216 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v214 B thetaQ p tau mu) ^ (v210 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v217 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v216 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v218 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v215 B thetaQ p tau mu) + (v217 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v219 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v220 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v219 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v221 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v220 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v222 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v210 B thetaQ p tau mu) + (v221 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v223 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v214 B thetaQ p tau mu) ^ (v222 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v224 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v210 B thetaQ p tau mu) * (v223 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v225 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v214 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v226 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v212 B thetaQ p tau mu) + (v225 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v227 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v224 B thetaQ p tau mu) * (v226 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v228 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v227 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v229 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v218 B thetaQ p tau mu) + (v228 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v230 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v214 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v231 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v212 B thetaQ p tau mu) + (v230 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v232 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v231 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v233 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v210 B thetaQ p tau mu) * (v232 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v234 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v235 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v234 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v236 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v235 B thetaQ p tau mu) / (v233 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v237 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v229 B thetaQ p tau mu) * (v236 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v238 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v128 B thetaQ p tau mu) * (v237 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v239 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v240 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v239 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v241 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v242 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v241 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v243 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v242 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v244 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v240 B thetaQ p tau mu) + (v243 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v245 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v246 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v245 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v247 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v246 B thetaQ p tau mu) / (v244 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v248 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v238 B thetaQ p tau mu) * (v247 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v249 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v248 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v250 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v208 B thetaQ p tau mu) + (v249 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v251 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v169 B thetaQ p tau mu) * (v250 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v252 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v165 B thetaQ p tau mu) (v251 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v253 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v133 B thetaQ p tau mu) * (v252 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v254 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨22, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v255 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨22, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v256 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v255 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v257 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v258 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v257 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v259 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v128 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v260 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v258 B thetaQ p tau mu) + (v259 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v261 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v262 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v261 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v263 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v262 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v264 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v263 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v265 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v128 B thetaQ p tau mu) * (v264 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v266 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v267 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v266 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v268 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v265 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v269 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v267 B thetaQ p tau mu) + (v268 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v270 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v271 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v270 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v272 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v271 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v273 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v272 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v274 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v128 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v275 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v273 B thetaQ p tau mu) + (v274 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v276 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v277 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v276 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v278 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v277 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v279 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v278 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v280 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v256 B thetaQ p tau mu) ^ (v279 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v281 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v275 B thetaQ p tau mu) * (v280 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v282 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v283 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v282 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v284 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v283 B thetaQ p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v285 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v281 B thetaQ p tau mu) * (v284 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v286 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v287 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v286 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v288 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v287 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v289 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v288 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v290 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v291 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v290 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v292 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v293 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v292 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v294 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨22, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v295 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v294 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v296 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v293 B thetaQ p tau mu) ^ (v291 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v297 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v295 B thetaQ p tau mu) ^ (v291 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v298 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v297 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v299 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v296 B thetaQ p tau mu) + (v298 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v300 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v301 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v300 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v302 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v301 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v303 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v291 B thetaQ p tau mu) + (v302 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v304 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v295 B thetaQ p tau mu) ^ (v303 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v305 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v291 B thetaQ p tau mu) * (v304 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v306 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v295 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v307 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v293 B thetaQ p tau mu) + (v306 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v308 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v305 B thetaQ p tau mu) * (v307 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v309 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v308 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v310 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v299 B thetaQ p tau mu) + (v309 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v311 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v295 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v312 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v293 B thetaQ p tau mu) + (v311 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v313 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v312 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v314 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v291 B thetaQ p tau mu) * (v313 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v315 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v316 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v315 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v317 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v316 B thetaQ p tau mu) / (v314 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v318 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v310 B thetaQ p tau mu) * (v317 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v319 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v320 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v319 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v321 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v322 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v321 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v323 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v322 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v324 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v320 B thetaQ p tau mu) + (v323 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v325 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v326 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v325 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v327 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v326 B thetaQ p tau mu) / (v324 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v328 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v318 B thetaQ p tau mu) * (v327 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v329 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v330 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v329 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v331 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨22, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v332 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v331 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v333 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v334 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v333 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v335 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v332 B thetaQ p tau mu) ^ (v330 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v336 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v334 B thetaQ p tau mu) ^ (v330 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v337 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v336 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v338 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v335 B thetaQ p tau mu) + (v337 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v339 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v340 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v339 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v341 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v340 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v342 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v330 B thetaQ p tau mu) + (v341 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v343 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v334 B thetaQ p tau mu) ^ (v342 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v344 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v330 B thetaQ p tau mu) * (v343 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v345 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v334 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v346 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v332 B thetaQ p tau mu) + (v345 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v347 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v344 B thetaQ p tau mu) * (v346 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v348 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v347 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v349 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v338 B thetaQ p tau mu) + (v348 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v350 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v334 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v351 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v332 B thetaQ p tau mu) + (v350 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v352 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v351 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v353 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v330 B thetaQ p tau mu) * (v352 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v354 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v355 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v354 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v356 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v355 B thetaQ p tau mu) / (v353 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v357 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v349 B thetaQ p tau mu) * (v356 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v358 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v128 B thetaQ p tau mu) * (v357 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v359 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v360 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v359 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v361 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v362 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v361 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v363 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v362 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v364 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v360 B thetaQ p tau mu) + (v363 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v365 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v366 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v365 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v367 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v366 B thetaQ p tau mu) / (v364 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v368 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v358 B thetaQ p tau mu) * (v367 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v369 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v368 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v370 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v328 B thetaQ p tau mu) + (v369 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v371 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v289 B thetaQ p tau mu) * (v370 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v372 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v285 B thetaQ p tau mu) (v371 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v373 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v133 B thetaQ p tau mu) * (v372 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v374 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v103 (prefixBounds B) thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v375 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v374 B thetaQ p tau mu) * (EndpointNormalizedModel541.v56 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v376 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v121 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v377 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v378 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v377 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v379 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v378 B thetaQ p tau mu) / (v376 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v380 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v375 B thetaQ p tau mu) * (v379 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v381 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v121 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v382 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v383 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v382 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v384 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v383 B thetaQ p tau mu) / (v381 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v385 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v102 p tau mu) * (v384 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v386 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v387 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v388 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v387 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v389 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v390 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v389 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v391 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v380 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v392 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v390 B thetaQ p tau mu) + (v391 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v393 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v394 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v393 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v395 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v394 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v396 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v395 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v397 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v380 B thetaQ p tau mu) * (v396 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v398 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v399 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v398 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v400 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v397 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v401 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v399 B thetaQ p tau mu) + (v400 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v402 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v403 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v402 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v404 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v403 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v405 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v404 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v406 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v380 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v407 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v405 B thetaQ p tau mu) + (v406 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v408 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v409 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v408 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v410 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v409 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v411 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v410 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v412 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v388 B thetaQ p tau mu) ^ (v411 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v413 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v407 B thetaQ p tau mu) * (v412 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v414 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v415 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v414 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v416 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v415 B thetaQ p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v417 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v413 B thetaQ p tau mu) * (v416 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v418 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v419 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v418 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v420 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v419 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v421 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v420 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v422 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v423 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v422 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v424 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v425 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v424 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v426 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v427 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v426 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v428 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v425 B thetaQ p tau mu) ^ (v423 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v429 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v427 B thetaQ p tau mu) ^ (v423 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v430 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v429 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v431 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v428 B thetaQ p tau mu) + (v430 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v432 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v433 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v432 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v434 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v433 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v435 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v423 B thetaQ p tau mu) + (v434 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v436 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v427 B thetaQ p tau mu) ^ (v435 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v437 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v423 B thetaQ p tau mu) * (v436 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v438 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v427 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v439 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v425 B thetaQ p tau mu) + (v438 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v440 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v437 B thetaQ p tau mu) * (v439 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v441 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v440 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v442 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v431 B thetaQ p tau mu) + (v441 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v443 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v427 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v444 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v425 B thetaQ p tau mu) + (v443 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v445 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v444 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v446 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v423 B thetaQ p tau mu) * (v445 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v447 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v448 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v447 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v449 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v448 B thetaQ p tau mu) / (v446 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v450 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v442 B thetaQ p tau mu) * (v449 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v451 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v452 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v451 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v453 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v454 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v453 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v455 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v454 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v456 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v452 B thetaQ p tau mu) + (v455 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v457 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v458 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v457 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v459 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v458 B thetaQ p tau mu) / (v456 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v460 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v450 B thetaQ p tau mu) * (v459 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v461 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v462 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v461 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v463 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨47, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v464 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v463 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v465 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v466 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v465 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v467 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v464 B thetaQ p tau mu) ^ (v462 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v468 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v466 B thetaQ p tau mu) ^ (v462 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v469 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v468 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v470 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v467 B thetaQ p tau mu) + (v469 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v471 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v472 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v471 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v473 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v472 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v474 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v462 B thetaQ p tau mu) + (v473 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v475 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v466 B thetaQ p tau mu) ^ (v474 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v476 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v462 B thetaQ p tau mu) * (v475 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v477 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v466 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v478 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v464 B thetaQ p tau mu) + (v477 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v479 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v476 B thetaQ p tau mu) * (v478 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v480 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v479 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v481 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v470 B thetaQ p tau mu) + (v480 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v482 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v466 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v483 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v464 B thetaQ p tau mu) + (v482 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v484 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v483 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v485 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v462 B thetaQ p tau mu) * (v484 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v486 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v487 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v486 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v488 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v487 B thetaQ p tau mu) / (v485 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v489 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v481 B thetaQ p tau mu) * (v488 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v490 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v380 B thetaQ p tau mu) * (v489 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v491 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v492 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v491 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v493 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v494 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v493 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v495 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v494 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v496 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v492 B thetaQ p tau mu) + (v495 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v497 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v498 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v497 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v499 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v498 B thetaQ p tau mu) / (v496 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v500 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v490 B thetaQ p tau mu) * (v499 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v501 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v500 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v502 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v460 B thetaQ p tau mu) + (v501 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v503 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v421 B thetaQ p tau mu) * (v502 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v504 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v417 B thetaQ p tau mu) (v503 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v505 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v385 B thetaQ p tau mu) * (v504 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v506 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨22, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v507 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨22, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v508 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v507 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v509 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v510 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v509 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v511 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v380 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v512 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v510 B thetaQ p tau mu) + (v511 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v513 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v514 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v513 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v515 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v514 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v516 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v515 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v517 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v380 B thetaQ p tau mu) * (v516 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v518 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v519 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v518 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v520 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v517 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v521 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v519 B thetaQ p tau mu) + (v520 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v522 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v523 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v522 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v524 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v523 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v525 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v524 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v526 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v380 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v527 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v525 B thetaQ p tau mu) + (v526 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v528 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v529 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v528 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v530 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v529 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v531 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v530 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v532 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v508 B thetaQ p tau mu) ^ (v531 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v533 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v527 B thetaQ p tau mu) * (v532 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v534 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v535 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v534 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v536 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v535 B thetaQ p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v537 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v533 B thetaQ p tau mu) * (v536 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v538 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v539 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v538 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v540 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v539 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v541 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v540 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v542 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v543 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v542 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v544 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v545 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v544 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v546 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨22, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v547 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v546 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v548 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v545 B thetaQ p tau mu) ^ (v543 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v549 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v547 B thetaQ p tau mu) ^ (v543 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v550 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v549 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v551 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v548 B thetaQ p tau mu) + (v550 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v552 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v553 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v552 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v554 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v553 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v555 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v543 B thetaQ p tau mu) + (v554 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v556 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v547 B thetaQ p tau mu) ^ (v555 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v557 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v543 B thetaQ p tau mu) * (v556 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v558 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v547 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v559 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v545 B thetaQ p tau mu) + (v558 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v560 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v557 B thetaQ p tau mu) * (v559 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v561 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v560 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v562 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v551 B thetaQ p tau mu) + (v561 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v563 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v547 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v564 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v545 B thetaQ p tau mu) + (v563 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v565 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v564 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v566 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v543 B thetaQ p tau mu) * (v565 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v567 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v568 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v567 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v569 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v568 B thetaQ p tau mu) / (v566 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v570 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v562 B thetaQ p tau mu) * (v569 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v571 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v572 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v571 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v573 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v574 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v573 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v575 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v574 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v576 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v572 B thetaQ p tau mu) + (v575 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v577 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v578 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v577 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v579 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v578 B thetaQ p tau mu) / (v576 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v580 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v570 B thetaQ p tau mu) * (v579 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v581 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v582 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v581 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v583 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨22, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v584 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v583 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v585 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v586 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v585 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v587 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v584 B thetaQ p tau mu) ^ (v582 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v588 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v586 B thetaQ p tau mu) ^ (v582 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v589 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v588 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v590 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v587 B thetaQ p tau mu) + (v589 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v591 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v592 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v591 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v593 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v592 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v594 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v582 B thetaQ p tau mu) + (v593 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v595 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v586 B thetaQ p tau mu) ^ (v594 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v596 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v582 B thetaQ p tau mu) * (v595 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v597 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v586 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v598 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v584 B thetaQ p tau mu) + (v597 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v599 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v596 B thetaQ p tau mu) * (v598 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v600 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v599 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v601 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v590 B thetaQ p tau mu) + (v600 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v602 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v586 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v603 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v584 B thetaQ p tau mu) + (v602 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v604 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v603 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v605 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v582 B thetaQ p tau mu) * (v604 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v606 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v607 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v606 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v608 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v607 B thetaQ p tau mu) / (v605 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v609 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v601 B thetaQ p tau mu) * (v608 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v610 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v380 B thetaQ p tau mu) * (v609 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v611 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v612 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v611 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v613 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v614 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v613 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v615 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v614 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v616 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v612 B thetaQ p tau mu) + (v615 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v617 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v618 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v617 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v619 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v618 B thetaQ p tau mu) / (v616 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v620 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v610 B thetaQ p tau mu) * (v619 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v621 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v620 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v622 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v580 B thetaQ p tau mu) + (v621 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v623 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v541 B thetaQ p tau mu) * (v622 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v624 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v537 B thetaQ p tau mu) (v623 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v625 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v385 B thetaQ p tau mu) * (v624 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v626 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v103 (prefixBounds B) thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v627 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨11, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v628 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨11, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v629 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v628 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v630 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v631 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v630 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v632 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v626 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v633 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v631 B thetaQ p tau mu) + (v632 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v634 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v635 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v634 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v636 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v635 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v637 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v636 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v638 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v626 B thetaQ p tau mu) * (v637 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v639 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v640 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v639 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v641 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v638 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v642 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v640 B thetaQ p tau mu) + (v641 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v643 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v644 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v643 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v645 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v644 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v646 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v645 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v647 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v626 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v648 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v646 B thetaQ p tau mu) + (v647 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v649 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v650 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v649 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v651 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v650 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v652 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v651 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v653 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v629 B thetaQ p tau mu) ^ (v652 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v654 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v648 B thetaQ p tau mu) * (v653 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v655 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v656 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v655 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v657 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v656 B thetaQ p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v658 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v654 B thetaQ p tau mu) * (v657 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v659 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v660 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v659 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v661 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v660 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v662 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v661 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v663 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v664 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v663 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v665 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v666 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v665 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v667 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨11, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v668 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v667 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v669 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v666 B thetaQ p tau mu) ^ (v664 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v670 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v668 B thetaQ p tau mu) ^ (v664 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v671 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v670 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v672 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v669 B thetaQ p tau mu) + (v671 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v673 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v674 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v673 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v675 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v674 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v676 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v664 B thetaQ p tau mu) + (v675 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v677 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v668 B thetaQ p tau mu) ^ (v676 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v678 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v664 B thetaQ p tau mu) * (v677 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v679 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v668 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v680 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v666 B thetaQ p tau mu) + (v679 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v681 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v678 B thetaQ p tau mu) * (v680 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v682 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v681 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v683 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v672 B thetaQ p tau mu) + (v682 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v684 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v668 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v685 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v666 B thetaQ p tau mu) + (v684 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v686 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v685 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v687 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v664 B thetaQ p tau mu) * (v686 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v688 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v689 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v688 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v690 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v689 B thetaQ p tau mu) / (v687 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v691 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v683 B thetaQ p tau mu) * (v690 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v692 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v693 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v692 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v694 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v695 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v694 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v696 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v695 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v697 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v693 B thetaQ p tau mu) + (v696 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v698 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v699 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v698 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v700 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v699 B thetaQ p tau mu) / (v697 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v701 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v691 B thetaQ p tau mu) * (v700 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v702 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v703 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v702 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v704 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨11, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v705 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v704 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v706 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v707 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v706 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v708 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v705 B thetaQ p tau mu) ^ (v703 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v709 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v707 B thetaQ p tau mu) ^ (v703 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v710 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v709 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v711 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v708 B thetaQ p tau mu) + (v710 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v712 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v713 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v712 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v714 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v713 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v715 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v703 B thetaQ p tau mu) + (v714 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v716 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v707 B thetaQ p tau mu) ^ (v715 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v717 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v703 B thetaQ p tau mu) * (v716 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v718 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v707 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v719 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v705 B thetaQ p tau mu) + (v718 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v720 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v717 B thetaQ p tau mu) * (v719 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v721 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v720 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v722 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v711 B thetaQ p tau mu) + (v721 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v723 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v707 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v724 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v705 B thetaQ p tau mu) + (v723 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v725 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v724 B thetaQ p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v726 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v703 B thetaQ p tau mu) * (v725 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v727 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v728 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v727 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v729 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v728 B thetaQ p tau mu) / (v726 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v730 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v722 B thetaQ p tau mu) * (v729 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v731 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v626 B thetaQ p tau mu) * (v730 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v732 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨0, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v733 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v732 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v734 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v735 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v734 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v736 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v735 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v737 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v733 B thetaQ p tau mu) + (v736 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v738 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v739 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v738 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v740 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v739 B thetaQ p tau mu) / (v737 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v741 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v731 B thetaQ p tau mu) * (v740 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v742 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := -(v741 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v743 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v701 B thetaQ p tau mu) + (v742 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v744 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (v662 B thetaQ p tau mu) * (v743 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v745 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v658 B thetaQ p tau mu) (v744 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v746 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v2 p tau mu) * (v745 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v747 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨253, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v748 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨505, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v749 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v747 B thetaQ p tau mu) (v748 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v750 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨373, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v751 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨625, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v752 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := min (v750 B thetaQ p tau mu) (v751 B thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v753 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨746, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def values (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : List ℝ := ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu), (v196 B thetaQ p tau mu), (v197 B thetaQ p tau mu), (v198 B thetaQ p tau mu), (v199 B thetaQ p tau mu), (v200 B thetaQ p tau mu), (v201 B thetaQ p tau mu), (v202 B thetaQ p tau mu), (v203 B thetaQ p tau mu), (v204 B thetaQ p tau mu), (v205 B thetaQ p tau mu), (v206 B thetaQ p tau mu), (v207 B thetaQ p tau mu), (v208 B thetaQ p tau mu), (v209 B thetaQ p tau mu), (v210 B thetaQ p tau mu), (v211 B thetaQ p tau mu), (v212 B thetaQ p tau mu), (v213 B thetaQ p tau mu), (v214 B thetaQ p tau mu), (v215 B thetaQ p tau mu), (v216 B thetaQ p tau mu), (v217 B thetaQ p tau mu), (v218 B thetaQ p tau mu), (v219 B thetaQ p tau mu), (v220 B thetaQ p tau mu), (v221 B thetaQ p tau mu), (v222 B thetaQ p tau mu), (v223 B thetaQ p tau mu), (v224 B thetaQ p tau mu), (v225 B thetaQ p tau mu), (v226 B thetaQ p tau mu), (v227 B thetaQ p tau mu), (v228 B thetaQ p tau mu), (v229 B thetaQ p tau mu), (v230 B thetaQ p tau mu), (v231 B thetaQ p tau mu), (v232 B thetaQ p tau mu), (v233 B thetaQ p tau mu), (v234 B thetaQ p tau mu), (v235 B thetaQ p tau mu), (v236 B thetaQ p tau mu), (v237 B thetaQ p tau mu), (v238 B thetaQ p tau mu), (v239 B thetaQ p tau mu), (v240 B thetaQ p tau mu), (v241 B thetaQ p tau mu), (v242 B thetaQ p tau mu), (v243 B thetaQ p tau mu), (v244 B thetaQ p tau mu), (v245 B thetaQ p tau mu), (v246 B thetaQ p tau mu), (v247 B thetaQ p tau mu), (v248 B thetaQ p tau mu), (v249 B thetaQ p tau mu), (v250 B thetaQ p tau mu), (v251 B thetaQ p tau mu), (v252 B thetaQ p tau mu), (v253 B thetaQ p tau mu), (v254 B thetaQ p tau mu), (v255 B thetaQ p tau mu), (v256 B thetaQ p tau mu), (v257 B thetaQ p tau mu), (v258 B thetaQ p tau mu), (v259 B thetaQ p tau mu), (v260 B thetaQ p tau mu), (v261 B thetaQ p tau mu), (v262 B thetaQ p tau mu), (v263 B thetaQ p tau mu), (v264 B thetaQ p tau mu), (v265 B thetaQ p tau mu), (v266 B thetaQ p tau mu), (v267 B thetaQ p tau mu), (v268 B thetaQ p tau mu), (v269 B thetaQ p tau mu), (v270 B thetaQ p tau mu), (v271 B thetaQ p tau mu), (v272 B thetaQ p tau mu), (v273 B thetaQ p tau mu), (v274 B thetaQ p tau mu), (v275 B thetaQ p tau mu), (v276 B thetaQ p tau mu), (v277 B thetaQ p tau mu), (v278 B thetaQ p tau mu), (v279 B thetaQ p tau mu), (v280 B thetaQ p tau mu), (v281 B thetaQ p tau mu), (v282 B thetaQ p tau mu), (v283 B thetaQ p tau mu), (v284 B thetaQ p tau mu), (v285 B thetaQ p tau mu), (v286 B thetaQ p tau mu), (v287 B thetaQ p tau mu), (v288 B thetaQ p tau mu), (v289 B thetaQ p tau mu), (v290 B thetaQ p tau mu), (v291 B thetaQ p tau mu), (v292 B thetaQ p tau mu), (v293 B thetaQ p tau mu), (v294 B thetaQ p tau mu), (v295 B thetaQ p tau mu), (v296 B thetaQ p tau mu), (v297 B thetaQ p tau mu), (v298 B thetaQ p tau mu), (v299 B thetaQ p tau mu), (v300 B thetaQ p tau mu), (v301 B thetaQ p tau mu), (v302 B thetaQ p tau mu), (v303 B thetaQ p tau mu), (v304 B thetaQ p tau mu), (v305 B thetaQ p tau mu), (v306 B thetaQ p tau mu), (v307 B thetaQ p tau mu), (v308 B thetaQ p tau mu), (v309 B thetaQ p tau mu), (v310 B thetaQ p tau mu), (v311 B thetaQ p tau mu), (v312 B thetaQ p tau mu), (v313 B thetaQ p tau mu), (v314 B thetaQ p tau mu), (v315 B thetaQ p tau mu), (v316 B thetaQ p tau mu), (v317 B thetaQ p tau mu), (v318 B thetaQ p tau mu), (v319 B thetaQ p tau mu), (v320 B thetaQ p tau mu), (v321 B thetaQ p tau mu), (v322 B thetaQ p tau mu), (v323 B thetaQ p tau mu), (v324 B thetaQ p tau mu), (v325 B thetaQ p tau mu), (v326 B thetaQ p tau mu), (v327 B thetaQ p tau mu), (v328 B thetaQ p tau mu), (v329 B thetaQ p tau mu), (v330 B thetaQ p tau mu), (v331 B thetaQ p tau mu), (v332 B thetaQ p tau mu), (v333 B thetaQ p tau mu), (v334 B thetaQ p tau mu), (v335 B thetaQ p tau mu), (v336 B thetaQ p tau mu), (v337 B thetaQ p tau mu), (v338 B thetaQ p tau mu), (v339 B thetaQ p tau mu), (v340 B thetaQ p tau mu), (v341 B thetaQ p tau mu), (v342 B thetaQ p tau mu), (v343 B thetaQ p tau mu), (v344 B thetaQ p tau mu), (v345 B thetaQ p tau mu), (v346 B thetaQ p tau mu), (v347 B thetaQ p tau mu), (v348 B thetaQ p tau mu), (v349 B thetaQ p tau mu), (v350 B thetaQ p tau mu), (v351 B thetaQ p tau mu), (v352 B thetaQ p tau mu), (v353 B thetaQ p tau mu), (v354 B thetaQ p tau mu), (v355 B thetaQ p tau mu), (v356 B thetaQ p tau mu), (v357 B thetaQ p tau mu), (v358 B thetaQ p tau mu), (v359 B thetaQ p tau mu), (v360 B thetaQ p tau mu), (v361 B thetaQ p tau mu), (v362 B thetaQ p tau mu), (v363 B thetaQ p tau mu), (v364 B thetaQ p tau mu), (v365 B thetaQ p tau mu), (v366 B thetaQ p tau mu), (v367 B thetaQ p tau mu), (v368 B thetaQ p tau mu), (v369 B thetaQ p tau mu), (v370 B thetaQ p tau mu), (v371 B thetaQ p tau mu), (v372 B thetaQ p tau mu), (v373 B thetaQ p tau mu), (v374 B thetaQ p tau mu), (v375 B thetaQ p tau mu), (v376 B thetaQ p tau mu), (v377 B thetaQ p tau mu), (v378 B thetaQ p tau mu), (v379 B thetaQ p tau mu), (v380 B thetaQ p tau mu), (v381 B thetaQ p tau mu), (v382 B thetaQ p tau mu), (v383 B thetaQ p tau mu), (v384 B thetaQ p tau mu), (v385 B thetaQ p tau mu), (v386 B thetaQ p tau mu), (v387 B thetaQ p tau mu), (v388 B thetaQ p tau mu), (v389 B thetaQ p tau mu), (v390 B thetaQ p tau mu), (v391 B thetaQ p tau mu), (v392 B thetaQ p tau mu), (v393 B thetaQ p tau mu), (v394 B thetaQ p tau mu), (v395 B thetaQ p tau mu), (v396 B thetaQ p tau mu), (v397 B thetaQ p tau mu), (v398 B thetaQ p tau mu), (v399 B thetaQ p tau mu), (v400 B thetaQ p tau mu), (v401 B thetaQ p tau mu), (v402 B thetaQ p tau mu), (v403 B thetaQ p tau mu), (v404 B thetaQ p tau mu), (v405 B thetaQ p tau mu), (v406 B thetaQ p tau mu), (v407 B thetaQ p tau mu), (v408 B thetaQ p tau mu), (v409 B thetaQ p tau mu), (v410 B thetaQ p tau mu), (v411 B thetaQ p tau mu), (v412 B thetaQ p tau mu), (v413 B thetaQ p tau mu), (v414 B thetaQ p tau mu), (v415 B thetaQ p tau mu), (v416 B thetaQ p tau mu), (v417 B thetaQ p tau mu), (v418 B thetaQ p tau mu), (v419 B thetaQ p tau mu), (v420 B thetaQ p tau mu), (v421 B thetaQ p tau mu), (v422 B thetaQ p tau mu), (v423 B thetaQ p tau mu), (v424 B thetaQ p tau mu), (v425 B thetaQ p tau mu), (v426 B thetaQ p tau mu), (v427 B thetaQ p tau mu), (v428 B thetaQ p tau mu), (v429 B thetaQ p tau mu), (v430 B thetaQ p tau mu), (v431 B thetaQ p tau mu), (v432 B thetaQ p tau mu), (v433 B thetaQ p tau mu), (v434 B thetaQ p tau mu), (v435 B thetaQ p tau mu), (v436 B thetaQ p tau mu), (v437 B thetaQ p tau mu), (v438 B thetaQ p tau mu), (v439 B thetaQ p tau mu), (v440 B thetaQ p tau mu), (v441 B thetaQ p tau mu), (v442 B thetaQ p tau mu), (v443 B thetaQ p tau mu), (v444 B thetaQ p tau mu), (v445 B thetaQ p tau mu), (v446 B thetaQ p tau mu), (v447 B thetaQ p tau mu), (v448 B thetaQ p tau mu), (v449 B thetaQ p tau mu), (v450 B thetaQ p tau mu), (v451 B thetaQ p tau mu), (v452 B thetaQ p tau mu), (v453 B thetaQ p tau mu), (v454 B thetaQ p tau mu), (v455 B thetaQ p tau mu), (v456 B thetaQ p tau mu), (v457 B thetaQ p tau mu), (v458 B thetaQ p tau mu), (v459 B thetaQ p tau mu), (v460 B thetaQ p tau mu), (v461 B thetaQ p tau mu), (v462 B thetaQ p tau mu), (v463 B thetaQ p tau mu), (v464 B thetaQ p tau mu), (v465 B thetaQ p tau mu), (v466 B thetaQ p tau mu), (v467 B thetaQ p tau mu), (v468 B thetaQ p tau mu), (v469 B thetaQ p tau mu), (v470 B thetaQ p tau mu), (v471 B thetaQ p tau mu), (v472 B thetaQ p tau mu), (v473 B thetaQ p tau mu), (v474 B thetaQ p tau mu), (v475 B thetaQ p tau mu), (v476 B thetaQ p tau mu), (v477 B thetaQ p tau mu), (v478 B thetaQ p tau mu), (v479 B thetaQ p tau mu), (v480 B thetaQ p tau mu), (v481 B thetaQ p tau mu), (v482 B thetaQ p tau mu), (v483 B thetaQ p tau mu), (v484 B thetaQ p tau mu), (v485 B thetaQ p tau mu), (v486 B thetaQ p tau mu), (v487 B thetaQ p tau mu), (v488 B thetaQ p tau mu), (v489 B thetaQ p tau mu), (v490 B thetaQ p tau mu), (v491 B thetaQ p tau mu), (v492 B thetaQ p tau mu), (v493 B thetaQ p tau mu), (v494 B thetaQ p tau mu), (v495 B thetaQ p tau mu), (v496 B thetaQ p tau mu), (v497 B thetaQ p tau mu), (v498 B thetaQ p tau mu), (v499 B thetaQ p tau mu), (v500 B thetaQ p tau mu), (v501 B thetaQ p tau mu), (v502 B thetaQ p tau mu), (v503 B thetaQ p tau mu), (v504 B thetaQ p tau mu), (v505 B thetaQ p tau mu), (v506 B thetaQ p tau mu), (v507 B thetaQ p tau mu), (v508 B thetaQ p tau mu), (v509 B thetaQ p tau mu), (v510 B thetaQ p tau mu), (v511 B thetaQ p tau mu), (v512 B thetaQ p tau mu), (v513 B thetaQ p tau mu), (v514 B thetaQ p tau mu), (v515 B thetaQ p tau mu), (v516 B thetaQ p tau mu), (v517 B thetaQ p tau mu), (v518 B thetaQ p tau mu), (v519 B thetaQ p tau mu), (v520 B thetaQ p tau mu), (v521 B thetaQ p tau mu), (v522 B thetaQ p tau mu), (v523 B thetaQ p tau mu), (v524 B thetaQ p tau mu), (v525 B thetaQ p tau mu), (v526 B thetaQ p tau mu), (v527 B thetaQ p tau mu), (v528 B thetaQ p tau mu), (v529 B thetaQ p tau mu), (v530 B thetaQ p tau mu), (v531 B thetaQ p tau mu), (v532 B thetaQ p tau mu), (v533 B thetaQ p tau mu), (v534 B thetaQ p tau mu), (v535 B thetaQ p tau mu), (v536 B thetaQ p tau mu), (v537 B thetaQ p tau mu), (v538 B thetaQ p tau mu), (v539 B thetaQ p tau mu), (v540 B thetaQ p tau mu), (v541 B thetaQ p tau mu), (v542 B thetaQ p tau mu), (v543 B thetaQ p tau mu), (v544 B thetaQ p tau mu), (v545 B thetaQ p tau mu), (v546 B thetaQ p tau mu), (v547 B thetaQ p tau mu), (v548 B thetaQ p tau mu), (v549 B thetaQ p tau mu), (v550 B thetaQ p tau mu), (v551 B thetaQ p tau mu), (v552 B thetaQ p tau mu), (v553 B thetaQ p tau mu), (v554 B thetaQ p tau mu), (v555 B thetaQ p tau mu), (v556 B thetaQ p tau mu), (v557 B thetaQ p tau mu), (v558 B thetaQ p tau mu), (v559 B thetaQ p tau mu), (v560 B thetaQ p tau mu), (v561 B thetaQ p tau mu), (v562 B thetaQ p tau mu), (v563 B thetaQ p tau mu), (v564 B thetaQ p tau mu), (v565 B thetaQ p tau mu), (v566 B thetaQ p tau mu), (v567 B thetaQ p tau mu), (v568 B thetaQ p tau mu), (v569 B thetaQ p tau mu), (v570 B thetaQ p tau mu), (v571 B thetaQ p tau mu), (v572 B thetaQ p tau mu), (v573 B thetaQ p tau mu), (v574 B thetaQ p tau mu), (v575 B thetaQ p tau mu), (v576 B thetaQ p tau mu), (v577 B thetaQ p tau mu), (v578 B thetaQ p tau mu), (v579 B thetaQ p tau mu), (v580 B thetaQ p tau mu), (v581 B thetaQ p tau mu), (v582 B thetaQ p tau mu), (v583 B thetaQ p tau mu), (v584 B thetaQ p tau mu), (v585 B thetaQ p tau mu), (v586 B thetaQ p tau mu), (v587 B thetaQ p tau mu), (v588 B thetaQ p tau mu), (v589 B thetaQ p tau mu), (v590 B thetaQ p tau mu), (v591 B thetaQ p tau mu), (v592 B thetaQ p tau mu), (v593 B thetaQ p tau mu), (v594 B thetaQ p tau mu), (v595 B thetaQ p tau mu), (v596 B thetaQ p tau mu), (v597 B thetaQ p tau mu), (v598 B thetaQ p tau mu), (v599 B thetaQ p tau mu), (v600 B thetaQ p tau mu), (v601 B thetaQ p tau mu), (v602 B thetaQ p tau mu), (v603 B thetaQ p tau mu), (v604 B thetaQ p tau mu), (v605 B thetaQ p tau mu), (v606 B thetaQ p tau mu), (v607 B thetaQ p tau mu), (v608 B thetaQ p tau mu), (v609 B thetaQ p tau mu), (v610 B thetaQ p tau mu), (v611 B thetaQ p tau mu), (v612 B thetaQ p tau mu), (v613 B thetaQ p tau mu), (v614 B thetaQ p tau mu), (v615 B thetaQ p tau mu), (v616 B thetaQ p tau mu), (v617 B thetaQ p tau mu), (v618 B thetaQ p tau mu), (v619 B thetaQ p tau mu), (v620 B thetaQ p tau mu), (v621 B thetaQ p tau mu), (v622 B thetaQ p tau mu), (v623 B thetaQ p tau mu), (v624 B thetaQ p tau mu), (v625 B thetaQ p tau mu), (v626 B thetaQ p tau mu), (v627 B thetaQ p tau mu), (v628 B thetaQ p tau mu), (v629 B thetaQ p tau mu), (v630 B thetaQ p tau mu), (v631 B thetaQ p tau mu), (v632 B thetaQ p tau mu), (v633 B thetaQ p tau mu), (v634 B thetaQ p tau mu), (v635 B thetaQ p tau mu), (v636 B thetaQ p tau mu), (v637 B thetaQ p tau mu), (v638 B thetaQ p tau mu), (v639 B thetaQ p tau mu), (v640 B thetaQ p tau mu), (v641 B thetaQ p tau mu), (v642 B thetaQ p tau mu), (v643 B thetaQ p tau mu), (v644 B thetaQ p tau mu), (v645 B thetaQ p tau mu), (v646 B thetaQ p tau mu), (v647 B thetaQ p tau mu), (v648 B thetaQ p tau mu), (v649 B thetaQ p tau mu), (v650 B thetaQ p tau mu), (v651 B thetaQ p tau mu), (v652 B thetaQ p tau mu), (v653 B thetaQ p tau mu), (v654 B thetaQ p tau mu), (v655 B thetaQ p tau mu), (v656 B thetaQ p tau mu), (v657 B thetaQ p tau mu), (v658 B thetaQ p tau mu), (v659 B thetaQ p tau mu), (v660 B thetaQ p tau mu), (v661 B thetaQ p tau mu), (v662 B thetaQ p tau mu), (v663 B thetaQ p tau mu), (v664 B thetaQ p tau mu), (v665 B thetaQ p tau mu), (v666 B thetaQ p tau mu), (v667 B thetaQ p tau mu), (v668 B thetaQ p tau mu), (v669 B thetaQ p tau mu), (v670 B thetaQ p tau mu), (v671 B thetaQ p tau mu), (v672 B thetaQ p tau mu), (v673 B thetaQ p tau mu), (v674 B thetaQ p tau mu), (v675 B thetaQ p tau mu), (v676 B thetaQ p tau mu), (v677 B thetaQ p tau mu), (v678 B thetaQ p tau mu), (v679 B thetaQ p tau mu), (v680 B thetaQ p tau mu), (v681 B thetaQ p tau mu), (v682 B thetaQ p tau mu), (v683 B thetaQ p tau mu), (v684 B thetaQ p tau mu), (v685 B thetaQ p tau mu), (v686 B thetaQ p tau mu), (v687 B thetaQ p tau mu), (v688 B thetaQ p tau mu), (v689 B thetaQ p tau mu), (v690 B thetaQ p tau mu), (v691 B thetaQ p tau mu), (v692 B thetaQ p tau mu), (v693 B thetaQ p tau mu), (v694 B thetaQ p tau mu), (v695 B thetaQ p tau mu), (v696 B thetaQ p tau mu), (v697 B thetaQ p tau mu), (v698 B thetaQ p tau mu), (v699 B thetaQ p tau mu), (v700 B thetaQ p tau mu), (v701 B thetaQ p tau mu), (v702 B thetaQ p tau mu), (v703 B thetaQ p tau mu), (v704 B thetaQ p tau mu), (v705 B thetaQ p tau mu), (v706 B thetaQ p tau mu), (v707 B thetaQ p tau mu), (v708 B thetaQ p tau mu), (v709 B thetaQ p tau mu), (v710 B thetaQ p tau mu), (v711 B thetaQ p tau mu), (v712 B thetaQ p tau mu), (v713 B thetaQ p tau mu), (v714 B thetaQ p tau mu), (v715 B thetaQ p tau mu), (v716 B thetaQ p tau mu), (v717 B thetaQ p tau mu), (v718 B thetaQ p tau mu), (v719 B thetaQ p tau mu), (v720 B thetaQ p tau mu), (v721 B thetaQ p tau mu), (v722 B thetaQ p tau mu), (v723 B thetaQ p tau mu), (v724 B thetaQ p tau mu), (v725 B thetaQ p tau mu), (v726 B thetaQ p tau mu), (v727 B thetaQ p tau mu), (v728 B thetaQ p tau mu), (v729 B thetaQ p tau mu), (v730 B thetaQ p tau mu), (v731 B thetaQ p tau mu), (v732 B thetaQ p tau mu), (v733 B thetaQ p tau mu), (v734 B thetaQ p tau mu), (v735 B thetaQ p tau mu), (v736 B thetaQ p tau mu), (v737 B thetaQ p tau mu), (v738 B thetaQ p tau mu), (v739 B thetaQ p tau mu), (v740 B thetaQ p tau mu), (v741 B thetaQ p tau mu), (v742 B thetaQ p tau mu), (v743 B thetaQ p tau mu), (v744 B thetaQ p tau mu), (v745 B thetaQ p tau mu), (v746 B thetaQ p tau mu), (v747 B thetaQ p tau mu), (v748 B thetaQ p tau mu), (v749 B thetaQ p tau mu), (v750 B thetaQ p tau mu), (v751 B thetaQ p tau mu), (v752 B thetaQ p tau mu), (v753 B thetaQ p tau mu)])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate


