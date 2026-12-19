-- Prove2me | Definitions.hex_29.hex_06.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointTemplate
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointTemplate
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T10:42:37.021251+00:00
-- url     : https://prove2.me/theorems/2906d8b7-7bbc-5444-9313-609956693311
-- title:
--   Frozen data: ProjectedEndpointTemplate
-- statement:
--   The exact original required data declarations. Unexported data helpers are private; no capstone is included.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ProjectedEndpointTemplate.lean; Git blob d8dab9a3d1a1c73d9ceff0fa04a03ee59b1d0d96; source SHA-256 626ad587acefaf5724521f3e7df0ff72fe73341797da193f5583459b689b750e; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def prefixBounds (B : Fin 830 → RatBounds) (i : Fin 503) : RatBounds := B ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def tailNodes (B : Fin 830 → RatBounds) (Dq : ℚ) : List Node := [
  ⟨.rational (3 / 10), B ⟨503, by decide⟩⟩,
  ⟨.rational (17 / 25), B ⟨504, by decide⟩⟩,
  ⟨.rational (2), B ⟨505, by decide⟩⟩,
  ⟨.copy 505, B ⟨506, by decide⟩⟩,
  ⟨.rational (1), B ⟨507, by decide⟩⟩,
  ⟨.copy 507, B ⟨508, by decide⟩⟩,
  ⟨.rational (1), B ⟨509, by decide⟩⟩,
  ⟨.copy 509, B ⟨510, by decide⟩⟩,
  ⟨.divide 510 0, B ⟨511, by decide⟩⟩,
  ⟨.mul 508 511, B ⟨512, by decide⟩⟩,
  ⟨.realPower 506 512 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨513, by decide⟩⟩,
  ⟨.rational (1), B ⟨514, by decide⟩⟩,
  ⟨.copy 514, B ⟨515, by decide⟩⟩,
  ⟨.negate 515, B ⟨516, by decide⟩⟩,
  ⟨.add 0 516, B ⟨517, by decide⟩⟩,
  ⟨.copy 503, B ⟨518, by decide⟩⟩,
  ⟨.realPower 518 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨519, by decide⟩⟩,
  ⟨.rational (1), B ⟨520, by decide⟩⟩,
  ⟨.copy 520, B ⟨521, by decide⟩⟩,
  ⟨.negate 519, B ⟨522, by decide⟩⟩,
  ⟨.add 521 522, B ⟨523, by decide⟩⟩,
  ⟨.rational (1), B ⟨524, by decide⟩⟩,
  ⟨.copy 524, B ⟨525, by decide⟩⟩,
  ⟨.rational (1), B ⟨526, by decide⟩⟩,
  ⟨.copy 526, B ⟨527, by decide⟩⟩,
  ⟨.divide 527 0, B ⟨528, by decide⟩⟩,
  ⟨.mul 525 528, B ⟨529, by decide⟩⟩,
  ⟨.realPower 523 529 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨530, by decide⟩⟩,
  ⟨.copy 503, B ⟨531, by decide⟩⟩,
  ⟨.rational (1), B ⟨532, by decide⟩⟩,
  ⟨.copy 532, B ⟨533, by decide⟩⟩,
  ⟨.divide 533 530, B ⟨534, by decide⟩⟩,
  ⟨.mul 531 534, B ⟨535, by decide⟩⟩,
  ⟨.mul 513 32, B ⟨536, by decide⟩⟩,
  ⟨.negate 536, B ⟨537, by decide⟩⟩,
  ⟨.add 535 537, B ⟨538, by decide⟩⟩,
  ⟨.rational (7 / 4), B ⟨539, by decide⟩⟩,
  ⟨.square 517, B ⟨540, by decide⟩⟩,
  ⟨.copy 539, B ⟨541, by decide⟩⟩,
  ⟨.mul 541 540, B ⟨542, by decide⟩⟩,
  ⟨.rational (2), B ⟨543, by decide⟩⟩,
  ⟨.copy 543, B ⟨544, by decide⟩⟩,
  ⟨.negate 544, B ⟨545, by decide⟩⟩,
  ⟨.add 0 545, B ⟨546, by decide⟩⟩,
  ⟨.realPower 32 546 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨547, by decide⟩⟩,
  ⟨.mul 542 547, B ⟨548, by decide⟩⟩,
  ⟨.rational (1), B ⟨549, by decide⟩⟩,
  ⟨.copy 549, B ⟨550, by decide⟩⟩,
  ⟨.divide 550 0, B ⟨551, by decide⟩⟩,
  ⟨.mul 548 551, B ⟨552, by decide⟩⟩,
  ⟨.rational (2), B ⟨553, by decide⟩⟩,
  ⟨.copy 553, B ⟨554, by decide⟩⟩,
  ⟨.rational (1), B ⟨555, by decide⟩⟩,
  ⟨.copy 555, B ⟨556, by decide⟩⟩,
  ⟨.divide 556 554, B ⟨557, by decide⟩⟩,
  ⟨.mul 517 557, B ⟨558, by decide⟩⟩,
  ⟨.rational (2), B ⟨559, by decide⟩⟩,
  ⟨.copy 559, B ⟨560, by decide⟩⟩,
  ⟨.mul 560 32, B ⟨561, by decide⟩⟩,
  ⟨.add 561 535, B ⟨562, by decide⟩⟩,
  ⟨.rational (3), B ⟨563, by decide⟩⟩,
  ⟨.copy 563, B ⟨564, by decide⟩⟩,
  ⟨.rational (1), B ⟨565, by decide⟩⟩,
  ⟨.copy 565, B ⟨566, by decide⟩⟩,
  ⟨.divide 566 564, B ⟨567, by decide⟩⟩,
  ⟨.mul 562 567, B ⟨568, by decide⟩⟩,
  ⟨.rational (2), B ⟨569, by decide⟩⟩,
  ⟨.copy 569, B ⟨570, by decide⟩⟩,
  ⟨.negate 570, B ⟨571, by decide⟩⟩,
  ⟨.add 0 571, B ⟨572, by decide⟩⟩,
  ⟨.realPower 568 572 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨573, by decide⟩⟩,
  ⟨.mul 558 573, B ⟨574, by decide⟩⟩,
  ⟨.maximum 552 574, B ⟨575, by decide⟩⟩,
  ⟨.rational (2), B ⟨576, by decide⟩⟩,
  ⟨.copy 576, B ⟨577, by decide⟩⟩,
  ⟨.mul 577 0, B ⟨578, by decide⟩⟩,
  ⟨.rational (1), B ⟨579, by decide⟩⟩,
  ⟨.copy 579, B ⟨580, by decide⟩⟩,
  ⟨.negate 580, B ⟨581, by decide⟩⟩,
  ⟨.add 578 581, B ⟨582, by decide⟩⟩,
  ⟨.realPower 530 582 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨583, by decide⟩⟩,
  ⟨.mul 46 583, B ⟨584, by decide⟩⟩,
  ⟨.rational (1), B ⟨585, by decide⟩⟩,
  ⟨.copy 585, B ⟨586, by decide⟩⟩,
  ⟨.divide 586 584, B ⟨587, by decide⟩⟩,
  ⟨.mul 575 587, B ⟨588, by decide⟩⟩,
  ⟨.realPower 46 517 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨589, by decide⟩⟩,
  ⟨.copy 503, B ⟨590, by decide⟩⟩,
  ⟨.mul 589 590, B ⟨591, by decide⟩⟩,
  ⟨.rational (2), B ⟨592, by decide⟩⟩,
  ⟨.copy 592, B ⟨593, by decide⟩⟩,
  ⟨.mul 593 32, B ⟨594, by decide⟩⟩,
  ⟨.negate 594, B ⟨595, by decide⟩⟩,
  ⟨.add 591 595, B ⟨596, by decide⟩⟩,
  ⟨.mul 513 46, B ⟨597, by decide⟩⟩,
  ⟨.copy 503, B ⟨598, by decide⟩⟩,
  ⟨.realPower 598 517 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨599, by decide⟩⟩,
  ⟨.mul 597 599, B ⟨600, by decide⟩⟩,
  ⟨.realPower 32 517 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨601, by decide⟩⟩,
  ⟨.rational (2), B ⟨602, by decide⟩⟩,
  ⟨.copy 602, B ⟨603, by decide⟩⟩,
  ⟨.mul 603 601, B ⟨604, by decide⟩⟩,
  ⟨.negate 604, B ⟨605, by decide⟩⟩,
  ⟨.add 600 605, B ⟨606, by decide⟩⟩,
  ⟨.copy 503, B ⟨607, by decide⟩⟩,
  ⟨.realPower 607 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨608, by decide⟩⟩,
  ⟨.rational (1), B ⟨609, by decide⟩⟩,
  ⟨.copy 609, B ⟨610, by decide⟩⟩,
  ⟨.negate 608, B ⟨611, by decide⟩⟩,
  ⟨.add 610 611, B ⟨612, by decide⟩⟩,
  ⟨.rational (1), B ⟨613, by decide⟩⟩,
  ⟨.copy 613, B ⟨614, by decide⟩⟩,
  ⟨.rational (1), B ⟨615, by decide⟩⟩,
  ⟨.copy 615, B ⟨616, by decide⟩⟩,
  ⟨.divide 616 0, B ⟨617, by decide⟩⟩,
  ⟨.mul 614 617, B ⟨618, by decide⟩⟩,
  ⟨.realPower 612 618 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨619, by decide⟩⟩,
  ⟨.rational (1), B ⟨620, by decide⟩⟩,
  ⟨.copy 620, B ⟨621, by decide⟩⟩,
  ⟨.negate 619, B ⟨622, by decide⟩⟩,
  ⟨.add 621 622, B ⟨623, by decide⟩⟩,
  ⟨.mul 589 623, B ⟨624, by decide⟩⟩,
  ⟨.rational (1), B ⟨625, by decide⟩⟩,
  ⟨.copy 625, B ⟨626, by decide⟩⟩,
  ⟨.divide 626 608, B ⟨627, by decide⟩⟩,
  ⟨.mul 624 627, B ⟨628, by decide⟩⟩,
  ⟨.rational (1), B ⟨629, by decide⟩⟩,
  ⟨.copy 629, B ⟨630, by decide⟩⟩,
  ⟨.negate 589, B ⟨631, by decide⟩⟩,
  ⟨.add 630 631, B ⟨632, by decide⟩⟩,
  ⟨.rational (1), B ⟨633, by decide⟩⟩,
  ⟨.copy 633, B ⟨634, by decide⟩⟩,
  ⟨.divide 634 608, B ⟨635, by decide⟩⟩,
  ⟨.mul 632 635, B ⟨636, by decide⟩⟩,
  ⟨.add 628 636, B ⟨637, by decide⟩⟩,
  ⟨.mul 32 46, B ⟨638, by decide⟩⟩,
  ⟨.rational (1), B ⟨639, by decide⟩⟩,
  ⟨.copy 639, B ⟨640, by decide⟩⟩,
  ⟨.divide 640 607, B ⟨641, by decide⟩⟩,
  ⟨.mul 638 641, B ⟨642, by decide⟩⟩,
  ⟨.realPower 642 517 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨643, by decide⟩⟩,
  ⟨.mul 32 619, B ⟨644, by decide⟩⟩,
  ⟨.rational (1), B ⟨645, by decide⟩⟩,
  ⟨.copy 645, B ⟨646, by decide⟩⟩,
  ⟨.divide 646 607, B ⟨647, by decide⟩⟩,
  ⟨.mul 644 647, B ⟨648, by decide⟩⟩,
  ⟨.realPower 619 517 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨649, by decide⟩⟩,
  ⟨.rational (1), B ⟨650, by decide⟩⟩,
  ⟨.copy 650, B ⟨651, by decide⟩⟩,
  ⟨.negate 649, B ⟨652, by decide⟩⟩,
  ⟨.add 651 652, B ⟨653, by decide⟩⟩,
  ⟨.mul 46 653, B ⟨654, by decide⟩⟩,
  ⟨.rational (1), B ⟨655, by decide⟩⟩,
  ⟨.copy 655, B ⟨656, by decide⟩⟩,
  ⟨.divide 656 608, B ⟨657, by decide⟩⟩,
  ⟨.mul 654 657, B ⟨658, by decide⟩⟩,
  ⟨.rational (1), B ⟨659, by decide⟩⟩,
  ⟨.copy 659, B ⟨660, by decide⟩⟩,
  ⟨.negate 46, B ⟨661, by decide⟩⟩,
  ⟨.add 660 661, B ⟨662, by decide⟩⟩,
  ⟨.rational (1), B ⟨663, by decide⟩⟩,
  ⟨.copy 663, B ⟨664, by decide⟩⟩,
  ⟨.divide 664 608, B ⟨665, by decide⟩⟩,
  ⟨.mul 662 665, B ⟨666, by decide⟩⟩,
  ⟨.add 658 666, B ⟨667, by decide⟩⟩,
  ⟨.mul 513 32, B ⟨668, by decide⟩⟩,
  ⟨.mul 668 46, B ⟨669, by decide⟩⟩,
  ⟨.rational (1), B ⟨670, by decide⟩⟩,
  ⟨.copy 670, B ⟨671, by decide⟩⟩,
  ⟨.divide 671 607, B ⟨672, by decide⟩⟩,
  ⟨.mul 669 672, B ⟨673, by decide⟩⟩,
  ⟨.negate 673, B ⟨674, by decide⟩⟩,
  ⟨.add 667 674, B ⟨675, by decide⟩⟩,
  ⟨.mul 513 648, B ⟨676, by decide⟩⟩,
  ⟨.rational (1), B ⟨677, by decide⟩⟩,
  ⟨.copy 677, B ⟨678, by decide⟩⟩,
  ⟨.negate 676, B ⟨679, by decide⟩⟩,
  ⟨.add 678 679, B ⟨680, by decide⟩⟩,
  ⟨.rational (2), B ⟨681, by decide⟩⟩,
  ⟨.copy 681, B ⟨682, by decide⟩⟩,
  ⟨.negate 682, B ⟨683, by decide⟩⟩,
  ⟨.add 0 683, B ⟨684, by decide⟩⟩,
  ⟨.realPower 607 684 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨685, by decide⟩⟩,
  ⟨.rational (1), B ⟨686, by decide⟩⟩,
  ⟨.copy 686, B ⟨687, by decide⟩⟩,
  ⟨.divide 687 675, B ⟨688, by decide⟩⟩,
  ⟨.mul 685 688, B ⟨689, by decide⟩⟩,
  ⟨.negate 643, B ⟨690, by decide⟩⟩,
  ⟨.add 637 690, B ⟨691, by decide⟩⟩,
  ⟨.square 691, B ⟨692, by decide⟩⟩,
  ⟨.mul 689 692, B ⟨693, by decide⟩⟩,
  ⟨.square 680, B ⟨694, by decide⟩⟩,
  ⟨.rational (1), B ⟨695, by decide⟩⟩,
  ⟨.copy 695, B ⟨696, by decide⟩⟩,
  ⟨.divide 696 694, B ⟨697, by decide⟩⟩,
  ⟨.mul 693 697, B ⟨698, by decide⟩⟩,
  ⟨.copy 504, B ⟨699, by decide⟩⟩,
  ⟨.realPower 699 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨700, by decide⟩⟩,
  ⟨.rational (1), B ⟨701, by decide⟩⟩,
  ⟨.copy 701, B ⟨702, by decide⟩⟩,
  ⟨.negate 700, B ⟨703, by decide⟩⟩,
  ⟨.add 702 703, B ⟨704, by decide⟩⟩,
  ⟨.rational (1), B ⟨705, by decide⟩⟩,
  ⟨.copy 705, B ⟨706, by decide⟩⟩,
  ⟨.rational (1), B ⟨707, by decide⟩⟩,
  ⟨.copy 707, B ⟨708, by decide⟩⟩,
  ⟨.divide 708 0, B ⟨709, by decide⟩⟩,
  ⟨.mul 706 709, B ⟨710, by decide⟩⟩,
  ⟨.realPower 704 710 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨711, by decide⟩⟩,
  ⟨.rational (1), B ⟨712, by decide⟩⟩,
  ⟨.copy 712, B ⟨713, by decide⟩⟩,
  ⟨.negate 711, B ⟨714, by decide⟩⟩,
  ⟨.add 713 714, B ⟨715, by decide⟩⟩,
  ⟨.mul 589 715, B ⟨716, by decide⟩⟩,
  ⟨.rational (1), B ⟨717, by decide⟩⟩,
  ⟨.copy 717, B ⟨718, by decide⟩⟩,
  ⟨.divide 718 700, B ⟨719, by decide⟩⟩,
  ⟨.mul 716 719, B ⟨720, by decide⟩⟩,
  ⟨.rational (1), B ⟨721, by decide⟩⟩,
  ⟨.copy 721, B ⟨722, by decide⟩⟩,
  ⟨.negate 589, B ⟨723, by decide⟩⟩,
  ⟨.add 722 723, B ⟨724, by decide⟩⟩,
  ⟨.rational (1), B ⟨725, by decide⟩⟩,
  ⟨.copy 725, B ⟨726, by decide⟩⟩,
  ⟨.divide 726 700, B ⟨727, by decide⟩⟩,
  ⟨.mul 724 727, B ⟨728, by decide⟩⟩,
  ⟨.add 720 728, B ⟨729, by decide⟩⟩,
  ⟨.mul 32 46, B ⟨730, by decide⟩⟩,
  ⟨.rational (1), B ⟨731, by decide⟩⟩,
  ⟨.copy 731, B ⟨732, by decide⟩⟩,
  ⟨.divide 732 699, B ⟨733, by decide⟩⟩,
  ⟨.mul 730 733, B ⟨734, by decide⟩⟩,
  ⟨.realPower 734 517 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨735, by decide⟩⟩,
  ⟨.mul 32 711, B ⟨736, by decide⟩⟩,
  ⟨.rational (1), B ⟨737, by decide⟩⟩,
  ⟨.copy 737, B ⟨738, by decide⟩⟩,
  ⟨.divide 738 699, B ⟨739, by decide⟩⟩,
  ⟨.mul 736 739, B ⟨740, by decide⟩⟩,
  ⟨.realPower 711 517 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨741, by decide⟩⟩,
  ⟨.rational (1), B ⟨742, by decide⟩⟩,
  ⟨.copy 742, B ⟨743, by decide⟩⟩,
  ⟨.negate 741, B ⟨744, by decide⟩⟩,
  ⟨.add 743 744, B ⟨745, by decide⟩⟩,
  ⟨.mul 46 745, B ⟨746, by decide⟩⟩,
  ⟨.rational (1), B ⟨747, by decide⟩⟩,
  ⟨.copy 747, B ⟨748, by decide⟩⟩,
  ⟨.divide 748 700, B ⟨749, by decide⟩⟩,
  ⟨.mul 746 749, B ⟨750, by decide⟩⟩,
  ⟨.rational (1), B ⟨751, by decide⟩⟩,
  ⟨.copy 751, B ⟨752, by decide⟩⟩,
  ⟨.negate 46, B ⟨753, by decide⟩⟩,
  ⟨.add 752 753, B ⟨754, by decide⟩⟩,
  ⟨.rational (1), B ⟨755, by decide⟩⟩,
  ⟨.copy 755, B ⟨756, by decide⟩⟩,
  ⟨.divide 756 700, B ⟨757, by decide⟩⟩,
  ⟨.mul 754 757, B ⟨758, by decide⟩⟩,
  ⟨.add 750 758, B ⟨759, by decide⟩⟩,
  ⟨.mul 513 32, B ⟨760, by decide⟩⟩,
  ⟨.mul 760 46, B ⟨761, by decide⟩⟩,
  ⟨.rational (1), B ⟨762, by decide⟩⟩,
  ⟨.copy 762, B ⟨763, by decide⟩⟩,
  ⟨.divide 763 699, B ⟨764, by decide⟩⟩,
  ⟨.mul 761 764, B ⟨765, by decide⟩⟩,
  ⟨.negate 765, B ⟨766, by decide⟩⟩,
  ⟨.add 759 766, B ⟨767, by decide⟩⟩,
  ⟨.mul 513 740, B ⟨768, by decide⟩⟩,
  ⟨.rational (1), B ⟨769, by decide⟩⟩,
  ⟨.copy 769, B ⟨770, by decide⟩⟩,
  ⟨.negate 768, B ⟨771, by decide⟩⟩,
  ⟨.add 770 771, B ⟨772, by decide⟩⟩,
  ⟨.rational (2), B ⟨773, by decide⟩⟩,
  ⟨.copy 773, B ⟨774, by decide⟩⟩,
  ⟨.negate 774, B ⟨775, by decide⟩⟩,
  ⟨.add 0 775, B ⟨776, by decide⟩⟩,
  ⟨.realPower 699 776 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨777, by decide⟩⟩,
  ⟨.rational (1), B ⟨778, by decide⟩⟩,
  ⟨.copy 778, B ⟨779, by decide⟩⟩,
  ⟨.divide 779 767, B ⟨780, by decide⟩⟩,
  ⟨.mul 777 780, B ⟨781, by decide⟩⟩,
  ⟨.negate 735, B ⟨782, by decide⟩⟩,
  ⟨.add 729 782, B ⟨783, by decide⟩⟩,
  ⟨.square 783, B ⟨784, by decide⟩⟩,
  ⟨.mul 781 784, B ⟨785, by decide⟩⟩,
  ⟨.square 772, B ⟨786, by decide⟩⟩,
  ⟨.rational (1), B ⟨787, by decide⟩⟩,
  ⟨.copy 787, B ⟨788, by decide⟩⟩,
  ⟨.divide 788 786, B ⟨789, by decide⟩⟩,
  ⟨.mul 785 789, B ⟨790, by decide⟩⟩,
  ⟨.maximum 698 790, B ⟨791, by decide⟩⟩,
  ⟨.rational Dq, B ⟨792, by decide⟩⟩,
  ⟨.rational (1), B ⟨793, by decide⟩⟩,
  ⟨.divide 793 498, B ⟨794, by decide⟩⟩,
  ⟨.endpoint 1 true, B ⟨795, by decide⟩⟩,
  ⟨.natPower 795 2, B ⟨796, by decide⟩⟩,
  ⟨.rational (2), B ⟨797, by decide⟩⟩,
  ⟨.mul 501 797, B ⟨798, by decide⟩⟩,
  ⟨.divide 796 798, B ⟨799, by decide⟩⟩,
  ⟨.add 794 799, B ⟨800, by decide⟩⟩,
  ⟨.sub 792 800, B ⟨801, by decide⟩⟩,
  ⟨.rational (2), B ⟨802, by decide⟩⟩,
  ⟨.mul 501 802, B ⟨803, by decide⟩⟩,
  ⟨.endpoint 74 true, B ⟨804, by decide⟩⟩,
  ⟨.natPower 804 2, B ⟨805, by decide⟩⟩,
  ⟨.divide 805 792, B ⟨806, by decide⟩⟩,
  ⟨.sub 803 806, B ⟨807, by decide⟩⟩,
  ⟨.rational (2), B ⟨808, by decide⟩⟩,
  ⟨.mul 792 808, B ⟨809, by decide⟩⟩,
  ⟨.rational (1), B ⟨810, by decide⟩⟩,
  ⟨.divide 810 809, B ⟨811, by decide⟩⟩,
  ⟨.rational (3 / 2), B ⟨812, by decide⟩⟩,
  ⟨.divide 812 502, B ⟨813, by decide⟩⟩,
  ⟨.rational (2), B ⟨814, by decide⟩⟩,
  ⟨.divide 814 807, B ⟨815, by decide⟩⟩,
  ⟨.add 813 815, B ⟨816, by decide⟩⟩,
  ⟨.rational (1), B ⟨817, by decide⟩⟩,
  ⟨.divide 817 816, B ⟨818, by decide⟩⟩,
  ⟨.minimum 811 818, B ⟨819, by decide⟩⟩,
  ⟨.rational (4), B ⟨820, by decide⟩⟩,
  ⟨.mul 103 820, B ⟨821, by decide⟩⟩,
  ⟨.endpoint 68 false, B ⟨822, by decide⟩⟩,
  ⟨.mul 821 822, B ⟨823, by decide⟩⟩,
  ⟨.mul 823 819, B ⟨824, by decide⟩⟩,
  ⟨.endpoint 588 true, B ⟨825, by decide⟩⟩,
  ⟨.sub 824 825, B ⟨826, by decide⟩⟩,
  ⟨.endpoint 791 true, B ⟨827, by decide⟩⟩,
  ⟨.sub 824 827, B ⟨828, by decide⟩⟩,
  ⟨.endpoint 32 true, B ⟨829, by decide⟩⟩]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def skeleton (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) : List Node :=
  ProjectedCoefficientTemplate.skeleton (prefixBounds B) thetaQ ++ tailNodes B Dq
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v503 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((3 / 10) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v504 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((17 / 25) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v505 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v506 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v505 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v507 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v508 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v507 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v509 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v510 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v509 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v511 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v510 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v512 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v508 B thetaQ Dq p tau mu) * (v511 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v513 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v506 B thetaQ Dq p tau mu) ^ (v512 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v514 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v515 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v514 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v516 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v515 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v517 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v516 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v518 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v503 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v519 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v518 B thetaQ Dq p tau mu) ^ (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v520 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v521 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v520 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v522 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v519 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v523 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v521 B thetaQ Dq p tau mu) + (v522 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v524 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v525 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v524 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v526 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v527 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v526 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v528 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v527 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v529 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v525 B thetaQ Dq p tau mu) * (v528 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v530 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v523 B thetaQ Dq p tau mu) ^ (v529 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v531 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v503 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v532 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v533 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v532 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v534 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v533 B thetaQ Dq p tau mu) / (v530 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v535 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v531 B thetaQ Dq p tau mu) * (v534 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v536 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v513 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v537 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v536 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v538 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v535 B thetaQ Dq p tau mu) + (v537 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v539 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((7 / 4) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v540 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v517 B thetaQ Dq p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v541 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v539 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v542 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v541 B thetaQ Dq p tau mu) * (v540 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v543 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v544 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v543 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v545 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v544 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v546 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v545 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v547 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) ^ (v546 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v548 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v542 B thetaQ Dq p tau mu) * (v547 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v549 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v550 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v549 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v551 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v550 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v552 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v548 B thetaQ Dq p tau mu) * (v551 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v553 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v554 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v553 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v555 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v556 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v555 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v557 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v556 B thetaQ Dq p tau mu) / (v554 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v558 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v517 B thetaQ Dq p tau mu) * (v557 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v559 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v560 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v559 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v561 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v560 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v562 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v561 B thetaQ Dq p tau mu) + (v535 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v563 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((3) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v564 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v563 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v565 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v566 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v565 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v567 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v566 B thetaQ Dq p tau mu) / (v564 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v568 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v562 B thetaQ Dq p tau mu) * (v567 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v569 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v570 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v569 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v571 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v570 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v572 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v571 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v573 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v568 B thetaQ Dq p tau mu) ^ (v572 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v574 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v558 B thetaQ Dq p tau mu) * (v573 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v575 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := max (v552 B thetaQ Dq p tau mu) (v574 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v576 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v577 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v576 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v578 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v577 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v579 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v580 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v579 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v581 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v580 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v582 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v578 B thetaQ Dq p tau mu) + (v581 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v583 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v530 B thetaQ Dq p tau mu) ^ (v582 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v584 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v46 p tau mu) * (v583 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v585 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v586 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v585 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v587 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v586 B thetaQ Dq p tau mu) / (v584 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v588 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v575 B thetaQ Dq p tau mu) * (v587 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v589 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v46 p tau mu) ^ (v517 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v590 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v503 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v591 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v589 B thetaQ Dq p tau mu) * (v590 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v592 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v593 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v592 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v594 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v593 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v595 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v594 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v596 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v591 B thetaQ Dq p tau mu) + (v595 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v597 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v513 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v598 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v503 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v599 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v598 B thetaQ Dq p tau mu) ^ (v517 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v600 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v597 B thetaQ Dq p tau mu) * (v599 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v601 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) ^ (v517 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v602 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v603 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v602 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v604 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v603 B thetaQ Dq p tau mu) * (v601 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v605 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v604 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v606 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v600 B thetaQ Dq p tau mu) + (v605 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v607 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v503 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v608 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v607 B thetaQ Dq p tau mu) ^ (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v609 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v610 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v609 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v611 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v608 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v612 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v610 B thetaQ Dq p tau mu) + (v611 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v613 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v614 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v613 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v615 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v616 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v615 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v617 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v616 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v618 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v614 B thetaQ Dq p tau mu) * (v617 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v619 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v612 B thetaQ Dq p tau mu) ^ (v618 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v620 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v621 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v620 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v622 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v619 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v623 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v621 B thetaQ Dq p tau mu) + (v622 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v624 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v589 B thetaQ Dq p tau mu) * (v623 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v625 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v626 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v625 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v627 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v626 B thetaQ Dq p tau mu) / (v608 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v628 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v624 B thetaQ Dq p tau mu) * (v627 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v629 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v630 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v629 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v631 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v589 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v632 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v630 B thetaQ Dq p tau mu) + (v631 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v633 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v634 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v633 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v635 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v634 B thetaQ Dq p tau mu) / (v608 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v636 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v632 B thetaQ Dq p tau mu) * (v635 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v637 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v628 B thetaQ Dq p tau mu) + (v636 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v638 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v639 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v640 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v639 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v641 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v640 B thetaQ Dq p tau mu) / (v607 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v642 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v638 B thetaQ Dq p tau mu) * (v641 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v643 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v642 B thetaQ Dq p tau mu) ^ (v517 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v644 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) * (v619 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v645 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v646 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v645 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v647 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v646 B thetaQ Dq p tau mu) / (v607 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v648 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v644 B thetaQ Dq p tau mu) * (v647 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v649 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v619 B thetaQ Dq p tau mu) ^ (v517 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v650 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v651 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v650 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v652 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v649 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v653 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v651 B thetaQ Dq p tau mu) + (v652 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v654 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v46 p tau mu) * (v653 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v655 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v656 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v655 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v657 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v656 B thetaQ Dq p tau mu) / (v608 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v658 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v654 B thetaQ Dq p tau mu) * (v657 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v659 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v660 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v659 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v661 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v46 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v662 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v660 B thetaQ Dq p tau mu) + (v661 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v663 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v664 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v663 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v665 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v664 B thetaQ Dq p tau mu) / (v608 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v666 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v662 B thetaQ Dq p tau mu) * (v665 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v667 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v658 B thetaQ Dq p tau mu) + (v666 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v668 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v513 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v669 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v668 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v670 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v671 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v670 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v672 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v671 B thetaQ Dq p tau mu) / (v607 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v673 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v669 B thetaQ Dq p tau mu) * (v672 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v674 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v673 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v675 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v667 B thetaQ Dq p tau mu) + (v674 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v676 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v513 B thetaQ Dq p tau mu) * (v648 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v677 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v678 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v677 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v679 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v676 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v680 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v678 B thetaQ Dq p tau mu) + (v679 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v681 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v682 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v681 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v683 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v682 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v684 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v683 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v685 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v607 B thetaQ Dq p tau mu) ^ (v684 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v686 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v687 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v686 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v688 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v687 B thetaQ Dq p tau mu) / (v675 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v689 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v685 B thetaQ Dq p tau mu) * (v688 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v690 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v643 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v691 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v637 B thetaQ Dq p tau mu) + (v690 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v692 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v691 B thetaQ Dq p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v693 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v689 B thetaQ Dq p tau mu) * (v692 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v694 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v680 B thetaQ Dq p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v695 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v696 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v695 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v697 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v696 B thetaQ Dq p tau mu) / (v694 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v698 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v693 B thetaQ Dq p tau mu) * (v697 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v699 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v504 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v700 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v699 B thetaQ Dq p tau mu) ^ (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v701 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v702 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v701 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v703 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v700 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v704 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v702 B thetaQ Dq p tau mu) + (v703 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v705 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v706 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v705 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v707 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v708 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v707 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v709 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v708 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v710 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v706 B thetaQ Dq p tau mu) * (v709 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v711 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v704 B thetaQ Dq p tau mu) ^ (v710 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v712 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v713 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v712 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v714 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v711 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v715 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v713 B thetaQ Dq p tau mu) + (v714 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v716 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v589 B thetaQ Dq p tau mu) * (v715 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v717 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v718 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v717 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v719 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v718 B thetaQ Dq p tau mu) / (v700 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v720 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v716 B thetaQ Dq p tau mu) * (v719 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v721 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v722 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v721 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v723 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v589 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v724 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v722 B thetaQ Dq p tau mu) + (v723 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v725 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v726 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v725 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v727 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v726 B thetaQ Dq p tau mu) / (v700 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v728 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v724 B thetaQ Dq p tau mu) * (v727 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v729 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v720 B thetaQ Dq p tau mu) + (v728 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v730 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v731 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v732 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v731 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v733 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v732 B thetaQ Dq p tau mu) / (v699 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v734 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v730 B thetaQ Dq p tau mu) * (v733 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v735 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v734 B thetaQ Dq p tau mu) ^ (v517 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v736 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) * (v711 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v737 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v738 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v737 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v739 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v738 B thetaQ Dq p tau mu) / (v699 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v740 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v736 B thetaQ Dq p tau mu) * (v739 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v741 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v711 B thetaQ Dq p tau mu) ^ (v517 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v742 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v743 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v742 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v744 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v741 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v745 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v743 B thetaQ Dq p tau mu) + (v744 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v746 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v46 p tau mu) * (v745 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v747 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v748 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v747 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v749 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v748 B thetaQ Dq p tau mu) / (v700 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v750 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v746 B thetaQ Dq p tau mu) * (v749 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v751 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v752 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v751 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v753 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v46 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v754 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v752 B thetaQ Dq p tau mu) + (v753 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v755 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v756 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v755 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v757 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v756 B thetaQ Dq p tau mu) / (v700 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v758 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v754 B thetaQ Dq p tau mu) * (v757 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v759 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v750 B thetaQ Dq p tau mu) + (v758 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v760 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v513 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v761 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v760 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v762 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v763 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v762 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v764 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v763 B thetaQ Dq p tau mu) / (v699 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v765 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v761 B thetaQ Dq p tau mu) * (v764 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v766 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v765 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v767 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v759 B thetaQ Dq p tau mu) + (v766 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v768 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v513 B thetaQ Dq p tau mu) * (v740 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v769 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v770 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v769 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v771 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v768 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v772 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v770 B thetaQ Dq p tau mu) + (v771 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v773 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v774 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v773 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v775 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v774 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v776 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v775 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v777 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v699 B thetaQ Dq p tau mu) ^ (v776 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v778 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v779 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v778 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v780 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v779 B thetaQ Dq p tau mu) / (v767 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v781 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v777 B thetaQ Dq p tau mu) * (v780 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v782 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v735 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v783 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v729 B thetaQ Dq p tau mu) + (v782 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v784 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v783 B thetaQ Dq p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v785 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v781 B thetaQ Dq p tau mu) * (v784 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v786 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v772 B thetaQ Dq p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v787 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v788 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v787 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v789 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v788 B thetaQ Dq p tau mu) / (v786 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v790 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v785 B thetaQ Dq p tau mu) * (v789 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v791 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := max (v698 B thetaQ Dq p tau mu) (v790 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v792 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (Dq : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v793 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v794 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v793 B thetaQ Dq p tau mu) / (ProjectedCoefficientTemplate.v498 (prefixBounds B) thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v795 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨1, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v796 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v795 B thetaQ Dq p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v797 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v798 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v501 (prefixBounds B) thetaQ p tau mu) * (v797 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v799 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v796 B thetaQ Dq p tau mu) / (v798 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v800 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v794 B thetaQ Dq p tau mu) + (v799 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v801 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v792 B thetaQ Dq p tau mu) - (v800 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v802 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v803 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v501 (prefixBounds B) thetaQ p tau mu) * (v802 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v804 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨74, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v805 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v804 B thetaQ Dq p tau mu) ^ (2 : ℕ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v806 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v805 B thetaQ Dq p tau mu) / (v792 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v807 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v803 B thetaQ Dq p tau mu) - (v806 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v808 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v809 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v792 B thetaQ Dq p tau mu) * (v808 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v810 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v811 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v810 B thetaQ Dq p tau mu) / (v809 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v812 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((3 / 2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v813 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v812 B thetaQ Dq p tau mu) / (ProjectedCoefficientTemplate.v502 (prefixBounds B) thetaQ p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v814 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v815 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v814 B thetaQ Dq p tau mu) / (v807 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v816 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v813 B thetaQ Dq p tau mu) + (v815 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v817 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v818 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v817 B thetaQ Dq p tau mu) / (v816 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v819 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := min (v811 B thetaQ Dq p tau mu) (v818 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v820 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((4) : ℚ) : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v821 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v103 (prefixBounds B) thetaQ p tau mu) * (v820 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v822 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨68, by decide⟩).lo : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v823 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v821 B thetaQ Dq p tau mu) * (v822 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v824 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v823 B thetaQ Dq p tau mu) * (v819 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v825 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨588, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v826 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v824 B thetaQ Dq p tau mu) - (v825 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v827 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨791, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v828 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v824 B thetaQ Dq p tau mu) - (v827 B thetaQ Dq p tau mu)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def v829 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨32, by decide⟩).hi : ℝ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
noncomputable def values (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : List ℝ := (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu), (v576 B thetaQ Dq p tau mu), (v577 B thetaQ Dq p tau mu), (v578 B thetaQ Dq p tau mu), (v579 B thetaQ Dq p tau mu), (v580 B thetaQ Dq p tau mu), (v581 B thetaQ Dq p tau mu), (v582 B thetaQ Dq p tau mu), (v583 B thetaQ Dq p tau mu), (v584 B thetaQ Dq p tau mu), (v585 B thetaQ Dq p tau mu), (v586 B thetaQ Dq p tau mu), (v587 B thetaQ Dq p tau mu), (v588 B thetaQ Dq p tau mu), (v589 B thetaQ Dq p tau mu), (v590 B thetaQ Dq p tau mu), (v591 B thetaQ Dq p tau mu), (v592 B thetaQ Dq p tau mu), (v593 B thetaQ Dq p tau mu), (v594 B thetaQ Dq p tau mu), (v595 B thetaQ Dq p tau mu), (v596 B thetaQ Dq p tau mu), (v597 B thetaQ Dq p tau mu), (v598 B thetaQ Dq p tau mu), (v599 B thetaQ Dq p tau mu), (v600 B thetaQ Dq p tau mu), (v601 B thetaQ Dq p tau mu), (v602 B thetaQ Dq p tau mu), (v603 B thetaQ Dq p tau mu), (v604 B thetaQ Dq p tau mu), (v605 B thetaQ Dq p tau mu), (v606 B thetaQ Dq p tau mu), (v607 B thetaQ Dq p tau mu), (v608 B thetaQ Dq p tau mu), (v609 B thetaQ Dq p tau mu), (v610 B thetaQ Dq p tau mu), (v611 B thetaQ Dq p tau mu), (v612 B thetaQ Dq p tau mu), (v613 B thetaQ Dq p tau mu), (v614 B thetaQ Dq p tau mu), (v615 B thetaQ Dq p tau mu), (v616 B thetaQ Dq p tau mu), (v617 B thetaQ Dq p tau mu), (v618 B thetaQ Dq p tau mu), (v619 B thetaQ Dq p tau mu), (v620 B thetaQ Dq p tau mu), (v621 B thetaQ Dq p tau mu), (v622 B thetaQ Dq p tau mu), (v623 B thetaQ Dq p tau mu), (v624 B thetaQ Dq p tau mu), (v625 B thetaQ Dq p tau mu), (v626 B thetaQ Dq p tau mu), (v627 B thetaQ Dq p tau mu), (v628 B thetaQ Dq p tau mu), (v629 B thetaQ Dq p tau mu), (v630 B thetaQ Dq p tau mu), (v631 B thetaQ Dq p tau mu), (v632 B thetaQ Dq p tau mu), (v633 B thetaQ Dq p tau mu), (v634 B thetaQ Dq p tau mu), (v635 B thetaQ Dq p tau mu), (v636 B thetaQ Dq p tau mu), (v637 B thetaQ Dq p tau mu), (v638 B thetaQ Dq p tau mu), (v639 B thetaQ Dq p tau mu), (v640 B thetaQ Dq p tau mu), (v641 B thetaQ Dq p tau mu), (v642 B thetaQ Dq p tau mu), (v643 B thetaQ Dq p tau mu), (v644 B thetaQ Dq p tau mu), (v645 B thetaQ Dq p tau mu), (v646 B thetaQ Dq p tau mu), (v647 B thetaQ Dq p tau mu), (v648 B thetaQ Dq p tau mu), (v649 B thetaQ Dq p tau mu), (v650 B thetaQ Dq p tau mu), (v651 B thetaQ Dq p tau mu), (v652 B thetaQ Dq p tau mu), (v653 B thetaQ Dq p tau mu), (v654 B thetaQ Dq p tau mu), (v655 B thetaQ Dq p tau mu), (v656 B thetaQ Dq p tau mu), (v657 B thetaQ Dq p tau mu), (v658 B thetaQ Dq p tau mu), (v659 B thetaQ Dq p tau mu), (v660 B thetaQ Dq p tau mu), (v661 B thetaQ Dq p tau mu), (v662 B thetaQ Dq p tau mu), (v663 B thetaQ Dq p tau mu), (v664 B thetaQ Dq p tau mu), (v665 B thetaQ Dq p tau mu), (v666 B thetaQ Dq p tau mu), (v667 B thetaQ Dq p tau mu), (v668 B thetaQ Dq p tau mu), (v669 B thetaQ Dq p tau mu), (v670 B thetaQ Dq p tau mu), (v671 B thetaQ Dq p tau mu), (v672 B thetaQ Dq p tau mu), (v673 B thetaQ Dq p tau mu), (v674 B thetaQ Dq p tau mu), (v675 B thetaQ Dq p tau mu), (v676 B thetaQ Dq p tau mu), (v677 B thetaQ Dq p tau mu), (v678 B thetaQ Dq p tau mu), (v679 B thetaQ Dq p tau mu), (v680 B thetaQ Dq p tau mu), (v681 B thetaQ Dq p tau mu), (v682 B thetaQ Dq p tau mu), (v683 B thetaQ Dq p tau mu), (v684 B thetaQ Dq p tau mu), (v685 B thetaQ Dq p tau mu), (v686 B thetaQ Dq p tau mu), (v687 B thetaQ Dq p tau mu), (v688 B thetaQ Dq p tau mu), (v689 B thetaQ Dq p tau mu), (v690 B thetaQ Dq p tau mu), (v691 B thetaQ Dq p tau mu), (v692 B thetaQ Dq p tau mu), (v693 B thetaQ Dq p tau mu), (v694 B thetaQ Dq p tau mu), (v695 B thetaQ Dq p tau mu), (v696 B thetaQ Dq p tau mu), (v697 B thetaQ Dq p tau mu), (v698 B thetaQ Dq p tau mu), (v699 B thetaQ Dq p tau mu), (v700 B thetaQ Dq p tau mu), (v701 B thetaQ Dq p tau mu), (v702 B thetaQ Dq p tau mu), (v703 B thetaQ Dq p tau mu), (v704 B thetaQ Dq p tau mu), (v705 B thetaQ Dq p tau mu), (v706 B thetaQ Dq p tau mu), (v707 B thetaQ Dq p tau mu), (v708 B thetaQ Dq p tau mu), (v709 B thetaQ Dq p tau mu), (v710 B thetaQ Dq p tau mu), (v711 B thetaQ Dq p tau mu), (v712 B thetaQ Dq p tau mu), (v713 B thetaQ Dq p tau mu), (v714 B thetaQ Dq p tau mu), (v715 B thetaQ Dq p tau mu), (v716 B thetaQ Dq p tau mu), (v717 B thetaQ Dq p tau mu), (v718 B thetaQ Dq p tau mu), (v719 B thetaQ Dq p tau mu), (v720 B thetaQ Dq p tau mu), (v721 B thetaQ Dq p tau mu), (v722 B thetaQ Dq p tau mu), (v723 B thetaQ Dq p tau mu), (v724 B thetaQ Dq p tau mu), (v725 B thetaQ Dq p tau mu), (v726 B thetaQ Dq p tau mu), (v727 B thetaQ Dq p tau mu), (v728 B thetaQ Dq p tau mu), (v729 B thetaQ Dq p tau mu), (v730 B thetaQ Dq p tau mu), (v731 B thetaQ Dq p tau mu), (v732 B thetaQ Dq p tau mu), (v733 B thetaQ Dq p tau mu), (v734 B thetaQ Dq p tau mu), (v735 B thetaQ Dq p tau mu), (v736 B thetaQ Dq p tau mu), (v737 B thetaQ Dq p tau mu), (v738 B thetaQ Dq p tau mu), (v739 B thetaQ Dq p tau mu), (v740 B thetaQ Dq p tau mu), (v741 B thetaQ Dq p tau mu), (v742 B thetaQ Dq p tau mu), (v743 B thetaQ Dq p tau mu), (v744 B thetaQ Dq p tau mu), (v745 B thetaQ Dq p tau mu), (v746 B thetaQ Dq p tau mu), (v747 B thetaQ Dq p tau mu), (v748 B thetaQ Dq p tau mu), (v749 B thetaQ Dq p tau mu), (v750 B thetaQ Dq p tau mu), (v751 B thetaQ Dq p tau mu), (v752 B thetaQ Dq p tau mu), (v753 B thetaQ Dq p tau mu), (v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu), (v828 B thetaQ Dq p tau mu), (v829 B thetaQ Dq p tau mu)])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate


