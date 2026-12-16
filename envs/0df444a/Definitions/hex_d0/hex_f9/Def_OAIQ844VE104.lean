-- Prove2me | Definitions.hex_d0.hex_f9.Def_OAIQ844VE104
-- name    : OAIQ844VE104
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:25:26.9016+00:00
-- url     : https://prove2.me/theorems/d0f90e1b-2896-5946-b08e-46cb86fcd182
-- title:
--   Definitions bundle OAIQ844VE104 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 295 declarations of OpenAI's Lean: 91 definitions, 8 inductive types or structures, 5 instances and 191 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ChargeLaws`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.abv`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.hit`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.meanLinear`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.mass`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.size`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.value`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.Choices`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.back`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.equiv`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.expand`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.output`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.tag`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.tags`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.mass`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.rule`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.terms`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.value`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.Data`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.allowance`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.cooled`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.fresh`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.large`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.Label`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.Tile`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.data`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.deck`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.name`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.part`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.profile`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.proj`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.rule`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.sock`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.terminal` and 59 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_ManySortedModel_FieldOperations`, `EffectiveVojta_ManySortedModel_NumberField`, `EffectiveVojta_ManySortedModel_NumberFieldLaws`, `Transcendence_Schanuel_TensorPrice_Extension`, `Transcendence_Schanuel_TensorPrice_Labels`, `Transcendence_Schanuel_TensorPrice_Mask`, `Transcendence_Schanuel_TensorPrice_Square`, `Transcendence_Tensor_Diagonal_DiskWindow`, `Transcendence_Tensor_Diagonal_GrammarExpand`, `Transcendence_Tensor_Diagonal_GrammarReplace`, `Transcendence_Tensor_Diagonal_GrammarReset`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_PatchCut`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchInitial`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseASpeed`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Transcendence_Tensor_Diagonal_SeparatorConstruction`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`.
--
--   **Imports.** It imports the bundles `OAIQ844VE073`, `OAIQ844VE075`, `OAIQ844VE076`, `OAIQ844VE077`, `OAIQ844VE078` and `OAIQ844VE079` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE125`, `OAIQ844VE126`, `OAIQ844VE127`, `OAIQ844VE140`, `OAIQ844VE141`, `OAIQ844VE142` and `OAIQ844VE145`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval
import Definitions.hex_c0.hex_b2.Def_OAIQ844VE073
import Definitions.hex_49.hex_fa.Def_OAIQ844VE075
import Definitions.hex_31.hex_7e.Def_OAIQ844VE076
import Definitions.hex_a1.hex_b1.Def_OAIQ844VE077
import Definitions.hex_6c.hex_59.Def_OAIQ844VE078
import Definitions.hex_7e.hex_0b.Def_OAIQ844VE079

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic in a many-sorted model: raw operations

Fix context-indexed number fields `K`, in the sense that `K c` is a
number field for each standard context `c`. In a model we have copies
of the number field and the places as `M.ty K`, `M.Place K`. We also have
a copy `M.Cost K` of the type of finitely supported functions on places,
internal real-valued.

These sorts have the evident operations; below we define them with the
model's primitives, stating no laws. For the theory see
`OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open Transfer

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)]

namespace ManySortedModel

variable {K L}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The truncated charge: where the log is nonzero, charge one step. -/
def hit (x : M.ty K) : M.Cost K :=
  M.fn ((K ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.cost K)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 296444440859430769929256210) (instOfNatNat (nat_lit 296444440859430769929256210))))) (fun _ => RealWorld.hit) x

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_NumberFieldLaws
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number field laws

The laws are expressed in terms of the primitive operations. The
proofs of transfer are in `NumberFieldTransfer`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

namespace Cost
export CostLaws (ext zero_apply add_apply neg_apply sub_apply smul_apply sup_apply inf_apply
  le_iff lt_iff)
end Cost

export MeanLaws (mean_add mean_smul mean_mono mean_logAbs mean_arch internal_cost_lt)

namespace Place
export PrimeLaws (prime_eq_zero_iff two_le_prime logAbs_prime logAbs_ofNat_zero)
end Place

class ChargeLaws : Prop where
  ram_nonneg : 0 ≤ M.ram K
  mean_ram_le : M.mean (M.ram K) ≤ M.disc K
  ram_add_step (v : M.Place K) : M.ram K v + v.step = v.logP
  step_nonneg (v : M.Place K) : 0 ≤ v.step
  logP_le (v : M.Place K) : v.logP ≤ M.ofNat (M.degree K) * v.step
  step_le (v : M.Place K) (x) :
    M.logAbs x v ≠ 0 → v.step ≤ max (M.logAbs x v) (-M.logAbs x v)
  hit_spec (x : M.ty K) (v : M.Place K) :
    (M.logAbs x v = 0 → M.hit x v = 0) ∧ (M.logAbs x v ≠ 0 → M.hit x v = v.step)

export ChargeLaws (ram_nonneg mean_ram_le ram_add_step)
namespace Place
export ChargeLaws (step_nonneg logP_le)
end Place

export HeightLaws (degree_pos ratHom_apply height_nonneg height_zero height_one height_neg
  height_inv height_mul_le height_add_le)

namespace Hom
export NFHom (map_zero map_one map_add map_mul prime_comap pull_apply mean_pull height_map)
end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_NumberField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number field arithmetic in a many-sorted model

The number field laws give a step size at each finite place, a
lattice of finitely supported functions with a monotone linear
functional, the product formula and a ramification estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

/-- The basic number field theory. Used as `[M.Basic] [M.NumberFieldTheory K]`. -/
class NumberFieldTheory : Prop extends M.FieldLaws K, M.CostLaws K, M.MeanLaws K, M.ValueLaws K,
  M.PrimeLaws K, M.ChargeLaws K, M.HeightLaws K

variable [M.Basic] [M.NumberFieldTheory K]

/-! ## The vector lattice of costs -/

namespace Cost
variable {M K}

/-- `n • f` uses scalar multiplication by `n` cast into `M.R`. -/
instance instAddCommGroup : AddCommGroup (M.Cost K) :=
  letI : SMul ℕ (M.Cost K) := ⟨fun n f => (n : M.R) • f⟩
  letI : SMul ℤ (M.Cost K) := ⟨fun n f => (n : M.R) • f⟩
  Function.Injective.addCommGroup eval (fun _ _ h => ext (congrFun h))
    (funext zero_apply) (fun a b => funext (add_apply a b)) (fun a => funext (neg_apply a))
    (fun a b => funext (sub_apply a b))
    (fun a n => funext fun v => (smul_apply (n : M.R) a v).trans (nsmul_eq_mul ..).symm)
    (fun a n => funext fun v => (smul_apply (n : M.R) a v).trans (zsmul_eq_mul ..).symm)

instance instModuleR : Module M.R (M.Cost K) :=
  let f : M.Cost K →+ (M.Place K → M.R) :=
    { toFun := eval, map_zero' := funext zero_apply
      map_add' := fun a b => funext (add_apply a b) }
  Function.Injective.module _ f (fun _ _ h => ext (congrFun h))
    (fun x a => funext (smul_apply x a))

instance instLattice : Lattice (M.Cost K) :=
  have h {a b : M.Cost K} : eval a ≤ eval b ↔ a ≤ b := le_iff.symm
  Function.Injective.lattice eval (fun _ _ h => ext (congrFun h)) h
    (by intro a b; rw [lt_iff_le_not_ge, h, h, lt_iff])
    (fun a b => funext (sup_apply a b)) (fun a b => funext (inf_apply a b))

variable {ι : Type*}

@[simp] lemma nsmul_apply (n : ℕ) (a : M.Cost K) (v : M.Place K) :
    (n • a) v = n * a v := smul_apply _ _ _

@[simp] lemma abs_apply (a : M.Cost K) (v : M.Place K) : |a| v = |a v| := by
  rw [abs, sup_apply, neg_apply]
  rfl

@[simp] lemma sum_apply (s : Finset ι) (f : ι → M.Cost K) (v : M.Place K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  let g : M.Cost K →+ M.R :=
    { toFun := fun a => a v
      map_zero' := zero_apply v
      map_add' := fun a b => add_apply a b v }
  map_sum g f s

@[simp] lemma fold_sup_apply (s : Finset ι) (a : M.Cost K) (f : ι → M.Cost K) (v : M.Place K) :
    (s.fold max a f) v = s.fold max (a v) (fun i => f i v) :=
  (Finset.fold_hom (m := fun b : M.Cost K => b v) (fun b c => sup_apply b c v)).symm

@[simp] lemma sup'_apply {s : Finset ι} (hs : s.Nonempty) (f : ι → M.Cost K) (v : M.Place K) :
    (s.sup' hs f) v = s.sup' hs (fun i => f i v) :=
  let g : SupHom (M.Cost K) M.R := ⟨fun a => a v, fun a b => sup_apply a b v⟩
  map_finset_sup' g hs f

end Cost

/-! ## The mean -/

/-- Weighted sum, bundled as linear map. -/
def meanLinear : M.Cost K →ₗ[M.R] M.R where
  toFun := M.mean
  map_add' := mean_add
  map_smul' := mean_smul

variable {M K}

@[simp] lemma mean_zero : M.mean (0 : M.Cost K) = 0 := map_zero (M.meanLinear K)

@[simp] lemma mean_neg (a : M.Cost K) : M.mean (-a) = -M.mean a :=
  map_neg (M.meanLinear K) a

@[simp] lemma mean_sub (a b : M.Cost K) : M.mean (a - b) = M.mean a - M.mean b :=
  map_sub (M.meanLinear K) a b

@[simp] lemma mean_nsmul (n : ℕ) (a : M.Cost K) : M.mean (n • a) = n * M.mean a :=
  M.mean_smul (n : M.R) a

@[simp] lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → M.Cost K) :
    M.mean (∑ i ∈ s, f i) = ∑ i ∈ s, M.mean (f i) :=
  map_sum (M.meanLinear K) f s

/-! ## Logarithms -/

namespace Place

variable (v : M.Place K)

/-- The absolute value, bundled. -/
def abv : AbsoluteValue (M.ty K) M.R where
  toFun := v.value
  nonneg' := ValueLaws.value_nonneg v
  eq_zero' := ValueLaws.value_eq_zero v
  map_mul' := ValueLaws.value_mul v
  add_le' := ValueLaws.value_add v

end Place

lemma logAbs_apply (x : M.ty K) (v : M.Place K) : M.logAbs x v = M.log (v.abv x) :=
  ValueLaws.logAbs_apply' x v

@[simp] lemma logAbs_zero : M.logAbs (0 : M.ty K) = 0 := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_one : M.logAbs (1 : M.ty K) = 0 := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_neg (x : M.ty K) : M.logAbs (-x) = M.logAbs x := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_inv (x : M.ty K) : M.logAbs x⁻¹ = -M.logAbs x := by
  ext; simp [logAbs_apply, M.log_inv]

/-! ## Charges -/

/-! ## Degree and the internal rationals -/

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Labels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

/-! ### Shared selection -/

/-! ### The power unit and comparison -/

section Compare

variable [Finite S]

lemma coin_unit : Tropical.IsPowerUnit Menu.R (Menu.single (coin K S) coin_ne) := by
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun x : m => coin_large (x : Obj K S))).exists
  exact ⟨n,Dominated.tx (fun x hx => ⟨_,Set.pow_mem_pow (Set.mem_singleton _),hn ⟨x,hx⟩⟩)⟩

lemma AsymptoticOrder.of_prices (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V :=
  Menu.compare_of_unit coin_ne coin_unit (m := ⟨U,hu,hu'⟩) (n := ⟨V,hv,hv'⟩)
    (fun p => p.pay_le_pay.mpr (h p))

end Compare

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

/-! ### Sharp shared-label summation -/

/-! ### Wire laws in the complex case -/
open WireGeometry

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Extension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: stretching sites, price extension.

We can insert sites and bound the extended price by the
average cost for two ways of moving the sites back.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section

variable [Fintype I] [Nonempty I] (p : Price K S)
  (i : S → S') (f : I → S' → S)
  (hf : ∀ j, Function.LeftInverse (f j) i)
  (t : I → ℝ) (ht : ∀ j, 0 ≤ t j) (hone : ∑ j, t j = 1)

include hf ht hone

lemma stretch_finite [Finite S'] :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ ∑ j, t j * p (Obj.map (f j) x) := by
  let r x := ∑ j, t j * p (Obj.map (f j) x)
  let L (m : Menu K S') b := ∃ A, Menu.map i A = m ∧ p.pay A = b
  let U (m : Menu K S') b := ∀ x ∈ m, r x ≤ b
  have c : Tropical.Constraints L U := {
    one := ⟨1,map_one _,p.pay_one⟩
    upper := by
      rintro _ _ ⟨A,rfl,rfl⟩ _ ⟨x,hx,rfl⟩
      have e (j) := Obj.leftInverse_map (hf j) x
      simp only [r,e,← Finset.sum_mul,hone,one_mul]
      exact p.le_pay hx
    mul := by
      rintro _ _ _ _ ⟨A,rfl,rfl⟩ ⟨B,rfl,rfl⟩
      exact ⟨_,map_mul _ _ _,p.pay_mul _ _⟩
    mul_upper := by
      rintro m n a b ha hb _ ⟨x,hx,y,hy,rfl⟩
      refine le_trans ?_ (add_le_add (ha x hx) (hb y hy))
      unfold r
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [map_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left (p.mul_le _ _) (ht j)
    sup := by
      rintro _ _ _ _ ha hb x (h|h)
      · exact le_max_of_le_left (ha x h)
      · exact le_max_of_le_right (hb x h)
  }
  have up {x} (h : x ≠ 0) : U (Menu.single x h) (r x) := fun _ hy => (congrArg r hy).le
  obtain ⟨v,hv,he,hb⟩ := Menu.compatible.extend coin_unit (up coin_ne) c (by
    rintro _ Y _ b ⟨A,rfl,rfl⟩
    exact stretch_bound p i f hf t ht hone A Y b)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,Price.ext_pay (fun A => (q.pay_pull i A).trans (he _ _ ⟨_,rfl,rfl⟩)),
    fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  rw [← q.pay_single z]
  exact hb _ _ (up z)

end

lemma stretch [Finite S'] (p : Price K S) (i : S → S') (f g : S' → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x) := by
  simpa [Fintype.sum_bool] using stretch_finite p i (fun b : Bool => cond b f g)
    (by rintro (_|_); exact hg; exact hf) (fun b => cond b (1-t) t)
    (by rintro (_|_); exact ht.1; exact sub_nonneg.mpr ht.2) (by simp)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Mask
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: masking and field change.

In packet ticketing, the primitive restriction kernels
may be required to be masks (0/1). Thus field compatible.
Use to extend prices to complex tensors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y : Type}

/-! ### Base change

Any embedding; the application only needs embedding into
complex numbers.
-/
variable {F : Type} [Field F] (σ : K →+* F)

variable {V : Set (Obj K S)}

lemma Menu.base_coin [Finite S] :
    base σ (single (coin K S) coin_ne) = single (coin F S) coin_ne := by
  apply SetLike.coe_injective
  rw [base_single]
  simp only [coe_single,coin,← Raw.base_obj,Raw.base_label]

lemma extend_finite [Finite S] (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  obtain ⟨v,hv,h⟩ := Menu.compatible.extend_image p.tropical (Menu.base σ)
    (fun _ _ => SetLike.coe_injective (Set.image_union ..))
    (fun _ m t => AsymptoticOrder.unbase σ t m.live) (by rw [Menu.base_coin]; exact coin_unit)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  simpa [Menu.base_single] using h (Menu.single x z)

lemma extend_field (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  rcases isEmpty_or_nonempty S with _|_
  · exact extend_finite σ p
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x : Obj K S, x.supp ⊆ s → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ h _ hq x hx => hq x (hx.trans h)
  obtain ⟨q,_,hq⟩ := glue p.d C closed mono (by
    intro s _
    let i : s → S := Subtype.val
    obtain ⟨v,hv⟩ := extend_finite σ (p.pull i)
    let f (a : S) : s := if h : a ∈ s then ⟨a,h⟩ else Classical.ofNonempty
    have eq : Set.EqOn (i ∘ f) id s := fun _ ha => by simp [i,f,Finset.mem_coe.mp ha]
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv, Price.pull_apply, Obj.map_map,
        Obj.map_congr (eq.mono hx), Obj.map_id]
    · rw [Price.d_pull, extended_d σ _ _ hv, Price.d_pull]
      exact congrArg₂ p.d (eq ha) (eq hb))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩

/-- Transfer complex wire rigidity back to the arithmetic field. -/
lemma wirelaws [WireGeometry.PriceGeometry] (f : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d := by
  obtain ⟨q,hq⟩ := extend_field f p
  rw [← extended_d f p q hq]
  exact q.complex_laws

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Square
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: non-tree and assembly.

Why do wire metrics of these prices realize plane distances? Otherwise
they'd all be trees. Then separation would give an asymptotically cheap
purchase of a crossing by planar pairings; we contradict the six papers'
robust Euclidean price and mesh separator.

Square setup analogous to Tensor/Tropical/Crossing (there for different
prices, building *towards* robust Euclidean price).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry
open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

lemma buy (h : ∀ p : Price ℚ S, ¬ NonTree p.d) : AsymptoticSpan cross stock := by
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {cross} stock (Set.finite_singleton _) ?_
    ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨cross, rfl, mul_ne_zero bridge_ne bridge_ne⟩
  rintro p _ (rfl : _ = cross)
  have pair (a b c d : S) : p (bridge a b * bridge c d) = p.d a b + p.d c d :=
    p.mul bridge_ne bridge_ne
  have g : p cross ≤ max (p Side₁) (p Side₂) := by
    unfold cross diagonal Side₁ Side₂
    rw [Raw.prod_obj, pair, pair, pair]
    exact le_of_not_gt fun e => h p ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨Side₁, .inl rfl, g⟩
  · exact ⟨Side₂, .inr rfl, g⟩

variable {f a b a' b' : ℝ} {x y : Obj ℚ S}

variable {n : ℕ}

lemma nonTree [Arith.TransferLaws] [RobustPrice] :
    ∃ p : Price ℚ S, NonTree p.d := by
  by_contra! h
  obtain ⟨D,-,sub,bought⟩ := (buy h).mask live receives 413 (by norm_num) (1/8) (by norm_num)
  obtain ⟨n,hn,gaps,tk⟩ := ((eventually_gt_atTop 0).and (far.and bought)).exists
  rw [one_mul, zero_add] at tk
  obtain ⟨W,card,mem,test⟩ := tk (I n) (diagonal.power n).lay (diagonal.power n).val
    (diagonal.power_obj n)
  have hm (w) (hw : w ∈ W) :
      (∀ i, ShortEntry (4*n) (w i)) ∧ TP (layout.pow n) (fun i => (w i : ℂ)) (8*n) := by
    obtain ⟨t,p⟩ := safe_word (words_mono sub (mem w hw)) _ rfl
    rw [zero_mul, sub_zero] at t
    change TP ((Layout.pi (fun _ => diagonal.lay)).map _) _ _ at p
    rw [Layout.map_pi] at p
    exact ⟨t,p⟩
  let G (w : W) (i : I n) := (w.val i : ℂ)
  let V := Submodule.span ℂ (Set.range G)
  have good : GoodSpace n V := by
    intro z m
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp m
    rw [Finset.sum_fn]
    apply (TP.sum (width n) (fun w : W => (hm _ w.2).2.smul (c w))).mono
    have b : bits W ≤ 1/8*n := by
      cases isEmpty_or_nonempty (↥W)
      · rw [bits_subsingleton]; positivity
      · rwa [bits_le_iff, Fintype.card_coe]
    linarith
  obtain ⟨f,t,ne,ann⟩ := needle hn V (gaps _ good)
  exact ne (test f t fun w m => ann w (hm _ m).1
    (Submodule.subset_span (Set.mem_range_self (⟨w,m⟩ : W))))

end Square

lemma plane [Arith.TransferLaws] [RobustPrice] [PriceGeometry] (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree
  have : Cube.Geodesic.Geometry ℚ := ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  obtain ⟨u,e⟩ := Cube.Geodesic.plane p h
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩

theorem of_estimates [Arith.TransferLaws] [RobustPrice] [PriceGeometry] :
    Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_DiskWindow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.pack_flat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution in panels

Choose disjoint connected windows in a panel and list the cut darts of
each window in an order satisfying the `Map.OpenLift` property (availability
of such an order is dealt with elsewhere). We show the map resulting from
replacing such windows by disks with corresponding boundary again satisfies
the disk identity. We work with a named family of windows and fixed wiring.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Window
open Map

variable {b : ℕ}

section
variable {k : ℕ}


theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {x : Fin b → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane} {u : Dart newW.V → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane} (hu : newW.Admissible x u) :
    ∃ u', old.Admissible x u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := (admissible_iff h₂).mp hu
    rw [disk _ h]
    have hs := h.boundary_sum (List.nodup_ofFn.mpr newW.inj) (by simp [newW.fixed])
    obtain ⟨v, hv, he, ha⟩ := lift _ (by simp) hs
    refine ⟨v, (admissible_iff h₁).mpr hv, ?_, ha⟩
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun (List.ofFn_injective he)

theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) (t : Fin b) :
    (∃ v, newW.terminal v = some t) ↔ (∃ v, old.terminal v = some t) := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]

theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t : Fin b}
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => exact ht
  | replace _ _ h₂ => simp [h₂]

end


variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)

variable {W φ hinv}

/-- Simultaneously replacing windows preserves the panel condition. -/
theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
    refine ⟨⟨i,w⟩, hw, ?_⟩
    rintro ⟨j,y⟩ hy
    obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
    have e : j = i := congrArg Sigma.fst (hu ⟨j,x⟩ hx)
    subst j
    congr 1
    exact (h i).unique (fun a b ha hb => by
      simpa using ((hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm)) y w hy hw
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp hp.preconn),
    each, flip_term W' φ hinv, ?_⟩
  intro r hr u hu
  let x (t : Fin b) := u (r t,0)
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr u x).mp ⟨hu,rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)

  let u' (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have same (s : Σ i, Fin (k i)) : u' (embedStub W s) = u (embedStub W' s) := hstub s.1 s.2
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root u' x).mpr
    ⟨hadm, by simpa only [same] using hwire⟩
  calc
    totalArea u = totalArea u' := by
      let := Fintype.ofFinite I
      rw [totalArea_sigma, totalArea_sigma]
      exact Finset.sum_congr rfl (fun i _ => (harea i).symm)
    _ = _ := by
      rw [hp.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
      rfl

end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

/-- Transfer soundness across presentations. -/
theorem Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f : V → X} {g : W → X}
    (hf : G.Match (onPorts sock f)) (hg : H.Match (onPorts sock g))
    (he : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (hi : Injective (onPorts sock f)) (hp : G.Panel (terminal ∘ f)) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have hi' : Injective (onPorts sock f ∘ onDart e) := by
    refine hi.comp ?_
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simpa [onDart] using h
  have h := hf.rename e.symm
  rw [hg.unique h hi']
  exact ⟨hi', hp.rename e.symm⟩

/-! ### Factorization of numerical values -/

/-! ### Terminal and cost statistics on assemblies -/

/-! ### Counting soups and tuples of soups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarReplace
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factorization of configurations through windows

A `CutDeck` is a deck (two-layer grammar) where local labels have already set up
a good partition into small parts. We want to perform surgery on whole parts,
modifying the numerical layer. Here we give the structural setup:

* A **descriptor** of one part is just a multiset of at most `cap` records.
  We require that these records can be laid out in a window: connected;
  `OpenLift` for the later surgery; boundary recognizable from socket keys;
  common part name realized at a leader vertex. Make fixed, arbitrary layout
  choices.
* Every structural configuration expands uniquely as a multiset of
  descriptors (and these are distinct).
* One can study such a configuration using an **exhibit**, where the parts
  are indexed and we have a wiring of their boundaries. The graph assembled
  from the chosen windows is a genuine realization of the configuration.
  In particular we get both quantitative bounds and a factorization of
  its numerical value.

The partitioning certificates are not external global choices. Any putative
assembly of part descriptions, as long as the outer sockets balance and the root
count is right, will already correspond to a genuine configuration, and will
already be its partition. No multiplicity or consistency correction is needed.

We then formalize the replacement step. A `Catalog` gives a finite list
of alternative windows per descriptor. We show how to build a new deck
representing all assemblies of the alternatives. Each new configuration
is uniquely an old configuration with one choice per part.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function Window

namespace CutDeck

variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)

variable {L}

namespace Desc

variable (d : L.Desc)

abbrev rule (v : d.W.V) : LocalRule := L.rule (d.row v)

abbrev terms := L.terms d.rows
abbrev mass (q : ℕ) := L.mass q d.rows

theorem small : d.size ≤ cap := d.card ▸ d.layout.small

theorem k_le : d.k ≤ 4 * d.size := by
  simpa [Nat.card_prod, d.card, mul_comm] using
    Nat.card_le_card_of_injective _ d.W.inj

theorem terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  rw [terms, Knit.terms_zero, ← d.tab_row]
  simp [W, row, d.layout.term]

theorem k_pos (h : d.terms = 0) : 0 < d.k :=
  d.layout.pos (d.terms_zero.mp h)

end Desc

variable (L) in
theorem card_desc : Nat.card L.Desc ≤ (Nat.card L.R + 1)^cap :=
  (finite_card_soup (fun _ _ => Desc.ext) Desc.small).2

instance instFiniteDesc : Finite L.Desc := (finite_card_soup (fun _ _ => Desc.ext) Desc.small).1

/-! ### Existence of decomposition -/

/-- Realize a single part as a descriptor. -/
theorem realize [HasOpenLift] {V : Type} [Finite V] {f : V → L.R}
    (hv : L.Valid x (Multiset.tab f)) (i : L.Id)
    (hi : ∃ v, L.part (f v) = i) :
    ∃ d : L.Desc, d.rows = Multiset.tab (fun v : {v // L.part (f v) = i} => f v.1) := by
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hp := (hv.sound rfl hm).2
  have cut := (L.guarantee hv hm).2
  let p (v : V) := L.part (f v) = i
  let H := G.induce p
  have conn : H.Preconn := cut.part i
  let g (v : Subtype p) := f v.1
  let S (d : Dart (Subtype p)) := ¬ p (G.flip (d.1,d.2)).1
  have fixed (d) (hd : S d) : H.flip d = d := G.induce_flip_of_neg _ _ hd
  obtain ⟨k,stub,inj,range,lift⟩ := HasOpenLift.order H conn S fixed
  have sep (v : Subtype p) (ht : L.terminal (g v) ≠ none) :
      p (G.flip (v,0)).1 := by
    rw [hp.stub v.1 ht]
    exact v.2
  obtain ⟨v,hv⟩ := hi
  let W : Window b k := {
    V := Subtype p
    finite := inferInstance
    nonempty := ⟨⟨v,hv⟩⟩
    G := H
    conn := conn
    stub := stub
    inj := inj
    fixed := fun s => fixed _ ((range _).mp ⟨_,rfl⟩)
    terminal := L.terminal ∘ g
    term_fixed := by
      intro u ht
      rw [show H = G.induce p from rfl, G.induce_flip_of_pos _ _ (sep u ht)]
      simp [hp.stub u.1 ht]
    sep := fun u ht h => (range _).mp h (sep u ht)
  }
  refine ⟨⟨Multiset.tab g, ⟨{
    k := k
    W := W
    row := g
    id := i
    part := fun u => u.2
    leader := ?_
    term := fun _ => rfl
    small := cut.small i
    cross := ?_
    inside := ?_
    lift := lift
    pos := ?_
  }, rfl⟩⟩, rfl⟩
  · obtain ⟨w,hw,hn⟩ := cut.leader v
    exact ⟨⟨w,hw.trans hv⟩, hn.trans hv⟩
  · rintro ⟨⟨u,hu⟩,j⟩
    refine (L.outer_iff hm (u,j)).trans (Iff.trans ?_ (range _).symm)
    change L.part (f u) ≠ _ ↔ L.part (f (G.flip (u,j)).1) ≠ i
    change L.part (f u) = i at hu
    rw [hu]
    exact ne_comm
  · rintro ⟨u,j⟩ hd
    have hn : p (G.flip (u.1,j)).1 := not_not.mp (fun h => hd ((range _).mpr h))
    dsimp only [W, H]
    rw [G.induce_flip_of_pos _ _ hn]
    exact hm (u.1,j)
  · intro he
    by_contra hk
    have all (w : V) : p w := (hp.preconn v w).induct hv (by
      intro u j hu
      by_contra hc
      obtain ⟨s,_⟩ := (range (⟨u,hu⟩,j)).mpr hc
      exact hk (Fin.pos s))
    obtain ⟨w,hw,_⟩ := hp.each ⟨0,L.pos⟩
    cases hw.symm.trans (he ⟨w,all w⟩)

theorem cover [HasOpenLift] (c : L.Cfg x) :
    ∃ p : Multiset L.Desc, flat p = c.rows := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  let pid (v : V) := L.part (f v)
  let I := Set.range pid
  choose d hd using fun i : I => realize hv i i.2
  let e : ((i : I) × {v // pid v = i}) ≃ V := {
    toFun p := p.2.1
    invFun v := ⟨⟨pid v, v,rfl⟩,⟨v,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨i,_⟩,⟨v,h⟩⟩
      change pid v = i at h
      subst i
      rfl
    right_inv _ := rfl
  }
  have : Finite I := Set.finite_range pid
  refine ⟨Multiset.tab d, ?_⟩
  change _ = Multiset.tab f
  rw [flat, Multiset.bind, Multiset.map_tab, funext hd, ← Multiset.tab_reindex e f,
    Multiset.tab_sigma (fun a => f (e a))]
  rfl

/-! ### Presenting an assembly -/

section

variable {I : Type} (d : I → L.Desc)

variable [Finite I]

/-! ### Uniqueness of decomposition -/

open Classical in
theorem filter_flat (hv : L.Valid x (flat (Multiset.tab d))) (i : I) :
    (flat (Multiset.tab d)).filter (fun r => L.part r = (d i).layout.id) = (d i).rows := by
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective
    (fun v => ⟨⟨i,v⟩,(d i).layout.part v⟩) ?_, fun _ => rfl⟩
  constructor
  · intro v w h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨j,v⟩,he⟩
    have : j = i := id_injective d hv (((d j).layout.part v).symm.trans he)
    subst j
    exact ⟨v,rfl⟩

end

open Classical in
theorem mem_flat {p : Multiset L.Desc} (hv : L.Valid x (flat p)) (r : L.Desc) :
    r ∈ p ↔ (flat p).filter (fun a => L.part a = r.layout.id) = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.mem_tab]
  constructor
  · rintro ⟨i,rfl⟩
    exact filter_flat d hv i
  · intro he
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
    rw [← he, Multiset.mem_filter, ← tab_present, Multiset.mem_tab] at ha
    obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
    have : (d i).layout.id = r.layout.id := ((d i).layout.part v).symm.trans ha
    refine ⟨i,Desc.ext ?_⟩
    rw [← filter_flat d hv i, this, he]

theorem nodup {p : Multiset L.Desc} (hv : L.Valid x (flat p)) : p.Nodup := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  exact Multiset.nodup_tab.mpr (desc_injective d hv)

theorem unique {p q : Multiset L.Desc} (hv : L.Valid x (flat p))
    (he : flat p = flat q) : p = q := by
  have hq : L.Valid x (flat q) := he ▸ hv
  rw [Multiset.Nodup.ext (nodup hv) (nodup hq)]
  intro r
  rw [mem_flat hv, mem_flat hq, he]

/-! ### Exhibits -/

theorem exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty (L.Exhibit c) := by
  obtain ⟨p,hp⟩ := cover c
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp (hp.symm ▸ c.valid.bal))
  exact ⟨⟨I,d,hp,φ,hinv,hφ⟩⟩

namespace Exhibit

variable {c : L.Cfg x} (P : L.Exhibit c)

theorem tab_unique {p : Multiset L.Desc} (hp : flat p = c.rows) :
    p = Multiset.tab P.d :=
  (unique P.valid (P.rows.trans hp.symm)).symm

theorem size : ∑ i, (P.d i).size = c.rows.card := by
  rw [← P.rows, flat, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  rfl

theorem parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ (P.d i).size from (P.d i).size_pos)

theorem terms : ∑ i, (P.d i).terms = b := by
  refine Eq.trans ?_ c.valid.terms
  rw [← P.rows, flat, Knit.terms_bind, Multiset.map_tab, Multiset.sum_tab]

theorem mass (q : ℕ) : ∑ i, (P.d i).mass q = L.mass q c.rows := by
  rw [← P.rows, flat, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]

theorem cost : ∑ i, (P.d i).cost = L.cost c.rows := by
  rw [← P.rows, flat, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]

theorem bound [SparseGenus] : rate * ∑ i, (P.d i).k ≤ c.rows.card := by
  let pid := L.part ∘ present P.d
  have hcut := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2
  have hb := hcut.bound 0 P.panel.sparse
  rw [mul_zero, add_zero] at hb
  rw [← P.tab, Multiset.card_tab]
  suffices (∑ i, (P.d i).k) = P.disk.cross pid by
    rw [this]; exact hb
  obtain ⟨e,_⟩ := stub_bijective (windows P.d)
    (p := fun d => pid d.1 ≠ pid (P.disk.flip d).1)
    (fun i d => (L.outer_iff P.realized _).symm.trans (cross P.d i d))
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp [arity]

abbrev Data (l : ℕ) := Boundary P.φ l

theorem data_card (l : ℕ) :
    Fintype.card (P.Data l) ≤ 2^(2*l * ∑ i, (P.d i).k) :=
  Boundary.card ..

end Exhibit

def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ :=
  d.W.part d.rule

theorem Exhibit.weight {c : L.Cfg x} (P : L.Exhibit c) {l : ℕ}
    (hs : ∀ r, (L.rule r).Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, (P.d i).value (y.get i) :=
  deck_factor (windows P.d) L.toDeck P.inv c P.tab P.realized (fun v => hs (present P.d v))

/-! ## The catalog and its expansion in a new deck

A catalog lists alternative windows per descriptor, suitably decorated
(new local rules, new temperature, pay a charge once per window). All
alternatives are allowed independently.

The key result is `Catalog.equiv`: the configurations of our new deck
project onto a subset of old configurations; the fiber over *every*
old configuration, given an exhibit, is just the product of the alternative
lists. The weight of each new configuration factors over the same wiring.
-/

namespace Alt

variable {d : L.Desc} (a : Alt d)

def size := Nat.card a.W.V

def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum

def value : (Fin d.k → Socket ℕ) → ℤ :=
  a.W.part a.rule

end Alt

namespace Catalog

variable {E : Type} (C : L.Catalog E)

theorem pack_after (p : Multiset C.Tag) : C.pack (C.after p) = p :=
  Zipper.pack_flat ..

/-- Soundness after expansion, reduced to the case where the input
expansion is already known valid. -/
theorem sound_valid {V : Type} [Finite V] {G : Map V} {g : V → C.R}
    (hm : G.Match (onPorts C.sock g))
    {I : Type} [Fintype I] (f : I → C.Tag)
    (he : C.after (Multiset.tab f) = Multiset.tab g)
    (hv : L.Valid x (C.before (Multiset.tab f))) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d (i : I) := (f i).1
  replace hv : L.Valid x (flat (Multiset.tab d)) := by
    rwa [before, Multiset.map_tab] at hv
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp hv.bal)
  let P : L.Exhibit ⟨_,hv⟩ := ⟨I,d,rfl,φ,hinv,hφ⟩

  have hf : Injective f := fun _ _ h => P.inj (congrArg Sigma.fst h)
  rw [after, ← Zipper.tab_present] at he
  refine Map.Match.transfer
    (Zipper.matches_glue C.win C.edge f hinv hφ) hm he
    (Zipper.injective_sock C.win C.edge f hf P.stubs_inj) ?_
  change (glue (Zipper.windows C.win f) φ hinv).Panel (terminals _)
  exact glue_subs (W := windows d) (fun i => (C.alt _ _).subs) P.panel

theorem sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match (onPorts C.sock g))
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  have hb := bal_tab.mpr ⟨_,hm⟩
  obtain ⟨p,hp⟩ : ∃ p, C.after p = Multiset.tab g := ⟨_,C.after_pack hb⟩
  have hb' := (C.bal_after p).mp (hp.symm ▸ hb)
  have hr' : L.roots (C.before p) ≤ 1 := by
    rw [Knit.roots_obs, ← C.obs_after p, hp, count_observations]
    exact hr
  have hn : C.before p ≠ 0 := by
    obtain ⟨v⟩ := hne
    have : g v ∈ C.after p := hp.symm ▸ Multiset.mem_tab.mpr ⟨_,rfl⟩
    obtain ⟨t,ht,_⟩ := Multiset.mem_bind.mp this
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
    have : a ∈ C.before p :=
      (Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,ht,rfl⟩,ha⟩)
    intro h
    rw [h] at this
    simp at this
  obtain ⟨x,hv,_⟩ := Knit.existsUnique_valid hb' hr' hn
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  exact C.sound_valid hm f hp hv

open Classical in
/-- The expanded deck. A record is a vertex of a tagged window. -/
def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key C.win L.K
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt r.1.1 r.1.2).heat r.2
  rule r := (C.alt r.1.1 r.1.2).rule r.2
  cheap r := (C.alt r.1.1 r.1.2).cheap r.2

theorem valid_after (p : Multiset C.Tag) :
    C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have he : C.output.obs (C.after p) = L.obs (C.before p) := C.obs_after p
  change C.output.toKnit.Valid x (C.after p) ↔ L.toDeck.toKnit.Valid x (C.before p)
  have hout := C.output.toKnit.valid_obs (x := x) (C.after p)
  have hin := L.toDeck.toKnit.valid_obs (x := x) (C.before p)
  refine hout.trans (Iff.trans ?_ hin.symm)
  exact and_congr (C.bal_after p) (he ▸ Iff.rfl)

/-- Send a new configuration to the old. -/
def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨C.before (C.pack u.rows), (C.valid_after _).mp ((C.after_pack u.valid.bal).symm ▸ u.valid)⟩

section

variable {c : L.Cfg x} (P : L.Exhibit c)

abbrev Choices := (i : P.I) → C.J (P.d i)

abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨P.d i,j i⟩

abbrev tags (j : C.Choices P) := Multiset.tab (C.tag P j)

theorem before_tags (j : C.Choices P) : C.before (C.tags P j) = c.rows := by
  rw [before, tags, Multiset.map_tab]
  exact P.rows

/-- Expand an exhibit with a tuple of choices. -/
def expand (j : C.Choices P) : C.output.Cfg x :=
  ⟨C.after (C.tags P j), by
    rw [C.valid_after, C.before_tags]
    exact c.valid⟩

theorem back_expand (j : C.Choices P) : C.back (C.expand P j) = c := by
  apply Knit.Cfg.ext
  change C.before (C.pack (C.after (C.tags P j))) = _
  rw [C.pack_after, C.before_tags]

theorem lift_multiset {I X : Type} [Finite I] {Y : X → Type}
    {m : Multiset (Sigma Y)} {f : I → X}
    (h : m.map Sigma.fst = Multiset.tab f) :
    ∃ j : (i : I) → Y (f i), Multiset.tab (fun i => (⟨_,j i⟩ : Sigma Y)) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq h
  rw [← funext hg]
  exact ⟨fun i => (g i).2, rfl⟩

theorem surj (u : C.output.Cfg x) (h : C.back u = c) : ∃ j, C.expand P j = u := by
  have e : (C.pack u.rows).map Sigma.fst = Multiset.tab P.d :=
    P.tab_unique (congrArg Knit.Cfg.rows h)
  obtain ⟨j,hj⟩ := lift_multiset e
  exact ⟨j,Knit.Cfg.ext ((congrArg C.after hj).trans (C.after_pack u.valid.bal))⟩

theorem injective : Injective (C.expand P) := by
  intro j k h
  have he : C.tags P j = C.tags P k := by
    rw [← C.pack_after (C.tags P j), ← C.pack_after (C.tags P k)]
    exact congrArg (fun u => C.pack u.rows) h
  have ht : C.tag P j = C.tag P k :=
    Multiset.tab_ext P.inj (p := Sigma.fst) (fun _ => rfl) (fun _ => rfl) he
  exact funext fun i => eq_of_heq (Sigma.mk.inj (congrFun ht i)).2

/-- No overcount, no undercount. -/
def equiv : C.Choices P ≃ {u // C.back u = c} :=
  Equiv.ofBijective (fun j => ⟨C.expand P j,C.back_expand P j⟩) ⟨
    fun _ _ h => C.injective P (congrArg Subtype.val h),
    fun u => (C.surj P u.1 u.2).imp fun _ h => Subtype.ext h⟩

end

/-! ### Accounting identities -/

theorem charge_cases (t : C.Tag) (v : (C.win t).V) :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by
  dsimp only [output]
  split
  · exact .inl rfl
  · exact .inr rfl

theorem cost_tag (t : C.Tag) :
    C.output.cost (Zipper.rows C.win t) = C.charge t.1 t.2 := by
  let := Fintype.ofFinite (C.win t).V
  erw [Knit.cost, Zipper.rows, Multiset.map_tab, Multiset.sum_tab]
  dsimp only [output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  · rw [ite_eq_left rfl]
  · exact fun _ h => ite_eq_right h


variable {c : L.Cfg x} (P : L.Exhibit c)

theorem size (j : C.Choices P) :
    (C.expand P j).rows.card = ∑ i, (C.alt (P.d i) (j i)).size := by
  change (C.after _).card = _
  rw [after, tags, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply, Zipper.rows, Multiset.card_tab]
  rfl

theorem mass (q : ℕ) (j : C.Choices P) :
    C.output.mass q (C.expand P j).rows = ∑ i, (C.alt (P.d i) (j i)).mass q := by
  change C.output.mass q (C.after _) = _
  erw [after, tags, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Knit.mass, Zipper.rows, Multiset.map_tab]
  rfl

theorem cost (j : C.Choices P) :
    C.output.cost (C.expand P j).rows = ∑ i, C.charge (P.d i) (j i) := by
  change C.output.cost (C.after _) = _
  erw [after, tags, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => C.cost_tag _

theorem weight {l : ℕ} (hs : ∀ d j v, ((C.alt d j).rule v).Small l)
    (j : C.Choices P) :
    C.output.weight (C.expand P j) =
      ∑ y : P.Data l, ∏ i, (C.alt (P.d i) (j i)).value (y.get i) :=
  deck_factor (Zipper.windows C.win (C.tag P j)) C.output P.inv _
    (Zipper.tab_present ..)
    (Zipper.matches_glue C.win C.edge (C.tag P j) P.inv P.fits)
    (fun v => hs (P.d v.1) (j v.1) v.2)

end Catalog
end CutDeck

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarReset
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function

variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

/-- Per-kit invariant.

In particular, a record with temperature `h` is allowed width `(h+1)*w` in bits. -/
structure Well (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat (r : U.R) : U.heat r ≤ K
  charge (r : U.R) (d : D) : |U.charge r d| ≤ Z
  records (h : ℕ) : Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)

theorem Well.card {U : Kit b D} (h : Well U K w Z n) :
    Nat.card U.R ≤ 2^((K+1)*w) :=
  le_trans (Nat.card_le_card_of_injective (fun r => ⟨r,h.heat r⟩)
    (fun _ _ e => congrArg Subtype.val e)) (h.records K)

/-- Conditions needed for a round of surgery.

The basic width for clean records, `2*w`, will be the width used in the patch rule.
For liminal alternatives (high or low exponent), new temperatures will be large
upon replacement and we will spend several rounds cooling these back to zero
before applying any more replacements there. -/
structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat (r : L.R) : L.heat r ≤ K
  charge (r : L.R) (d : D) : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small (r : L.R) : (L.rule r).Small ((K+1)*(2*w))
  clean (r : L.R) (h : L.heat r = 0) : (L.rule r).Small (2*w)
  states (r : L.R) : Nat.card (L.rule r).state ≤ 2^((L.heat r + 1)*w)

section

variable [NeZero b] {U : Kit b D}

structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send (r : U.R) (p : Port) :
    max (send r p).1 (send r p).2 < 2^((K+1)*(2*w))
  max_clean (r : U.R) (h : U.heat r = 0) (p : Port) :
    max (send r p).1 (send r p).2 < 2^(2*w)

namespace Reset

variable (p : Reset U rate K w Z n)

def profile (r : U.R) : Profile b D K Z :=
  (U.terminal r, U.bit r, ⟨_,Nat.lt_succ_of_le (p.well.heat r)⟩, fun d =>
    ⟨_, Finset.mem_Icc.mpr (abs_le.mp (p.well.charge r d))⟩)

abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet

def test (e : Env p.Label) : Prop :=
  p.cert.test (e.map fun l => (l.1.1,l.2.1)) ∧
  p.sep.test (e.map fun l => (p.cert.name l.2.1,l.2.2))

abbrev Tile := {e // p.test e}

abbrev data (r : p.Tile) : Profile b D K Z := r.1.self.1

def terminal (r : p.Tile) := (p.data r).1

def name (r : p.Tile) := p.cert.name r.1.self.2.1

def part (r : p.Tile) := p.sep.key r.1.self.2.2

abbrev sock (r : p.Tile) := r.1.sock

def rule (r : p.Tile) : LocalRule where
  state := {s : U.R // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1

variable {V : Type}

theorem realize {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    (f v).1 = G.env (fun u => (f u).1.self) v :=
  (Map.match_env (e := fun u => (f u).1)).mp hm v

theorem pass {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    p.test (G.env (fun u => (f u).1.self) v) :=
  p.realize hm v ▸ (f v).2

theorem sound [Finite V] (hne : Nonempty V)
    {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f))
    (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c (v : V) := (f v).1.self.2.1
  have hc (v : V) : p.cert.test (G.env (fun u => (t u,c u)) v) :=
    (p.pass hm v).1
  obtain ⟨v,hv⟩ := p.cert.rooted G t c hc (Classical.choice hne)
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound G t
    ⟨v,hv,fun u hu => congrArg Subtype.val (hr.1 ⟨u,hu⟩ ⟨v,hv⟩)⟩ c hc
  refine ⟨⟨?_,hp⟩,hi,
    p.sep.cut G (p.name ∘ f) hi (fun u => (f u).1.self.2.2) (fun u => (p.pass hm u).2),
    hs⟩
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi (congrArg (fun a => p.cert.name a.1.2.1) he))
    (congrArg (fun a : Dart p.Label => a.2) he)

theorem unique_lift [Finite V] {G : Map V} (a : V → Profile b D K Z)
    (hp : G.Panel (fun v => (a v).1)) (hs : Nat.card V ≤ n) :
    ∃! f : V → p.Tile, (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t (v : V) := (a v).1
  obtain ⟨c,hc,uc⟩ := p.cert.valid G t hs hp
  have hi := (p.cert.sound G t (hp.each 0) c hc).2.1
  obtain ⟨s,hcert,us⟩ := p.sep.valid G _ hi
  let l (v : V) : p.Label := (a v,c v,s v)
  refine ⟨fun v => ⟨G.env l v,hc v,hcert v⟩,
    ⟨(fun _ => rfl), G.match_env_of l⟩, ?_⟩
  rintro f ⟨ha,hm⟩
  have he : (fun v => (f v).1.self.2.1) = c := uc _ (fun v => by
    unfold t
    rw [funext ha]
    exact (p.pass hm v).1)
  have he' : (fun v => (f v).1.self.2.2) = s := us _ (fun v => by
    rw [← he]
    exact (p.pass hm v).2)
  have : (fun v => (f v).1.self) = l :=
    funext fun v => Prod.ext (ha v).symm (Prod.ext (congrFun he v) (congrFun he' v))
  exact funext fun v => Subtype.ext ((p.realize hm v).trans (by rw [this]))

variable [Finite D]

def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => (p.sound hne hm hr).1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound (hv.nonempty rfl) hm hv.roots.le
    exact ⟨hi,hc⟩

def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).1) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2

theorem full_ext {r s : p.deck.full.R} (hrt : r.1 = s.1)
    (hs : p.proj.forget r = p.proj.forget s) : r = s := by
  obtain ⟨r,a⟩ := r
  obtain ⟨s,b⟩ := s
  change r = s at hrt
  subst s
  exact congrArg _ (Subtype.ext hs)

theorem deck_heat (r : p.deck.R) : p.deck.heat r ≤ K :=
  Nat.le_of_lt_succ (p.data r).2.2.1.isLt

theorem states (r : p.deck.R) :
    Nat.card (p.deck.rule r).state ≤ 2^((p.deck.heat r + 1)*w) := by
  refine le_trans ?_ (p.well.records _)
  exact Nat.card_le_card_of_injective (fun s => ⟨s.1, (p.proj.heat ⟨r,s⟩).le⟩)
    (fun _ _ h => by
      have e := congrArg Subtype.val h
      exact Subtype.ext e)

theorem footprint {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e) :
    (Nat.card p.deck.R + 2)^K ≤ overhead K e n Z (Nat.card D) := by
  let maxLabel :=
    (n+1) * (2 * ((K+1) * (2*Z+1)^Nat.card D)) *
      ((n+n+2)^1000 * (n+2)^e)
  have c : Nat.card (Finset.Icc (-(Z:ℤ)) (Z:ℤ)) = 2*Z+1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    omega
  have lab : Nat.card p.Label ≤ maxLabel := by
    unfold Label Profile maxLabel
    simp only [Nat.card_prod, show Nat.card (Option (Fin b)) = b+1 by simp,
      Nat.card_fin, Nat.card_fun, c,
      show Nat.card Bool = 2 by simp]
    gcongr
    exact p.cert.card.trans (by gcongr)
  change _ ≤ (maxLabel * (maxLabel * 4)^4 + 2)^K
  have r : Nat.card p.deck.R ≤ Nat.card (Env p.Label) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at r
  gcongr
  exact r.trans (by gcongr)

theorem ready {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) : Ready p.deck w Z n where
  size := by
    rintro x ⟨m,hv⟩
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    change (Multiset.tab f).card ≤ _
    rw [Multiset.card_tab]
    exact (p.sound (hv.nonempty rfl) hm hv.roots.le).2.2.2
  heat := p.deck_heat
  charge r d := abs_le.mpr (Finset.mem_Icc.mp ((p.data r).2.2.2 d).2)
  vocabulary := (p.footprint hb hsep).trans hc
  states := p.states
  small r := {
    card := (p.states r).trans (by
      have := p.deck_heat r
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega)))
    fst s i := (le_max_left ..).trans_lt (p.max_send s.1 i)
    snd s i := (le_max_right ..).trans_lt (p.max_send s.1 i)
    wt := p.deck.cheap r
  }
  clean r h := {
    card := (p.states r).trans (by
      rw [h]; exact Nat.pow_le_pow_right (by decide) (by omega))
    fst s i := (le_max_left ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    snd s i := (le_max_right ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    wt := p.deck.cheap r
  }

end Reset
end

/-! ## Initialization -/

/-! ## Accounting across bundles -/

variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}

theorem size_le_volume {L : ∀ i, Knit (b i) D} {q : ℕ} (hq : 0 < q)
    (c : ∀ i, (L i).Cfg (x i)) :
    ∑ i, (c i).rows.card ≤ volume q c :=
  Finset.sum_le_sum fun _ _ => Knit.card_le_mass _ hq _

variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

/-- The volume upper bound at a structural configuration of nonzero weight. -/
theorem Budgeted.on_deck {L : ∀ i, Deck (b i) D}
    (h : Budgeted (fun i => (L i).full) G x j q N P) (c : ∀ i, (L i).Cfg (x i))
    (hc : G.Accept j (bill c))
    (hw : ∏ i, (L i).weight (c i) ≠ 0) :
    volume q c ≤ N := by
  rw [Finset.prod_ne_zero_iff] at hw
  choose u hu using fun i => (L i).lift_weight (hw i (Finset.mem_univ _))
  obtain rfl := funext hu
  rw [bill_proj] at hc
  rw [volume_proj]
  exact (h u hc).1

/-- Count configurations under a volume cap. -/
theorem Ready.count {L : ∀ i, CutDeck (b i) D rate K}
    (h : ∀ i, Ready (L i) w Z n)
    (hq : 0 < q) (hK : 0 < K) (hw : 0 < w) (hN : (∑ i, b i) ≤ N)
    (A : Finset (∀ i, (L i).Cfg (x i))) (hA : ∀ c ∈ A, volume q c ≤ N) :
    A.card ≤ 2^(2*w*N) := by
  have hc (i) : Nat.card (L i).R ≤ 2^w - 2 := by
    exact Nat.le_sub_of_add_le ((Nat.le_self_pow hK.ne' _).trans (h i).vocabulary)
  have count := card_soups hc
    (f := fun c : A => fun i => (c.1 i).rows)
    (fun _ _ e => Subtype.ext (funext fun i => Knit.Cfg.ext (congrFun e i)))
    (fun c => (size_le_volume hq c.1).trans (hA _ c.2))
  have hI := (card_le_terms fun i => (L i).pos).trans hN
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel (Nat.le_self_pow hw.ne' _), ← pow_mul] at count
  refine count.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_comm 2 w, mul_assoc, two_mul]
  gcongr

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarExpand
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open CutDeck

/-! ## Gate extension -/

variable {D : Type}

namespace Params

variable (p : Params)

/-! ## Single-window bounds -/

variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

/-- Estimate on the volume coming from one part. -/
def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low w e + p.high w e)

structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e

theorem wide (h : Ready U w Z n) (r : U.R) :
    (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))

def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

theorem cooled_shrink (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (cooled p d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  have old : d.mass p.q = ∑ v, p.q ^ g v := by
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  have key : p.q * (cooled p d).mass p.q ≤ d.mass p.q + p.q * p.K := by
    change p.q * (Multiset.tab fun v => p.q ^ (g v - 1)).sum ≤ _
    rw [Multiset.sum_tab, Finset.mul_sum, old]
    calc
      _ ≤ ∑ v, (p.q ^ g v + p.q) := Finset.sum_le_sum fun v _ => by
        cases g v with
        | zero => simp
        | succ i => simp [pow_succ']
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          Fintype.card_eq_nat_card, d.card, mul_comm d.size]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.K)
  rw [mul_right_comm (4*p.a)]
  refine key.trans ?_
  rcases hf with hf | ⟨v,hv⟩
  · rw [add_mul]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    rw [q, mul_right_comm _ (p.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hf)
  · have hp : p.q ≤ d.mass p.q := by
      rw [old]
      exact (Nat.le_self_pow (show g v ≠ 0 from hv.ne') _).trans
        (Finset.single_le_sum (f := fun i => p.q ^ g i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) ?_
    rw [add_mul, Nat.mul_succ]
    omega

theorem cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (cooled p d) where
  lower := by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v) + 1 ≤ 1000 * (U.heat (d.row v) - 1 + 1)
    omega
  shrink := (cooled_shrink p d hf).trans (by unfold allowance; omega)

section

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))

def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e

theorem fresh_bounds : p.AltBounds w (fresh p d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    have := t.size
    have := d.k_le
    omega
  heat v := by dsimp only [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤
      2^(1000*((if _ then _ else _) + 1) * patchBits w)
    split
    · rename_i h
      exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    · exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split
    · rw [pow_zero, mul_one]
      refine le_trans (Nat.mul_le_mul_left _ t.size) ?_
      have : 4*p.a*(3*d.k) = p.rate*d.k := by unfold rate; ring
      omega
    · rename_i he
      have : t.n ≤ 12*p.K := by
        have := t.size
        have := d.k_le
        have := d.small
        omega
      refine le_trans ?_ (Nat.le_add_left ..)
      refine le_trans ?_ (Nat.le_mul_of_pos_right p.damage (Nat.pos_of_ne_zero he))
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)).trans ?_
      exact le_of_eq (by unfold damage; ring)

end

/-! ## Catalog assembly -/

theorem alternatives (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2 * patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, (d.value y : ℝ) = ∑ i, (2:ℝ) ^ (a i).e * (a i).value y := by
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1, fun _ => cooled p d, Nat.one_le_pow _ _ (by decide),
      fun _ => cooled_bounds p h d hf, fun y => ?_⟩
    change _ = ∑ _i : Fin 1, (2:ℝ) ^ (0:ℤ) * d.value y
    simp
  push Not at hf
  have hd : d.terms = 0 := by omega
  have hc (v : d.W.V) : (d.rule v).Small (patchBits w) :=
    h.clean (d.row v) (by have := hf.2 v; omega)
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small)
    d.W.G d.rule hc (d.k_pos hd) d.W.stub d.W.inj d.W.fixed
  exact ⟨c, fun i => fresh p d hd (t i) (ht i), hc,
    fun i => fresh_bounds p d hd (t i) (ht i), he⟩

/-- Conditions relating an old deck, its catalog, and the gate. -/
structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    (d.value y : ℝ) = ∑ i : A.J d, (2:ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e

theorem catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D) :
    ∃ A : U.Catalog (Extended D), p.Correct w Z n G A := by
  choose c a hc ha he using alternatives p h patch
  exact ⟨⟨c,a, fun d i => p.tariff w G d.cost (d.mass p.q) (a d i).e⟩,
    h,hc,ha,he,fun _ _ => rfl⟩

/-! ## Updating local invariants -/

namespace Correct

variable {p} {G : CostGate D} {A : U.Catalog (Extended D)}
    (h : p.Correct w Z n G A)
include h

theorem size [HasOpenLift] {x : Fin b → Bool} (c : A.output.Cfg x) :
    c.rows.card ≤ 12 * n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,hj⟩ := A.surj P c rfl
  calc
    _ = ∑ i, (A.alt (P.d i) (j i)).size :=
      (congrArg (fun u => u.rows.card) hj.symm).trans (A.size P j)
    _ ≤ ∑ i, 12 * (P.d i).size :=
      Finset.sum_le_sum fun i _ => (h.alt _ _).size
    _ ≤ _ := by
      rw [← Finset.mul_sum, P.size]
      exact Nat.mul_le_mul_left _ (h.ready.size _)

theorem tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have hd : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (by omega) _).trans h.ready.vocabulary)
  have ht : Nat.card A.Tag ≤ 2^w * 2^(2 * patchBits w) :=
    card_semidirect hd fun d => (Nat.card_fin _).trans_le (h.count d)
  have hv (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w :=
    (h.alt t.1 t.2).size.trans ((Nat.mul_le_mul_left _ t.1.small).trans
      (hw.trans Nat.lt_two_pow_self.le))
  refine (card_semidirect ht hv).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; omega)

omit h in
theorem full_records {E : Type} {L : Deck b E} {t m k : ℕ}
    (hc : Nat.card L.R ≤ m)
    (hs : ∀ r, L.heat r ≤ t → Nat.card (L.rule r).state ≤ k) :
    Nat.card {r // L.full.heat r ≤ t} ≤ m*k := by
  let e : {r // L.full.heat r ≤ t} ≃
      ((r : {r // L.heat r ≤ t}) × (L.rule r.1).state) := {
    toFun r := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
    invFun s := ⟨⟨s.1.1,s.2⟩,s.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e]
  exact card_semidirect
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc)
    (fun r => hs _ r.2)

theorem records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(4096*w)) := by
  have hs (r : A.output.R) (hr : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))))
  refine (full_records (h.tiles hw) hs).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; ring_nf; omega)

theorem desc_mass (d : U.Desc) : d.mass p.q ≤ p.K * p.q^p.K := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  calc
    _ ≤ ∑ _v : d.W.V, p.q^p.K :=
      Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right p.qpos (h.ready.heat _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact Nat.mul_le_mul_right _ d.small

theorem desc_cost (d : U.Desc) (f : D) : |d.cost f| ≤ (p.K:ℤ)*Z := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v : d.W.V, (Z:ℤ) := Finset.sum_le_sum fun _ _ => h.ready.charge _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right Z d.small

theorem charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have he : |(A.alt d i).e| ≤ Z := by
    apply abs_le.mpr
    constructor
    · refine le_trans ?_ (h.alt d i).lower
      rw [neg_mul, neg_le_neg_iff]
      exact_mod_cast (Nat.mul_le_mul_right (patchBits w)
        (p.LH.trans (Nat.le_add_right _ p.M))).trans (show (p.H+p.M)*patchBits w ≤ Z by omega)
    · refine (h.alt d i).upper.trans ?_
      exact_mod_cast (show (p.H+p.M)*patchBits w ≤ Z by omega)
  rw [h.charge, tariff, add_mul]
  have hn : (0:ℤ) ≤ p.K * Z := by positivity
  refine four_bound (fun f => (h.desc_cost d f).trans (by omega)) ?_ ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]
    have := h.desc_mass d
    omega
  · rw [abs_neg]
    exact (h.desc_cost ..).trans (by omega)
  · rw [abs_of_nonneg (by positivity)]
    have : (p.B:ℤ) * p.low w (A.alt d i).e ≤ p.B := by
      exact_mod_cast Nat.mul_le_mul_left p.B (p.low_le_one w (A.alt d i).e) |>.trans
        (Nat.mul_one _).le
    omega
  · exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (he.trans (by omega)))

theorem well [HasOpenLift] (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (4096*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]
      push_cast
      exact h.charge_bound hz _ _ _
    · rw [e, Pi.zero_apply, abs_zero]
      positivity
  records := h.records hw

/-! ## Factor bounds for clipping -/

omit h in
theorem factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (hs : ∀ v, (r v).Small (p.bits w)) (hc : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  refine (Map.abs_partition_le _ _ _ _ hs).trans ?_
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left p.F hc).trans (by unfold C; omega))

theorem factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p := p) d.W d.rule (fun _ => p.wide h.ready _)
    ((d.card.trans_le d.small).trans (by omega)) y

theorem factor_alt (d : U.Desc) (i : A.J d) (y) :
    |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y

theorem factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold C; omega)))

end Correct

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarStep
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace Step

open Classical CutDeck

variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}

/-- The fiber of new configurations over an old tuple. -/
abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}

variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))

/-- Parts across all slabs. -/
abbrev Parts := (i : I) × (P i).I

abbrev desc (s : Parts P) := (P s.1).d s.2

abbrev J (s : Parts P) := (A s.1).J (desc P s)

abbrev Choices := ∀ s, J A P s

abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t

def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))

/-- The new tuple from choices. -/
abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)

abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)

variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]

theorem parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)

theorem sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q

theorem sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms

theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost

theorem arity [SparseGenus] : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)

theorem data_count [SparseGenus] (hv : volume p.q c ≤ N) :
    Fintype.card (Data P w) ≤ 2^(2 * p.bits w * N) := by
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod' (fun i _ => (P i).data_card (p.bits w))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  have h := (Nat.le_mul_of_pos_left _ p.rate_pos).trans ((arity P).trans hv)
  rwa [Fintype.sum_sigma] at h

theorem volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)

variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

theorem bill_next (z : Choices A P) :
    bill (nextTuple A P z) =
      ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
      (Finset.sum_congr rfl fun _ _ => (h i).charge ..)

theorem accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (bill c))
        (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h, p.accept_sum, sum_mass, sum_cost]

theorem weight_old :
    ∏ i, (L i).weight (c i) =
      ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

theorem weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple, fun i => (A i).weight (P i) (fun d t => ((h i).alt d t).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

include P in
/-- Numerical value over an entire fiber. -/
theorem fiber [SparseGenus] (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _
    (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
      ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h, weight_next P h]
  rw [← sum_cost P, weight_old P h]
  exact p.joint_value
    (J := J A P) (Y := Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2))
    hw hg (by rwa [sum_cost]) (by rwa [sum_mass])
    ((parts_le P).trans hv) (data_count P hv)
    (fun s => (h s.1).factor_count _) (fun _ s => (h s.1).factor_old ..)
    (fun _ s t => (h s.1).factor_alt ..) (fun _ s => (h s.1).exact_expansion ..)

theorem bound_next [SparseGenus] (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨-,hv,hclip⟩ := (accept_next P h z).mp ha
  rw [volume_next, bill_next P h, p.exponent_sum, sum_cost]
  exact p.joint_shrink
    (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k)
    (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw ((parts_le P).trans hv) (by rwa [sum_mass]) ((arity P).trans hv)
    (by rwa [sum_terms]) hclip
    (fun s => ((h s.1).alt _ (z s)).lower)
    (fun s => ((h s.1).alt _ (z s)).shrink)

variable [HasOpenLift]

theorem descend (u : Fiber A c)
    (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  obtain ⟨ho,hv,-⟩ := (accept_next P h z).mp ha
  exact ⟨ho,hv⟩

variable [SparseGenus]

theorem bounds (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  exact bound_next P h hw ht z ha

theorem budgeted (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a * N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  let c i := (A i).back ((pr i).cfg (u i))
  obtain ⟨hv,he⟩ := bounds h hw ht (c := c)
    (fun i => ⟨(pr i).cfg (u i),rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (hv.trans hf) p.apos, le_trans (by omega) he⟩

theorem near {P : ℤ → Prop}
    (hw : 0 < w) (ht : ∑ i, b i ≤ N) (hg : GateOK G S)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N P) :
    Near (err (2*N))
      (bundleValue (fun i => (L i).full) G x j)
      (bundleValue (fun i => (A i).output.full) (p.gate w N G) x j) := by
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun c : ∀ i, (L i).Cfg (x i) =>
    G.Accept j (bill c) ∧ volume p.q c ≤ N)
  have hB (c) : c ∈ B ↔ G.Accept j (bill c) ∧ volume p.q c ≤ N := by simp [B]
  refine sum_near (n := 4 * patchBits w * N) (k := 2*w*N) B ?_ ?_ ?_ ?_ ?_
  · intro c hc
    unfold CostGate.coeff
    split
    · rename_i ha
      have hz : ∏ i, (L i).weight (c i) = 0 := by
        by_contra hz
        exact hc ((hB c).mpr ⟨ha,hb.on_deck c ha hz⟩)
      rw [hz, Int.cast_zero, mul_zero]
    · rw [zero_mul]
  · intro c hc
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold CostGate.coeff
    split
    · rename_i ha
      exact False.elim (hc ((hB c).mpr (descend h u ha)))
    · rw [zero_mul]
  · intro c hc
    obtain ⟨ha,hv⟩ := (hB c).mp hc
    exact fiber (fun i => Classical.choice (exhibit (c i))) h hw hg ha hv
  · exact Ready.count (fun i => (h i).ready) p.qpos p.kpos hw ht B
      (fun c hc => ((hB c).mp hc).2)
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)

end Step

/-! ## The round schedule -/

namespace Params

variable (p : Params)

variable (m z t : ℕ) (s : Scale)

namespace Plan

variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

theorem quota_drop {r} (hr : r < s.T) :
    p.quota z s (r+1) < p.quota z s r := by
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [quota_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (p.quota_pos z s (r+1))

theorem quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)

theorem terminals_le_quota (r) : 4*p.a*p.K * terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))

theorem basic_width (r) : 12*p.K ≤ width t s r :=
  π.basic.trans (start_width t s r)

theorem buffer_le_cap {r} (hr : r ≤ s.T) :
    p.buffer (width t s r) ≤ p.cap t s r := by
  have h : s.B (t+50) ≤ p.cap t s r := by
    simpa [cap] using p.cap_mono t s (Nat.zero_le r)
  refine le_trans ?_ (π.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ hr

theorem labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width _ _ _)))

theorem depth_ok {r} (hr : r ≤ s.T) :
    p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  refine le_trans ?_ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ hr
  · exact p.quota_anti _ _ (Nat.zero_le r)

end Plan

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

attribute [instance] Stage.finite

/-! ## Comparing costs at large scales -/

open Filter

abbrev large : Filter Scale := comap Scale.T atTop

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostCargo
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

variable {s}

namespace Cargo

open Classical

/-! ## Certificate -/

abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩

end
end Cargo

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

/-- Site compatibility. -/
def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide

abbrev States (s : Scale) := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)

def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)

theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩

theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => ite_eq_left (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩

end

/-! ## Complexity of the local check -/

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _

open Classical in
def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)

theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  ite_eq_left rfl

theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, ite_eq_right e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩

/-! ## Global cable compatibility -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

namespace Network

variable {V W : Type}

/-! ## Grafting -/

namespace Joint

open Classical

variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)

theorem good [Finite V] [Finite W] : J.graft.Good J.legs where
  stub := by
    apply darts
    · intro d hd
      obtain ⟨h,ne⟩ := (J.left_mem d).mp hd
      rw [J.flip_left, ite_eq_right ne, J.first.stub d h]
    · intro d hd
      obtain ⟨h,ne⟩ := (J.right_mem d).mp hd
      rw [J.flip_right, ite_eq_right ne, J.second.stub d h]
  disk := J.disk
  preconn := J.preconn
  nodup := by
    obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp J.first.nodup
    simp only [legs, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨hl.map left_inj, (List.nodup_cons.mp J.second.nodup).2.map right_inj, ?_⟩,
      (List.nodup_cons.mp hr).2.map left_inj, ?_⟩
    · rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩; simp [left,right,onDart]
    · rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ ⟨b,hb,rfl⟩
      · exact fun e => hd a ha b (by simp [hb]) (left_inj e)
      · simp [left,right,onDart]

end Joint

/-! ## Becoming a piece -/

variable (A : Network V)

theorem good_rename (e : V ≃ W) {l} (h : A.Good l) :
    (A.rename e).Good (l.map (onDart e)) where
  nodup := h.nodup.map (e.prodCongr (Equiv.refl Port)).injective
  stub d hd := by
    obtain ⟨d,hmem,rfl⟩ := List.mem_map.mp hd
    exact (A.graph.rename_flip_apply e d).trans (congrArg _ (h.stub d hmem))
  disk := h.disk.rename e
  preconn := h.preconn.rename e

theorem eval_rename [Finite V] [Finite W] (e : V ≃ W) (l) (x) :
    (A.rename e).eval (l.map (onDart e)) x = A.eval l x := by
  classical
  let B := A.rename e
  let f : Dart V ≃ Dart W := e.prodCongr (Equiv.refl Port)
  let σ : A.States ≃ B.States := Equiv.piCongrLeft' _ e
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  change B.eval (l.map f) x = _
  simp only [eval, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_equiv σ
  intro s
  have eq (d : Dart V) : B.msg (σ s) (f d) = A.msg s d := by
    change A.msg s (f.symm (f d)) = _
    rw [f.symm_apply_apply]
  have boundary : (l.map f).map (B.msg (σ s)) = l.map (A.msg s) := by
    rw [List.map_map, show B.msg (σ s) ∘ f = A.msg s from funext eq]
  have flip (d) : B.graph.flip (f d) = f (A.graph.flip d) := A.graph.rename_flip_apply e d
  apply if_congr
  · constructor
    · intro h
      refine ⟨fun d hd => ?_, boundary.trans h.boundary⟩
      obtain ⟨d,rfl⟩ := f.surjective d
      rw [flip, eq, eq]
      exact h.flip d fun h' => hd (List.mem_map_of_mem h')
    · intro h
      refine ⟨fun d hd => ?_, boundary.symm.trans h.boundary⟩
      simpa only [flip, eq] using h.flip (f d) (by simp [hd])
  · simp only [weight, finprod_eq_prod_of_fintype]
    exact (e.symm.prod_comp _).symm
  · rfl

theorem to_piece [Finite V] {s w : ℕ} {l} (h : A.Good l) (hl : l.length = s)
    (hw : ∀ v, (A.rule v).Small w) (hn : Nat.card V ≤ 3*s) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small w) ∧
      ∀ x, t.eval x = A.eval l (List.ofFn x) := by
  let e := Finite.equivFin V
  have h' := A.good_rename e h
  have hs : (l.map (onDart e)).length = s := by simpa using hl
  cases hs
  rw [← List.ofFn_get (l.map (onDart e))] at h'
  refine ⟨⟨_, hn, _, (A.rename e).rule, _, List.nodup_ofFn.mp h'.nodup,
    fun i => h'.stub _ (List.mem_ofFn.mpr ⟨i,rfl⟩), h'.preconn, h'.disk, z⟩,
    rfl, fun v => hw _, fun x => ?_⟩
  exact ((A.rename e).eval_ofFn _ _).symm.trans <| by rw [List.ofFn_get, A.eval_rename]

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {w s : ℕ}

namespace Node

variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)

/-- A one-vertex network. Assign each state the signal list `f`. -/
def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := {
    state := α
    msg a p := (f a)[p.val]?.getD (0,0)
    wt := g
  }

theorem good {k : ℕ} (hk : k ≤ 4) : (box f g).Good (legs k) where
  preconn := by rintro ⟨⟩ ⟨⟩; exact Map.reach_refl _ _
  stub _ _ := rfl
  nodup := (List.nodup_ofFn.mpr (fun _ _ e => congrArg Prod.snd e :
    Function.Injective port)).sublist (List.take_sublist _ _)
  disk := by
    intro u hu
    rw [Map.totalArea, finsum_unique]
    suffices ∀ i, k ≤ i → i ≤ 4 →
        Map.area ((legs i).map u) = Map.area ((legs k).map u) from this 4 hk le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i hi ih =>
      intro hi'
      let p : Port := ⟨i,hi'⟩
      have hz := hu.zero (port p) (by simpa [p] using hi) rfl
      have e : legs (i+1) = legs i ++ [port p] := by
        rw [legs, List.take_add_one,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi'),
          List.getElem_ofFn]
        rfl
      rw [e, List.map_append, List.map_singleton, hz, Map.area_concat_zero]
      exact ih (by omega)

theorem small {b : ℕ} (hc : Nat.card α ≤ 2^b) (hf : ∀ a, ∀ x ∈ f a, Fits b x)
    (hg : ∀ a, |g a| ≤ 1) (v) : ((box f g).rule v).Small b := by
  have fit (a : α) (p : Port) : Fits b ((f a)[p.val]?.getD (0,0)) := by
    by_cases h : p.val < (f a).length
    · rw [List.getElem?_eq_getElem h]; exact hf a _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega)]
      exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩
  exact ⟨hc, fun a p => (fit a p).1, fun a p => (fit a p).2, hg⟩

theorem eval {k : ℕ} (hk : k ≤ 4) (hl : ∀ a, (f a).length = k)
    (hf : Function.Injective f) (a : α) :
    (box f g).eval (legs k) (f a) = g a := by
  let A := box f g
  have eq (s : A.States) : (legs k).map (A.msg s) = f (s ()) := by
    apply List.ext_getElem
    · rw [List.length_map, hl (s ()), legs, List.length_take, List.length_ofFn, min_eq_left hk]
    · intro i h h'
      simp only [List.getElem_map, legs, List.getElem_take, List.getElem_ofFn]
      change (f (s ()))[i]?.getD _ = _
      rw [List.getElem?_eq_getElem h']
      rfl
  let s : A.States := fun _ => a
  have legally : A.Legal (legs k) s (f a) := by
    refine ⟨?_, eq s⟩
    rintro ⟨⟨⟩,p⟩ hp
    have h : (f a).length ≤ p.val := by
      rw [hl]
      exact not_lt.mp (fun e => hp ((mem_legs p).mpr e))
    change (f a)[p.val]?.getD (0,0) = ((f a)[p.val]?.getD (0,0)).swap
    rw [List.getElem?_eq_none h]
    rfl
  change A.eval (legs k) (f a) = _
  rw [Network.eval, finsum_eq_single _ s]
  · rw [ite_eq_left legally, Network.weight, finprod_unique]
    rfl
  · intro t ht
    exact ite_eq_right (fun h => ht (funext fun | () => hf ((eq t).symm.trans h.boundary)))

end Node

variable {d : ℕ}

namespace Decoder
open Node
open Network (left right)

theorem leaf (k : Fin s) (g : Msg w → Label d → ℤ) (hg : ∀ a i, |g a i| ≤ 1) :
    Decoder [k] (fun x i => g (x k) i) := by
  let f (p : Msg w × Label d) := [diag p.2, send p.1]
  have inj : Function.Injective f := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [f,diag_inj.eq_iff,send_inj.eq_iff]
    exact fun h h' => ⟨h',h⟩
  refine ⟨Unit, inferInstance, box f (Function.uncurry g), port 0, [port 1],
    good _ _ (by decide : 2 ≤ 4), small _ _ ?_ ?_ (fun _ => hg _ _),
    (fun a => ⟨(a ()).2,rfl⟩), rfl, by simp, fun x i => ?_⟩
  · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl
    · exact (fits_diag _).mono (by omega)
    · exact (fits_send _).mono (by omega)
  · exact eval _ _ (by decide : 2 ≤ 4) (fun _ => rfl) inj (x k,i)

variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}

theorem fork (hL : Decoder l L) (hR : Decoder r R)
    (g : Label d → Label d → Label d → ℤ)
    (hg : ∀ i j k, |g i j k| ≤ 1) :
    Decoder (l ++ r) (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ht, hn, hL⟩ := hL
  obtain ⟨W, _, B, q, u, hb, sb, mb, hu, hn', hR⟩ := hR
  let f (a : Label d × Label d × Label d) := [diag a.1, diag a.2.1, diag a.2.2]
  have inj : Function.Injective f := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp [f,diag_inj.eq_iff]
  let C := box f (fun a => g a.2.1 a.2.2 a.1)
  let J : C.Joint B [port 0, port 1] (port 2) [] q u :=
    ⟨good _ _ (by decide : 3 ≤ 4), hb⟩
  let r' := u.map (right (V := Unit)) ++ []
  let I : J.graft.Joint A [left (port 0)] (left (port 1)) r' p t := ⟨J.good,ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ (fun _ => hg _ _ _)
    · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro a b hb
      simp [f] at hb
      rcases hb with rfl|rfl|rfl <;> exact (fits_diag _).mono (by omega)
  have legsEq : I.legs = left (left (port 0)) :: (t.map right ++ r'.map left) := by
    simp [Network.Joint.legs]
  refine ⟨_, inferInstance, I.graft, left (left (port 0)), t.map right ++ r'.map left,
    legsEq ▸ I.good, I.small (J.small sc sb) sa, ?_, by simp [r',ht,hu], ?_, ?_⟩
  · intro a
    exact ⟨(a (.inl (.inl ()))).1,rfl⟩
  · simp [Nat.card_sum]
    omega
  intro x k
  rw [← legsEq, List.map_append]
  change I.graft.eval I.legs ([diag k] ++ l.map _ ++ r.map _) = _
  rw [I.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  change J.graft.eval J.legs ([diag k, diag i] ++ r.map _) = _
  rw [← List.append_nil ([_,_] ++ _), J.eval_graft diag diag_inj mb rfl (by simp [hu])]
  apply Finset.sum_congr rfl
  intro j _
  rw [hR, diag_swap]
  congr 1
  exact eval _ _ (by decide : 3 ≤ 4) (fun _ => rfl) inj (k,i,j)

theorem finish (h : Decoder (List.ofFn id) L) (g : Label d → ℤ)
    (hg : ∀ i, |g i| ≤ 1) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small (3*d + 2*w)) ∧
      ∀ x : Bdy w s, t.eval (encode x) = ∑ i, g i * L x i := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ht, hn, hL⟩ := h
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_id] at ht hn hL
  let f (i : Label d) := [diag i]
  let C := box f g
  let J : C.Joint A [] (port 0) [] p t := ⟨good _ _ (by decide : 1 ≤ 4), ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ hg
    · rw [Nat.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro i b hb
      simp [f] at hb; subst b
      exact (fits_diag _).mono (by omega)
  have len : J.legs.length = s := by simp [Network.Joint.legs, ht]
  have size : Nat.card (Unit ⊕ V) ≤ 3*s := by simp [Nat.card_sum]; omega
  obtain ⟨u, hu, su, he⟩ := J.graft.to_piece J.good len (J.small sc sa) size z
  refine ⟨u,hu,su,fun x => ?_⟩
  rw [he, ← List.nil_append (List.ofFn _), ← List.append_nil ([] ++ _),
    J.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  exact eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl)
    (fun _ _ e => diag_inj (List.cons.inj e).1) i

end Decoder

/-! ## Cut compression -/

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

variable {τ : Bdy w s → ℤ}

theorem Thin.leaf (k : Fin s) (h : Spanned τ d [k]) : Thin τ d [k] := by
  obtain ⟨rep,h⟩ := h
  choose g hg he using fun a => h (fun _ => a)
  refine ⟨rep, _, Decoder.leaf k g hg, fun x z => ?_⟩
  rw [show splice [k] x z = splice [k] (fun _ => x k) z by
    funext i
    by_cases hi : i = k <;> simp [splice,hi]]
  exact he _ _

theorem Thin.fork {l r} (hL : Thin τ d l) (hR : Thin τ d r)
    (hd : l.Disjoint r) (h : Spanned τ d (l ++ r)) : Thin τ d (l ++ r) := by
  obtain ⟨a,L,dL,eL⟩ := hL
  obtain ⟨b,R,dR,eR⟩ := hR
  obtain ⟨rep,h⟩ := h
  choose g hg eg using fun i j => h (splice l (a i) (b j))
  refine ⟨rep, _, dL.fork dR g hg, fun x z => ?_⟩
  have e : splice (l ++ r) x z = splice l x (splice r x z) := by
    rw [splice_append, show splice l x x = x by funext; simp [splice]]
  simp only [Finset.mul_sum]
  rw [e, eL]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [splice_comm hd, eR]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← splice_comm hd, splice_append, eg]
  simp only [Finset.sum_mul, mul_assoc]

/-- A thin table of bit height n expands in n+1 small-width pieces. -/
theorem Thin.expand (h : Thin τ d (List.ofFn id)) (e : ℤ)
    (n : ℕ) (hb : ∀ x, |τ x| ≤ 2^n) :
    ∃ t : Fin (n+1) → Piece s, (∀ k, (t k).small (3*d + 2*w)) ∧
      (∀ k, (t k).e = e + k.val) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ k, (t k).term x := by
  obtain ⟨a,M,hM,eq⟩ := h
  choose g hg eg using fun i => exists_digits n (τ (a i)) (hb _)
  choose t ht st et using fun k =>
    hM.finish (fun i => g i k) (fun i => hg i k) (e + k.val)
  refine ⟨t,st,ht,fun x => ?_⟩
  have decomp : τ x = ∑ k : Fin (n+1), 2^k.val * (t k).eval (encode x) := by
    have eq' := eq x x
    have sp (y : Bdy w s) : splice (List.ofFn id) y x = y := by
      funext; simp [splice]
    simp only [sp, eg, Finset.sum_mul] at eq'
    rw [eq', Finset.sum_comm]
    simp only [et, Finset.mul_sum, mul_assoc]
  rw [decomp]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum,
    Piece.term, ht, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast, mul_assoc]

theorem thin_wide (τ : Bdy w s → ℤ) (hs : 0 < s) :
    Thin τ (2*w*s) (List.ofFn id) := by
  classical
  have span (l) : Spanned τ (2*w*s) l :=
    spanned_of_small_family id card_bdy.le fun x =>
      ⟨fun y => if y = x then 1 else 0, fun y => by by_cases h : y=x <;> simp [h],
       fun z => by simp⟩
  suffices ∀ l : List (Fin s), l.Nodup → 0 < l.length → Thin τ (2*w*s) l from
    this _ (List.nodup_ofFn.mpr Function.injective_id) (by simpa)
  intro l
  induction l with
  | nil => simp
  | cons k l ih =>
    intro h _
    have hk := Thin.leaf k (span [k])
    by_cases hl : l = []
    · subst l; exact hk
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    exact hk.fork (ih hd (List.length_pos_iff.mpr hl))
      (fun _ hx => (List.mem_singleton.mp hx).symm ▸ hn) (span _)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PatchCut
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed generation on a cut

We use a dissociation argument to produce a small set of
representative inputs generating slices with signed coefficients.
This avoids basis arguments or explicit transition formulas for
interval contractions.

Specifically, consider a cut where the integer target is a sum of
separable pieces of bounded bit length. Slice relations can be tested
componentwise by testing *one* coordinate per piece, giving a
bounded-size summary vector. We take a maximal dissociated subset of
these vectors, working modulo a power of two chosen large enough;
its size is bounded in terms of the number of pieces and the bit
bound.
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

variable {w s : ℕ}

/-! ## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/

variable {chord : ℕ → ℕ → Prop} {a b : ℕ}

theorem thin_noncrossing {τ : Bdy w s → ℤ} {d N : ℕ}
    (hplan : Noncrossing chord) (hs : 0 < s) (hsN : s ≤ N)
    (hc : ∀ i j, chord i j → j < N)
    (hspan : ∀ a b, Allowed chord a b → Spanned τ d (interval s a b)) :
    Thin τ d (List.ofFn id) := by
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → Allowed chord a b →
      Thin τ d (interval s a b) by
    have hall : Allowed chord 0 N := fun i j hij => by have := hc i j hij; omega
    have he : interval s 0 N = List.ofFn id := by
      rw [interval, List.drop_zero, List.take_of_length_le (by simpa)]
    rw [← he]
    exact this N 0 N hs (by omega) (by omega) hall
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b ha hab hlen h
    by_cases hspl : a+1 < b
    · obtain ⟨m,ham,hmb,hL,hR⟩ := h.split hplan hspl
      have h₁ := ih a m ha ham (by omega) hL
      rw [interval_append ham.le hmb.le]
      by_cases hm : m < s
      · refine h₁.fork (ih m b hm hmb (by omega) hR) ?_ ?_
        · intro i h₁ h₂
          rw [mem_interval] at h₁ h₂
          omega
        · rw [← interval_append ham.le hmb.le]
          exact hspan a b h
      · have : interval s m b = [] := by
          apply List.length_eq_zero_iff.mp
          rw [interval, List.length_drop, List.length_take, List.length_ofFn]
          omega
        rwa [this, List.append_nil]
    · have hone : (interval s a b).length = 1 := by
        rw [interval, List.length_drop, List.length_take, List.length_ofFn]
        omega
      obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp hone
      rw [hk]
      apply Thin.leaf
      rw [← hk]
      exact hspan a b h

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PatchPolygon
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polygon webs

A polygon is a partition function model with local state and strands
between sites (chords carry labels). This is where we will uncross
chords to straighten a patch.

We don't explicitly index local state at every site. Instead our
finite state spaces have a mix operation along every cut, analogous
to how at a cut we splice boundary inputs. Locality of endpoint
readouts, and multiplicativity of the kernel weight, are expressed
entirely via mixing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {X Y : Space} {α β : Type}

variable {N : ℕ}

variable {e : Edge N}

namespace Polygon

variable {w s : ℕ} (P : Polygon N w s)

variable {P} {C : ℕ}

/-- With no fat crossings a polygon has a narrow decoder. -/
theorem Small.thin (h : P.Small C)
    {k : ℕ} (hk : (N*N)*k ≤ w) (hs : 0 < s) (hsN : s ≤ N)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w))
    (hplan : Noncrossing (P.web.Fat k)) :
    Thin P.eval (100*w) (List.ofFn id) := by
  refine thin_noncrossing hplan hs hsN ?_ (fun _ _ ha => h.interval_span hk ha hsave)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt

end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PatchInitial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial polygon

A patch gives a polygon, with strands imposing edge matches and
leg signals. Vertex sites may overlap terminal sites; this only helps
locality. We use s ≤ 4K and a polygon of 4K sites.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {N w : ℕ} {X : Space}

variable {I : Type}

theorem few_hits {f : I → Dart ℕ} (hf : Function.Injective f)
    (s : Finset I) (p : ℕ) :
    ∑ i ∈ s, hit p (f i).1 ≤ 4 := by
  let t := s.filter (fun i => p = (f i).1)
  have inj : Function.Injective (fun i : t => (f i).2) := fun i j e =>
    Subtype.ext <| hf <| Prod.ext
      (((Finset.mem_filter.mp i.property).2).symm.trans (Finset.mem_filter.mp j.property).2) e
  rw [show ∑ i ∈ s, hit p (f i).1 = ∑ _i ∈ t, (1:ℕ) from
    (Finset.sum_filter (fun i => p = (f i).1) (fun _ => (1:ℕ))).symm]
  simpa [Port] using Fintype.card_le_of_injective _ inj

theorem Web.links (W : Web N X) (s : Finset I)
    (f g : I → Dart ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfN : ∀ i, (f i).1 < N) (hgN : ∀ i, (g i).1 < N)
    {a b : I → X.el → Msg w} (ha : ∀ i, Local (f i).1 (a i)) (hb : ∀ i, Local (g i).1 (b i)) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) ≤ W.cost (inc p) + 16*w) := by
  classical
  suffices ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) =
        W.cost (inc p) + (w+w) * ∑ i ∈ s, (hit p (f i).1 + hit p (g i).1)) by
    obtain ⟨V,ok,cost⟩ := this
    refine ⟨V,ok,fun p => ?_⟩
    rw [cost,Finset.sum_add_distrib, show 16*w = (w+w)*(4+4) by omega]
    exact add_le_add le_rfl (Nat.mul_le_mul_left _
      (add_le_add (few_hits hf s p) (few_hits hg s p)))
  induction s using Finset.induction_on with
  | empty => exact ⟨W, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V,ok,cost⟩ := ih
    obtain ⟨V',ok',cost'⟩ := V.link (hfN i) (hgN i) (ha i) (hb i)
    refine ⟨V',fun z => ?_,fun p => ?_⟩
    · rw [ok',ok,Finset.forall_mem_insert,and_assoc]
      exact and_congr_right (fun _ => and_comm)
    · rw [cost',cost,Finset.sum_insert hi]
      conv => rhs; rw [mul_add]
      omega

variable {V : Type} [Finite V] {s K : ℕ}

theorem leg_bound (hK : Nat.card V ≤ K)
    {leg : Fin s → Dart V} (hinj : Function.Injective leg) : s ≤ 4*K := by
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at this
  omega

theorem initial (hK : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (hr : ∀ v, (r v).Small w)
    (leg : Fin s → Dart V) (hinj : Function.Injective leg) :
    ∃ P : Polygon (4*K) w s, P.Small K ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  let pos (v) := ((Fintype.equivFin V) v).val
  have posN (v) : pos v < 4*K :=
    ((Fintype.equivFin V v).isLt).trans_le (by rw [Fintype.card_eq_nat_card]; omega)
  let place := onDart pos
  have place_inj : Function.Injective place :=
    fun _ _ e => Prod.ext
      ((Fintype.equivFin V).injective (Fin.ext (congrArg Prod.fst e))) (congrArg (fun d : Dart ℕ => d.2) e)
  let Ω := Space.family pos (fun v => (r v).state)
  let Y := Joint w s Ω
  have local_state (v) : Local (pos v) (fun z : Y.el => z.2 v) := fun _ _ _ => rfl
  let msg (d : Dart V) (z : Y.el) : Msg w :=
    (⟨_, (hr d.1).fst (z.2 d.1) d.2⟩, ⟨_, (hr d.1).snd (z.2 d.1) d.2⟩)
  have hm (d) : Local (pos d.1) (msg d) :=
    (local_state d.1).post (fun u =>
      ((⟨_, (hr d.1).fst u d.2⟩, ⟨_, (hr d.1).snd u d.2⟩) : Msg w))
  have ht (i : Fin s) : Local i.val (fun z : Y.el => z.1 i) := fun _ _ _ => rfl
  obtain ⟨W₀,ok₀,cost₀⟩ := Web.zero (N := 4*K) (X := Y)
  obtain ⟨W₁,ok₁,cost₁⟩ := W₀.links (Finset.univ.filter (fun d => d ∉ Set.range leg))
    (place ∘ G.flip) place (place_inj.comp G.involutive.injective) place_inj
    (fun _ => posN _) (fun _ => posN _)
    (a := fun d => msg (G.flip d)) (b := fun d z => (msg d z).swap)
    (fun _ => hm _) (fun _ => (hm _).post Prod.swap)
  obtain ⟨W,ok,cost⟩ := W₁.links Finset.univ (place ∘ leg) (fun i => (i.val,0))
    (place_inj.comp hinj) (fun _ _ e => Fin.ext (congrArg Prod.fst e))
    (fun _ => posN _) (fun i => i.isLt.trans_le (leg_bound hK hinj))
    (a := fun i => msg (leg i)) (fun _ => hm _) ht
  have matched (x : Bdy w s) (y : Ω.el) :
      W.Ok (x,y) ↔ G.Matched leg (encode x) (LocalRule.messages r y) := by
    let z : Y.el := (x,y)
    change W.Ok z ↔ _
    rw [ok z, ok₁ z]
    simp only [ok₀ z, true_and, Finset.mem_filter, Finset.mem_univ, forall_const]
    exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.flip,h.leg⟩⟩
  let g (z : Y.el) := ∏ v, (r v).wt (z.2 v)
  have sep : Separable g := by
    intro S z u
    unfold g
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((local_state v).post (r v).wt).separable S z u
  let P : Polygon (4*K) w s := ⟨Ω, W, g, sep⟩
  refine ⟨P, ⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    refine (LocalRule.card_states hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_comm K]
    exact Nat.mul_le_mul_left _ hK
  · intro z
    exact (LocalRule.abs_prod_wt hr z.2).trans (one_le_pow₀ (by decide))
  · intro i
    have := cost₁ i
    rw [cost₀] at this
    exact (cost i).trans (by omega)
  · change (∑ y : Ω.el, if W.Ok (x,y) then g (x,y) else 0) = _
    simp only [matched]
    exact (G.partition_eq ..).symm

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PatchStraighten
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening

Induct on energy / strand chunk size. Each uncrossing step
calls the crossing rule at a prescribed precision, then applies the
induction at higher precision chosen to absorb both term count and
height. This yields the pre-clipping approximation by narrow pieces,
without exponent bounds.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-! ## Precision calculus -/

open Filter

namespace Polygon

open Crossing

variable {N w s k C B : ℕ}

variable {P : Polygon N w s}

theorem Approx.of_thin {n d : ℕ} (h : Thin P.eval (100*w) (List.ofFn id))
    (hP : P.Small C) (hd : 2*C*w+1 ≤ 2^d) :
    P.Approx n d := by
  obtain ⟨t,ht,_,eq⟩ := h.expand 0 _ hP.eval_bound
  simp only [zpow_zero,one_mul] at eq
  exact ⟨_, inferInstance, t, by simpa, fun i => (ht i).mono (by omega),
    fun x => by rw [← eq]; exact Almost.refl ..⟩

theorem depth_lemma (cross : CrossingRule) (N J : ℕ)
    (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    obtain ⟨B,hcross⟩ := cross R (D*2) (by omega)
    have hchild := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    filter_upwards [(tendsto_div_const J hJ).eventually hcross,
      hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD] with w hw child ge grows
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact Approx.of_thin (hP.thin hkN hs hsN save plan) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx hP hk (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro z
      obtain ⟨v,hv⟩ := test (S.a z) (S.b z) (S.c z) (S.d z)
      refine ⟨(2:ℝ)^((R*k : ℕ) : ℤ) * v, ⟨v,rfl⟩, ?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      exact hv
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega
    · calc
        _ ≤ (C+C+A+1)*w := by rw [add_mul,add_mul,add_mul]; omega
        _ ≤ R*k := by
          rw [show R*k = (C+C+A+1)*(2*J*k) from mul_assoc ..]
          exact Nat.mul_le_mul_left _ (div_lower w J hJ ge)
    · change _ + (k/(D*2) + _) ≤ _
      rw [add_mul,add_mul]
      have := Nat.mul_le_mul_left B hk
      have := (Nat.div_le_self k (D*2)).trans hk
      omega

theorem straighten (cross : CrossingRule) (N C A : ℕ) :
    ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))
  filter_upwards [depth_lemma cross N J hJ (Nat.le_succ _) (cap*(2*J)+1)
    C A 1 (by decide), eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h s hs hsN P hP he

end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual admits a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

This finishes the proof of `CrossingImpliesPatch`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

variable {K M L H w s : ℕ}

theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K)
    (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ i, (t i).term x := by
  obtain ⟨t,tw,te,eq⟩ := (thin_wide τ hs).expand e _ b
  have widen : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := by
    have : w*s ≤ 4*(K*w) := calc
      _ ≤ w*(4*K) := Nat.mul_le_mul_left _ hsK
      _ = _ := by ring
    rw [mul_assoc 2, mul_assoc 1000, add_mul,one_mul]
    omega
  refine ⟨t,fun i => ?_,eq⟩
  have ilo : 0 ≤ (i.val:ℤ) := by omega
  have ihi : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by exact_mod_cast Nat.zero_le _
  have hi : 0 ≤ (H:ℤ)*w := by exact_mod_cast Nat.zero_le _
  simp only [Nat.cast_mul] at he
  refine ⟨?_, ?_, (tw i).mono widen, ?_⟩
  · rw [te, neg_mul]; omega
  · rw [te, add_mul]; omega
  · rw [te, add_mul, neg_mul]
    intro h₁ h₂
    exfalso
    omega

theorem Polygon.Approx.exact_expansion {N : ℕ} {P : Polygon N w s}
    (ha : P.Approx ((L+H)*w) w)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  rw [add_mul] at ha
  obtain ⟨I,_,t,hc,ht,eq⟩ := ha
  have hx (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hb i (x : Bdy w s) :
      Below ((t i).e + ((12000*K*w : ℕ) : ℤ)) ((t i).term x) := by
    refine (Below.pow (t i).e).mul (Below.int ?_)
    refine (Map.abs_partition_le _ _ _ _ (ht i)).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : (t i).n ≤ 12*K := (t i).size.trans (by omega)
    exact (Nat.mul_le_mul_left (1000*w) hn).trans (by exact le_of_eq (by ring))
  choose y z hy hz dec using fun x =>
    clip (P.eval x) (fun i => (t i).e) (fun i => (t i).term x) (hx x)
      (fun i => ⟨_,rfl⟩) (fun i => hb i x) hc (L*w) (H*w) (M*w) hm (eq x)
  obtain ⟨a,ba,ey⟩ := edge_expansion (L := L) (H := H) hs hsK y hy _ (.inl rfl)
  obtain ⟨b,bb,ez⟩ := edge_expansion (L := L) (H := H) hs hsK z hz _ (.inr rfl)
  let R := {i : I // -((L*w : ℕ) : ℤ) ≤ (t i).e ∧ (t i).e ≤ ((H*w : ℕ) : ℤ)}
  refine ⟨_, inferInstance, Sum.elim (fun i : R => t i) (Sum.elim a b), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact add_le_add ((Fintype.card_subtype_le _).trans hc) le_rfl
  · rintro (i|i|i)
    · change (t i).Bounds ..
      have mem := i.property
      simp only [Nat.cast_mul] at mem
      refine ⟨by rw [neg_mul]; exact mem.1, mem.2.trans ?_, (ht i).mono ?_, fun _ _ => ht i⟩
      · exact_mod_cast Nat.mul_le_mul_right w (Nat.le_add_right H M)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact ba i
    · exact bb i
  · intro x
    rw [dec, ey, ez, Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl

section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

theorem mask_id (h : ∀ v, (r v).Small w) :
    mask w r leg = r := by
  have key (v a) : Keeps w r leg v a := fun p _ => ⟨(h v).fst a p, (h v).snd a p⟩
  funext v
  simp [mask,key]

open Classical in
theorem partition_mask [Finite V] (G : Map V) (x : Fin s → ℕ × ℕ) :
    G.partition (mask w r leg) leg x =
      if Legal w x then G.partition r leg x else 0 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  change (∑ᶠ a : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r a)
    then ∏ᶠ v, (mask w r leg v).wt (a v)
    else 0) = _
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  by_cases hx : Legal w x
  · rw [ite_eq_left hx, Map.partition_eq]
    apply Finset.sum_congr rfl
    intro a _
    split
    next ha =>
      refine Finset.prod_congr rfl (fun v _ => ite_eq_left ?_)
      rintro p ⟨i,hi⟩
      change Fits w (LocalRule.messages r a (v,p))
      rw [← hi, ha.leg]
      exact hx i
    next => rfl
  · rw [ite_eq_right hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    apply Finset.sum_eq_zero
    intro a _
    split
    next ha =>
      refine Finset.prod_eq_zero (Finset.mem_univ (leg i).1) (ite_eq_right ?_)
      intro h
      apply hi
      rw [← ha.leg]
      exact h (leg i).2 ⟨i,rfl⟩
    next => rfl

end mask

end Patch

open Patch Filter

theorem CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross K
  let M := 12000*K + 3
  refine ⟨M, by omega, fun L H _ _ => ?_⟩
  filter_upwards [Polygon.straighten cross (4*K) K (L+H), eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w straighten hw grow
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := (straighten s hs hsK P hp).exact_expansion hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => (u (σ i)).masked w, hc.trans ?_, fun i => (hu _).masked w, fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · conv => lhs; rw [← mask_id w r leg hr]
    simp only [Piece.masked, Piece.eval, partition_mask]
    by_cases hx : Legal w x
    · simp only [ite_eq_left hx]
      obtain ⟨y,rfl⟩ := to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseASpeed
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

set_option exponentiation.threshold 6000

namespace Loom

variable {s : Scale}

variable {L : Loom s} {row : Codec L.R}

theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

set_option exponentiation.threshold 6000

variable {slab : Slab s.arity} (c : Comp slab)

set_option maxRecDepth 4000000 in
theorem near [SparseGenus] {F : Host s} (h : Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact calls s)
    (by exact (by rename_i ec_h0; exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 2))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0)
    (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001) (nat_lit 0) (nat_lit 1))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.false (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s
    (nat_lit 1))))))))

theorem final [SparseGenus] [HasMeso] : CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨T,h⟩ := compress p z 100 le_rfl
  use T
  intro s hs F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩ : Nonempty (Comp a) :=
    h s hs _ (fun _ => arity_pos s) (fun _ => small_a)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((small c).fast) ((bus c).regular (bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact near c ha x⟩

end PhaseA

theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := PhaseA.final

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

/-! ## The compressed stage -/

namespace Stage

variable {A : Starter s} (E : Stage A)

/-! ## Exposing the grammar executions inward of bundle value -/

def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}

namespace Parent

variable {M : ℕ}

variable {G : Map V} {root : V → Bool} {p : V → Label M}

def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2

instance instDecidableChild {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance

theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]

theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)

theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc

/-- Induct from root(s) toward leaves. -/
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by

  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0

def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i

variable {s wt : V → ℕ}

theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl

theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)

theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, ite_eq_left hc] at single
  exact single.trans (Nat.le_add_left ..)

theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v

/-! ## Names by intervals -/

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i

theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (ite_eq_left e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])

variable {n : V → ℕ}

theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v

theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, ite_eq_right hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, ite_eq_left hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega

theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er

  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt

/-! ## Packaging the local certificates -/

variable {t u : ℕ}

def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0

def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i

def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2

def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)

theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩

theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2

theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)

  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))

/-- Local certificate for sums. -/
def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp

    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v

/-- Number-and-connect certificate. -/
def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'

    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩

end Parent
end Separator

theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme M B⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

/-! ## Local certificate -/

abbrev sums (M : ℕ) := Parent.sumScheme M 4
abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat

def merge (r : Label M) : Fin M := r.1.1

def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)

variable {G p}

def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)

variable {n : V → Fin M}

theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)

theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩

theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 3=2+1 from rfl, pow_succ]
    have : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2
    exact le_trans (by omega) (Nat.mul_le_mul_right (M+2) this)

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorConstruction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)

variable {M t : ℕ}

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 (Fin.last t)

variable {V : Type} [Fintype V]

def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)

variable (G : Map V) (n : V → Fin M)

theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by

    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK

def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2

theorem card (M t : ℕ) :
    Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add (M+2), pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left (Round.card M) _)

end Separator

open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    let Q := 2*a
    let b := 4*Q
    have hb : 4 * Q ≤ 2^b := (Nat.lt_two_pow_self).le
    refine ⟨1025^(4096*b) * (Q*4+1), _, ?_, fun M =>
      ⟨Separator.scheme M Q b le_rfl hb le_rfl, Separator.card M (4096*b)⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_fin _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)

abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)

abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))

abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)

abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

variable [Numeric]

theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.prod tot)
  have head := name.prod (v.prod (d.prod (name.array trials)))

  have one := head.prod (rows.array stats)
  have small : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (name.array small).prod (one.array small')

/-! ## Tree checks -/

theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w} (hw : Amount S 24 w) :
    Query S 28 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S 18 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Query.all ports (fun i => total.eq (h.nbr i).snd.snd)
  exact ((parentTest labelInfo hr).and eq).and (base.and agree)

/-! ## Header stats and checks -/

theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 31 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get s),
      fun t => (h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s),
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))

  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := Query.all stats (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact agree.and (sums.and eqs)

/-! ## Iteration -/

theorem test {e} (h : Info S 9 (input M t) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 34 (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have p := h.self.snd.fst
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact ((p.get 0).eq h.self.fst).and steps

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast
variable [Numeric]

theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _

    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel

variable (s : Scale)

set_option maxRecDepth 4000000 in
theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by exact (by rename_i ec_h0; exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoShrink s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoShrink s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 902) (instOfNatNat (nat_lit 902))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  have hb : 4 * Q s ≤ 2 ^ depth s := by exact (by rename_i ec_h0; exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s)) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 4) (nat_lit 2) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 902) (instOfNatNat (nat_lit 902))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))))
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.false
    (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 905) (instOfNatNat (nat_lit 905)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.false (@OfNat.ofNat Nat
    (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 905) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s)))))))
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by exact (by rename_i ec_h0; exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 1025) (instOfNatNat (nat_lit 1025))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoSize s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 1025) (instOfNatNat (nat_lit 1025))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (nat_lit 4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 1025) (instOfNatNat (nat_lit 1025))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 11)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s
    (nat_lit 1025) (nat_lit 11) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096)
    (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 905) (instOfNatNat (nat_lit 905)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 905) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
    (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s)
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 902) (instOfNatNat (nat_lit 902))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s
    (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s
    (nat_lit 4) (nat_lit 2) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0)
    (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))
    (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))
    (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
    (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))))
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoSize s) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))))
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 950) (instOfNatNat (nat_lit 950))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact (by rename_i ec_h0; exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (@OfNat.ofNat Nat (nat_lit 34) (instOfNatNat (nat_lit 34)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoBudget s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (@OfNat.ofNat Nat (nat_lit 34) (instOfNatNat (nat_lit 34)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoBudget s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (by rename_i ec_h0; exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 4) (nat_lit 2) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000)))))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (by rename_i ec_h0; exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 1024) (instOfNatNat (nat_lit 1024))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s)) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 1024) (instOfNatNat (nat_lit 1024))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1024) (instOfNatNat (nat_lit 1024))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1024) (nat_lit 10) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 902) (instOfNatNat (nat_lit 902))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000)))))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact (by rename_i ec_h0; exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 905) (instOfNatNat (nat_lit 905)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 905) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000))))))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩

end Separator.Fast

theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end


