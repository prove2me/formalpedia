-- Prove2me | Definitions.hex_ef.hex_a7.Def_OAIQ844VE200
-- name    : OAIQ844VE200
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:29:21.682069+00:00
-- url     : https://prove2.me/theorems/efa70cb1-0fd0-5507-a466-d490af454e09
-- title:
--   Definitions bundle OAIQ844VE200 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 374 declarations of OpenAI's Lean: 1 definition and 373 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.stage`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CostContradiction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CostContradiction.lean), [`EffectiveVojta_Obstruction_ObstructionOfNetworks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE169`, `OAIQ844VE181`, `OAIQ844VE182` and `OAIQ844VE183` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE598`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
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
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_54.hex_47.Def_OAIQ844VE169
import Definitions.hex_30.hex_1b.Def_OAIQ844VE181
import Definitions.hex_9a.hex_74.Def_OAIQ844VE182
import Definitions.hex_50.hex_5b.Def_OAIQ844VE183

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CostContradiction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incompatibility of decoding and height saving

Choose a prime that admits both residue data for the stage and price recovery
on the focus tensor. Activation of the decoder test gives an inequality that
contradicts the bounds on the prices of the stacks and the marked tensor.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Filter

namespace Stage

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}

local notation "incl" => Int.castRingHom (𝓞 ℚ)

theorem impossible (ht : d.SizeEstimates) (hd : d.Decodable) : False := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price ℚ
  have recovery : Recovery H := recovery_of_productFormulaAt H pf

  -- Stack bounds (in particular these prices are finite).
  have lower := d.C_lower H hd
  obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp (U_val_ne_bot ht menu lower)
  have upper := d.U_upper H
  rw [← hu, WithBot.coe_le_coe] at upper

  -- Select and prepare to test.
  obtain ⟨p, hp, r, red, R, b, back, focalSize, tailSize⟩ :=
    select_residue hd recovery (max 2 (Flat.width P.σ.scene.sites))
      (focal d.layout P.σ.scene.M P.σ.scene.A P.σ.scene.T P.σ.mstar)
      (focus P.σ.mstar (incl ∘ d.U) (incl ∘ d.C))
  have aspect := r.aspect_multi
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at aspect

  -- Activation would give an inequality at odds with our numbers.
  refine (Final.mismatch P.σ upper aspect).not_ge ?_
  refine activation (L := d.layout) P.σ.mstar_gt_one
    P.σ.scene.A_mem P.σ.scene.M_mem P.σ.scene.T_mem P.σ.scene.bonus
    ⟨_, rfl⟩ d.layout_supp ?_ ?_ ?_ ?_
    back (le_max_right ..) focalSize ?_
  · rw [cast_comm, hu]
  · rw [cast_comm]
    exact lower
  · have := H.width_nonneg _ P.σ.scene.sites_nonempty
    have := P.σ.zeta_pos
    unfold markingCost
    positivity
  · intro m hm hm'
    rw [cast_comm, cast_comm, WithBot.coe_add, ← nsmul_eq_mul, WithBot.coe_nsmul, hu]
    exact markedTensor_bound ht menu m hm hm'
  · rw [cast_comm, cast_comm]
    exact r.test R back.mid (le_max_left ..) tailSize

end Stage

/-- Incompatibility of transport and saving. -/
theorem eventually_undecodable : EventuallyUndecodable := by
  intro P u v
  filter_upwards [eventually_sizeEstimates P u v] with T ht d hr hc hD
  exact Stage.impossible (ht d hr hc hD)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-target obstruction from transport networks

Polarization and packet realization convert certificates for the distinguished
target into decoding data. A transport network then produces a stage of
polynomial size with residue data at arbitrarily large certificate primes.
For sufficiently large degree this contradicts `ProbeCost.eventually_undecodable`.

Only decoding at the target is required. The price argument needs a nonzero
determinant there and simulation congruences at the helper labels.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC Assembly Decoder Transport Filter Real PrimeTransport ProbeCost
open Fintype (card)

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} (w : Inputs P) (A : Fin P.σ.n → w.Axis → ℤ) {T q : ℕ}

theorem ec91635_4426_1_1305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_97) ec91635_4426_1_552 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91635_4426_1_97)) (Nat.mul n ec91635_4426_1_552) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P ec91635_4426_1_97 ec91635_4426_1_552

theorem ec91635_4426_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_431 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_29 P) (ec91635_4426_1_105 P) (ec91635_4426_1_50 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P)) (ec91635_4426_1_1336 P)

theorem ec91635_4426_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_364 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_450 P).2.2.2.2.2.2.1 (ec91635_4426_1_1337 P)

theorem ec91635_4426_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_116 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_843) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P (ec91635_4426_1_116 P) ec91635_4426_1_843 (nat_lit 65536) (ec91635_4426_1_1287 P ec91635_4426_1_504 (ec91635_4426_1_116 P) (ec91635_4426_1_1246 P) (ec91635_4426_1_1362 P))

theorem ec91635_4426_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_295 P) ec91635_4426_1_949 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_858 ec91635_4426_1_949) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1298 P (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) ec91635_4426_1_858 ec91635_4426_1_949 (ec91635_4426_1_1370 P)

theorem ec91635_4426_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_589 ec91635_4426_1_730) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1128 P ec91635_4426_1_589 ec91635_4426_1_730 Bool.false Bool.false (ec91635_4426_1_1127 P ec91635_4426_1_560 Bool.false (nat_lit 1273599) (ec91635_4426_1_1126 P ec91635_4426_1_108 ec91635_4426_1_53 ec91635_4426_1_444 ec91635_4426_1_368 (ec91635_4426_1_1131 P ec91635_4426_1_59 ec91635_4426_1_427 (nat_lit 10) (ec91635_4426_1_1121 P ec91635_4426_1_130 ec91635_4426_1_59 ec91635_4426_1_548 (ec91635_4426_1_1346 P))) (ec91635_4426_1_1120 P (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 408038988)) (ec91635_4426_1_1354 P)) ec91635_4426_1_159)) (ec91635_4426_1_1127 P ec91635_4426_1_706 Bool.false (nat_lit 1273599) (ec91635_4426_1_1125 P ec91635_4426_1_499 (ec91635_4426_1_73 P) ec91635_4426_1_472 ec91635_4426_1_456 (ec91635_4426_1_1121 P ec91635_4426_1_266 ec91635_4426_1_499 (ec91635_4426_1_920 P) (ec91635_4426_1_1281 P)) (ec91635_4426_1_1340 P) (ec91635_4426_1_1334 P)))

theorem ec91635_4426_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_483) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_483 ec91635_4426_1_59 (ec91635_4426_1_1230 P) (ec91635_4426_1_1379 P)

theorem ec91635_4426_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_4426_1_59)) (Nat.mul (nat_lit 10) ec91635_4426_1_825) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P ec91635_4426_1_59 ec91635_4426_1_825 (nat_lit 10) (ec91635_4426_1_1398 P)

theorem ec91635_4426_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_89 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_470) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_470 (ec91635_4426_1_89 P) (ec91635_4426_1_1223 P) (ec91635_4426_1_1399 P)

theorem ec91635_4426_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_53 ec91635_4426_1_802 → @Eq.{1} Real ec91635_4426_1_53 ec91635_4426_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_831 ec91635_4426_1_802) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P ec91635_4426_1_108 ec91635_4426_1_53 ec91635_4426_1_831 ec91635_4426_1_802 (ec91635_4426_1_1406 P)

theorem ec91635_4426_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_151 P) ec91635_4426_1_649 → @LE.le.{0} Real Real.instLE (ec91635_4426_1_89 P) (ec91635_4426_1_151 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_816 ec91635_4426_1_649) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1292 P (ec91635_4426_1_89 P) (ec91635_4426_1_151 P) ec91635_4426_1_816 ec91635_4426_1_649 (ec91635_4426_1_1414 P)

theorem ec91635_4426_1_1430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_462 ec91635_4426_1_53 (ec91635_4426_1_1217 P) (ec91635_4426_1_1415 P)

theorem ec91635_4426_1_1432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) ec91635_4426_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_462 ec91635_4426_1_53 (ec91635_4426_1_1217 P) (ec91635_4426_1_1415 P)

theorem ec91635_4426_1_1436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_717 ec91635_4426_1_938) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1128 P ec91635_4426_1_717 ec91635_4426_1_938 Bool.false Bool.false (ec91635_4426_1_1127 P ec91635_4426_1_692 Bool.false (nat_lit 12735999) (ec91635_4426_1_1126 P ec91635_4426_1_371 ec91635_4426_1_62 ec91635_4426_1_405 ec91635_4426_1_490 (ec91635_4426_1_1352 P) (ec91635_4426_1_1120 P ec91635_4426_1_339 ec91635_4426_1_62 (ec91635_4426_1_1078 P) (ec91635_4426_1_1123 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec91635_4426_1_1394 P)

theorem ec91635_4426_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_90 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_441) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_441 (ec91635_4426_1_90 P) (ec91635_4426_1_1210 P) (ec91635_4426_1_1431 P)

theorem ec91635_4426_1_1447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_441) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_441 (ec91635_4426_1_90 P) (ec91635_4426_1_1210 P) (ec91635_4426_1_1431 P)

theorem ec91635_4426_1_1455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_148 ec91635_4426_1_568 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_90 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_788 ec91635_4426_1_568) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1293 P (ec91635_4426_1_90 P) ec91635_4426_1_148 ec91635_4426_1_788 ec91635_4426_1_568 (ec91635_4426_1_1446 P)

theorem ec91635_4426_1_1456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_153 P) ec91635_4426_1_755 → @Eq.{1} Real (ec91635_4426_1_153 P) (ec91635_4426_1_90 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_794 ec91635_4426_1_755) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P (ec91635_4426_1_90 P) (ec91635_4426_1_153 P) ec91635_4426_1_794 ec91635_4426_1_755 (ec91635_4426_1_1447 P)

theorem ec91635_4426_1_1465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) ec91635_4426_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_416) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_416 ec91635_4426_1_62 (ec91635_4426_1_1202 P) (ec91635_4426_1_1448 P)

theorem ec91635_4426_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_416) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_416 ec91635_4426_1_62 (ec91635_4426_1_1202 P) (ec91635_4426_1_1448 P)

theorem ec91635_4426_1_1475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_4426_1_62)) (Nat.mul (nat_lit 10) ec91635_4426_1_783) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P ec91635_4426_1_62 ec91635_4426_1_783 (nat_lit 10) (ec91635_4426_1_1467 P)

theorem ec91635_4426_1_1480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_412) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_412 (ec91635_4426_1_153 P) (ec91635_4426_1_1193 P) (ec91635_4426_1_1466 P)

theorem ec91635_4426_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_412) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_412 (ec91635_4426_1_153 P) (ec91635_4426_1_1193 P) (ec91635_4426_1_1466 P)

theorem ec91635_4426_1_1489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_53) ec91635_4426_1_810 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_102 ec91635_4426_1_53)) (Nat.add ec91635_4426_1_793 ec91635_4426_1_810) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1291 P ec91635_4426_1_102 ec91635_4426_1_53 ec91635_4426_1_793 ec91635_4426_1_810 (ec91635_4426_1_1475 P)

theorem ec91635_4426_1_1492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_153 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_753) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P (ec91635_4426_1_153 P) ec91635_4426_1_753 (nat_lit 65536) (ec91635_4426_1_1482 P)

theorem ec91635_4426_1_1497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_387 ec91635_4426_1_58 (ec91635_4426_1_1186 P) (ec91635_4426_1_1481 P)

theorem ec91635_4426_1_1498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) ec91635_4426_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_387 ec91635_4426_1_58 (ec91635_4426_1_1186 P) (ec91635_4426_1_1481 P)

theorem ec91635_4426_1_1511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_314 P) ec91635_4426_1_929 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_780 ec91635_4426_1_929) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1298 P (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) ec91635_4426_1_780 ec91635_4426_1_929 (ec91635_4426_1_1492 P)

theorem ec91635_4426_1_1517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_499 ec91635_4426_1_723 → @Eq.{1} Real ec91635_4426_1_499 ec91635_4426_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_746 ec91635_4426_1_723) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P ec91635_4426_1_58 ec91635_4426_1_499 ec91635_4426_1_746 ec91635_4426_1_723 (ec91635_4426_1_1497 P)

theorem ec91635_4426_1_1520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_376 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_1181 P) (ec91635_4426_1_1496 P)

theorem ec91635_4426_1_1533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_499) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_358) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_358 ec91635_4426_1_499 (ec91635_4426_1_1160 P) (ec91635_4426_1_1521 P)

theorem ec91635_4426_1_1535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) ec91635_4426_1_499 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_358) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_358 ec91635_4426_1_499 (ec91635_4426_1_1160 P) (ec91635_4426_1_1521 P)

theorem ec91635_4426_1_1545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_73 P) ec91635_4426_1_697 → @LE.le.{0} Real Real.instLE ec91635_4426_1_499 (ec91635_4426_1_73 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_726 ec91635_4426_1_697) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1292 P ec91635_4426_1_499 (ec91635_4426_1_73 P) ec91635_4426_1_726 ec91635_4426_1_697 (ec91635_4426_1_1533 P)

theorem ec91635_4426_1_1546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_98 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_331 (ec91635_4426_1_98 P) (ec91635_4426_1_1152 P) (ec91635_4426_1_1534 P)

theorem ec91635_4426_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_98 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_331 (ec91635_4426_1_98 P) (ec91635_4426_1_1152 P) (ec91635_4426_1_1534 P)

theorem ec91635_4426_1_1552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_1048 ec91635_4426_1_1081) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1372 P (ec91635_4426_1_1436 P)

theorem ec91635_4426_1_1561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_148 ec91635_4426_1_568 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_98 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_711 ec91635_4426_1_568) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1293 P (ec91635_4426_1_98 P) ec91635_4426_1_148 ec91635_4426_1_711 ec91635_4426_1_568 (ec91635_4426_1_1546 P)

theorem ec91635_4426_1_1562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4426_1_733 → @LE.le.{0} Real Real.instLE (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_709 ec91635_4426_1_733) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1292 P (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4426_1_709 ec91635_4426_1_733 (ec91635_4426_1_1548 P)

theorem ec91635_4426_1_1563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_73 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_306 (ec91635_4426_1_73 P) (ec91635_4426_1_1141 P) (ec91635_4426_1_1547 P)

theorem ec91635_4426_1_1565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_73 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_306 (ec91635_4426_1_73 P) (ec91635_4426_1_1141 P) (ec91635_4426_1_1547 P)

theorem ec91635_4426_1_1573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec91635_4426_1_73 P))) (Nat.mul (nat_lit 200) ec91635_4426_1_689) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P (ec91635_4426_1_73 P) ec91635_4426_1_689 (nat_lit 200) (ec91635_4426_1_1565 P)

theorem ec91635_4426_1_1577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_382 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_289) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_289 (ec91635_4426_1_382 P) (ec91635_4426_1_1110 P) (ec91635_4426_1_1564 P)

theorem ec91635_4426_1_1579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_382 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_289) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_289 (ec91635_4426_1_382 P) (ec91635_4426_1_1110 P) (ec91635_4426_1_1564 P)

theorem ec91635_4426_1_1588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_382 P) ec91635_4426_1_677 → @Eq.{1} Real (ec91635_4426_1_382 P) (ec91635_4426_1_124 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_710 ec91635_4426_1_677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P (ec91635_4426_1_124 P) (ec91635_4426_1_382 P) ec91635_4426_1_710 ec91635_4426_1_677 (ec91635_4426_1_1573 P)

theorem ec91635_4426_1_1590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_247 (ec91635_4426_1_151 P) (ec91635_4426_1_1086 P) (ec91635_4426_1_1578 P)

theorem ec91635_4426_1_1591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_247 (ec91635_4426_1_151 P) (ec91635_4426_1_1086 P) (ec91635_4426_1_1578 P)

theorem ec91635_4426_1_1600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4426_1_53 ec91635_4426_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_831 ec91635_4426_1_802) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1422 P (ec91635_4426_1_1432 P)

theorem ec91635_4426_1_1601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_831 ec91635_4426_1_802) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1600 P ec91635_4426_1_159

theorem ec91635_4426_1_1607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_382 P)) ec91635_4426_1_683 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_151 P) (ec91635_4426_1_382 P))) (Nat.add ec91635_4426_1_650 ec91635_4426_1_683) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1291 P (ec91635_4426_1_151 P) (ec91635_4426_1_382 P) ec91635_4426_1_650 ec91635_4426_1_683 (ec91635_4426_1_1591 P)

theorem ec91635_4426_1_1615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 655359999)) ec91635_4426_1_1035) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1035 Bool.false (nat_lit 655359999) (ec91635_4426_1_1601 P)

theorem ec91635_4426_1_1619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_4426_1_371) (Nat.mul (nat_lit 100) ec91635_4426_1_632) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1307 P (nat_lit 100) (ec91635_4426_1_1608 P)

theorem ec91635_4426_1_1623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_62 ec91635_4426_1_768 → @Eq.{1} Real ec91635_4426_1_62 ec91635_4426_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_629 ec91635_4426_1_768) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P ec91635_4426_1_371 ec91635_4426_1_62 ec91635_4426_1_629 ec91635_4426_1_768 (ec91635_4426_1_1610 P)

theorem ec91635_4426_1_1624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_478 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_123 (ec91635_4426_1_478 P) (ec91635_4426_1_932 P) (ec91635_4426_1_1609 P)

theorem ec91635_4426_1_1625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_123 (ec91635_4426_1_478 P) (ec91635_4426_1_932 P) (ec91635_4426_1_1609 P)

theorem ec91635_4426_1_1633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_958 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1043 ec91635_4426_1_958) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1043 ec91635_4426_1_958 Bool.false Bool.false (ec91635_4426_1_1615 P)

theorem ec91635_4426_1_1638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_478 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_607) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P (ec91635_4426_1_478 P) ec91635_4426_1_607 (nat_lit 65536) (ec91635_4426_1_1624 P)

theorem ec91635_4426_1_1661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_471 P) ec91635_4426_1_148) ec91635_4426_1_905 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_478 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_471 P) ec91635_4426_1_148) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_623 ec91635_4426_1_905) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1298 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_478 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_471 P) ec91635_4426_1_148) ec91635_4426_1_623 ec91635_4426_1_905 (ec91635_4426_1_1638 P)

theorem ec91635_4426_1_1671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1038459371706965525818691184606042048)) (ec91635_4426_1_1659 P)

theorem ec91635_4426_1_1675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_148 ec91635_4426_1_568 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_471 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_569 ec91635_4426_1_568) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1293 P (ec91635_4426_1_471 P) ec91635_4426_1_148 ec91635_4426_1_569 ec91635_4426_1_568 (ec91635_4426_1_1657 P)

theorem ec91635_4426_1_1682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_102 ec91635_4426_1_53)) (Nat.add ec91635_4426_1_793 ec91635_4426_1_810) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1489 P (ec91635_4426_1_1430 P)

theorem ec91635_4426_1_1685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91635_4426_1_97)) (Nat.mul (nat_lit 18446744073709551616) ec91635_4426_1_552) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1305 P (nat_lit 18446744073709551616) (ec91635_4426_1_1671 P)

theorem ec91635_4426_1_1686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91635_4426_1_97) (Nat.mul (nat_lit 1048576) ec91635_4426_1_550) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1290 P ec91635_4426_1_97 ec91635_4426_1_550 (nat_lit 1048576) (ec91635_4426_1_1672 P)

theorem ec91635_4426_1_1687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91635_4426_1_97)) (Nat.mul (nat_lit 69) ec91635_4426_1_552) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1305 P (nat_lit 69) (ec91635_4426_1_1671 P)

theorem ec91635_4426_1_1707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_58 ec91635_4426_1_743 → @Eq.{1} Real ec91635_4426_1_58 ec91635_4426_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1015 ec91635_4426_1_743) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P ec91635_4426_1_248 ec91635_4426_1_58 ec91635_4426_1_1015 ec91635_4426_1_743 (ec91635_4426_1_1682 P)

theorem ec91635_4426_1_1709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_392 ec91635_4426_1_654 → @LT.lt.{0} Real Real.instLT ec91635_4426_1_162 ec91635_4426_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_562 ec91635_4426_1_654) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1298 P ec91635_4426_1_162 ec91635_4426_1_392 ec91635_4426_1_562 ec91635_4426_1_654 (ec91635_4426_1_1687 P)

theorem ec91635_4426_1_1710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_56 P) ec91635_4426_1_857 → @LT.lt.{0} Real Real.instLT ec91635_4426_1_144 (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_564 ec91635_4426_1_857) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1298 P ec91635_4426_1_144 (ec91635_4426_1_56 P) ec91635_4426_1_564 ec91635_4426_1_857 (ec91635_4426_1_1685 P)

theorem ec91635_4426_1_1716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_153 P) (ec91635_4426_1_90 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_794 ec91635_4426_1_755) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1456 P (ec91635_4426_1_1480 P)

theorem ec91635_4426_1_1717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_794 ec91635_4426_1_755) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1716 P (ec91635_4426_1_113 P)

theorem ec91635_4426_1_1733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 214748364799)) ec91635_4426_1_999) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_999 Bool.false (nat_lit 214748364799) (ec91635_4426_1_1717 P)

theorem ec91635_4426_1_1774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4426_1_89 P) (ec91635_4426_1_151 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_816 ec91635_4426_1_649) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1425 P (ec91635_4426_1_1590 P)

theorem ec91635_4426_1_1775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_816 ec91635_4426_1_649) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1774 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91635_4426_1_29 P) (ec91635_4426_1_105 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P) (ec91635_4426_1_50 P))

theorem ec91635_4426_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_144 (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_564 ec91635_4426_1_857) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1710 P (ec91635_4426_1_1288 P ec91635_4426_1_520 (ec91635_4426_1_56 P) (ec91635_4426_1_1249 P) (ec91635_4426_1_1359 P))

theorem ec91635_4426_1_1781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 3276799)) ec91635_4426_1_974) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_974 Bool.false (nat_lit 3276799) (ec91635_4426_1_1775 P)

theorem ec91635_4426_1_1793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4426_1_499 ec91635_4426_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_746 ec91635_4426_1_723) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1517 P (ec91635_4426_1_1535 P)

theorem ec91635_4426_1_1794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_746 ec91635_4426_1_723) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1793 P ec91635_4426_1_740

theorem ec91635_4426_1_1800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1196 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_982 ec91635_4426_1_1196) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_982 ec91635_4426_1_1196 Bool.false Bool.true (ec91635_4426_1_1781 P)

theorem ec91635_4426_1_1802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 25599999)) ec91635_4426_1_986) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_986 Bool.false (nat_lit 25599999) (ec91635_4426_1_1791 P)

theorem ec91635_4426_1_1803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 655359999)) ec91635_4426_1_968) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_968 Bool.false (nat_lit 655359999) (ec91635_4426_1_1794 P)

theorem ec91635_4426_1_1814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_1107 ec91635_4426_1_1183) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1518 P (ec91635_4426_1_1552 P)

theorem ec91635_4426_1_1815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_588 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_993 ec91635_4426_1_588) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_993 ec91635_4426_1_588 Bool.false Bool.true (ec91635_4426_1_1802 P)

theorem ec91635_4426_1_1820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1132 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_976 ec91635_4426_1_1132) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_976 ec91635_4426_1_1132 Bool.false Bool.false (ec91635_4426_1_1803 P)

theorem ec91635_4426_1_1821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_709 ec91635_4426_1_733) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1562 P (ec91635_4426_1_1520 P)

theorem ec91635_4426_1_1822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_709 ec91635_4426_1_733) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1821 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K_lo P)

theorem ec91635_4426_1_1827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4426_1_62 ec91635_4426_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_629 ec91635_4426_1_768) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1623 P (ec91635_4426_1_1465 P)

theorem ec91635_4426_1_1828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_629 ec91635_4426_1_768) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1827 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec91635_4426_1_1832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 3276799)) ec91635_4426_1_959) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_959 Bool.false (nat_lit 3276799) (ec91635_4426_1_1822 P)

theorem ec91635_4426_1_1837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 6553599999)) ec91635_4426_1_955) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_955 Bool.false (nat_lit 6553599999) (ec91635_4426_1_1828 P)

theorem ec91635_4426_1_1838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_564 ec91635_4426_1_857) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1776 P (ec91635_4426_1_75 P ec91635_4426_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_56 P) ec91635_4426_1_144) (ec91635_4426_1_103 P) ec91635_4426_1_465 (ec91635_4426_1_110 (ec91635_4426_1_56 P) ec91635_4426_1_97 (ec91635_4426_1_65 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) (Nat.add ec91635_4426_1_583 ec91635_4426_1_566) ec91635_4426_1_465 (ec91635_4426_1_103 P) (Nat.add ec91635_4426_1_281 ec91635_4426_1_335) (ec91635_4426_1_214 ec91635_4426_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_4426_1_798 P) ec91635_4426_1_152 ec91635_4426_1_389 ec91635_4426_1_281 ec91635_4426_1_335 (ec91635_4426_1_797 P ec91635_4426_1_11 ec91635_4426_1_152 ec91635_4426_1_244 (ec91635_4426_1_1179 P)) (ec91635_4426_1_806 P ec91635_4426_1_371 ec91635_4426_1_301 (nat_lit 64) (ec91635_4426_1_797 P ec91635_4426_1_66 ec91635_4426_1_371 ec91635_4426_1_398 (ec91635_4426_1_1114 P)))) (ec91635_4426_1_801 P ec91635_4426_1_132 (ec91635_4426_1_103 P) ec91635_4426_1_573 (ec91635_4426_1_799 P)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec91635_4426_1_812 P ec91635_4426_1_583 ec91635_4426_1_566 Bool.true Bool.true (ec91635_4426_1_812 P ec91635_4426_1_341 ec91635_4426_1_475 Bool.false Bool.true (ec91635_4426_1_809 P ec91635_4426_1_316 Bool.false (nat_lit 9) (ec91635_4426_1_813 P ec91635_4426_1_152 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_268 (nat_lit 0) (ec91635_4426_1_801 P ec91635_4426_1_11 ec91635_4426_1_152 ec91635_4426_1_244 (ec91635_4426_1_1179 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91635_4426_1_798 P)) ec91635_4426_1_260)) (ec91635_4426_1_809 P ec91635_4426_1_459 Bool.true (nat_lit 63) (ec91635_4426_1_811 P ec91635_4426_1_391 ec91635_4426_1_157 ec91635_4426_1_330 ec91635_4426_1_270 (ec91635_4426_1_805 P ec91635_4426_1_371 ec91635_4426_1_319 (nat_lit 10) (ec91635_4426_1_801 P ec91635_4426_1_66 ec91635_4426_1_371 ec91635_4426_1_398 (ec91635_4426_1_1114 P))) (ec91635_4426_1_806 P ec91635_4426_1_97 ec91635_4426_1_228 (nat_lit 7) (ec91635_4426_1_1221 P)) ec91635_4426_1_1282))) (ec91635_4426_1_812 P ec91635_4426_1_477 ec91635_4426_1_323 Bool.false Bool.true (ec91635_4426_1_809 P ec91635_4426_1_451 Bool.false (nat_lit 9) (ec91635_4426_1_813 P ec91635_4426_1_166 (ec91635_4426_1_103 P) ec91635_4426_1_282 ec91635_4426_1_329 (ec91635_4426_1_805 P ec91635_4426_1_97 ec91635_4426_1_216 (nat_lit 10000000000) (ec91635_4426_1_801 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec91635_4426_1_1204 P))) (ec91635_4426_1_797 P ec91635_4426_1_132 (ec91635_4426_1_103 P) ec91635_4426_1_573 (ec91635_4426_1_799 P)) (ec91635_4426_1_169 (ec91635_4426_1_37 P) (ec91635_4426_1_103 P) (ec91635_4426_1_169 ec91635_4426_1_487 (ec91635_4426_1_37 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec91635_4426_1_487 ec91635_4426_1_166 ec91635_4426_1_772) (ec91635_4426_1_25 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec91635_4426_1_103 P) (ec91635_4426_1_37 P) (ec91635_4426_1_63 P))))) (ec91635_4426_1_809 P ec91635_4426_1_290 Bool.true (nat_lit 99999999551) (ec91635_4426_1_811 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 (nat_lit 0) ec91635_4426_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_4426_1_798 P)) (ec91635_4426_1_1221 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

theorem ec91635_4426_1_1843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_966 ec91635_4426_1_1008) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_966 ec91635_4426_1_1008 Bool.false Bool.false (ec91635_4426_1_1832 P)

theorem ec91635_4426_1_1844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec91635_4426_1_499 (ec91635_4426_1_73 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_726 ec91635_4426_1_697) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1545 P (ec91635_4426_1_1563 P)

theorem ec91635_4426_1_1848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 14073748835532799)) ec91635_4426_1_975) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_975 Bool.true (nat_lit 14073748835532799) (ec91635_4426_1_1838 P)

theorem ec91635_4426_1_1849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_962 ec91635_4426_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_962 ec91635_4426_1_1162 Bool.false Bool.false (ec91635_4426_1_1837 P)

theorem ec91635_4426_1_1852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_726 ec91635_4426_1_697) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1844 P (ec91635_4426_1_1334 P)

theorem ec91635_4426_1_1853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_90 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_788 ec91635_4426_1_568) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1455 P (ec91635_4426_1_1686 P)

theorem ec91635_4426_1_1854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_864 ec91635_4426_1_1052) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1847 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91635_4426_1_685 P) (ec91635_4426_1_471 P) Bool.true (nat_lit 390) (nat_lit 1) (ec91635_4426_1_830 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec91635_4426_1_1337 P))

theorem ec91635_4426_1_1857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 655359999)) ec91635_4426_1_954) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_954 Bool.false (nat_lit 655359999) (ec91635_4426_1_1852 P)

theorem ec91635_4426_1_1862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52428799)) ec91635_4426_1_1149) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1149 Bool.false (nat_lit 52428799) (ec91635_4426_1_1854 P)

theorem ec91635_4426_1_1863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_446 P) (ec91635_4426_1_382 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) (Nat.add ec91635_4426_1_1107 ec91635_4426_1_1183) (ec91635_4426_1_446 P) (ec91635_4426_1_382 P) (Nat.add ec91635_4426_1_456 ec91635_4426_1_425) (ec91635_4426_1_362 ec91635_4426_1_191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_4426_1_1124 P) (ec91635_4426_1_73 P) ec91635_4426_1_393 ec91635_4426_1_456 ec91635_4426_1_425 (ec91635_4426_1_1340 P) (ec91635_4426_1_1153 P (nat_lit 8) (ec91635_4426_1_1351 P))) (ec91635_4426_1_1121 P ec91635_4426_1_191 (ec91635_4426_1_382 P) ec91635_4426_1_676 (ec91635_4426_1_1341 P)) (nat_lit 6399) (@Eq.refl.{1} Bool Bool.true) (ec91635_4426_1_1814 P)

theorem ec91635_4426_1_1866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_977 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1150 ec91635_4426_1_977) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1150 ec91635_4426_1_977 Bool.false Bool.true (ec91635_4426_1_1862 P)

theorem ec91635_4426_1_1867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_382 P) (ec91635_4426_1_124 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_710 ec91635_4426_1_677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1588 P (ec91635_4426_1_1579 P)

theorem ec91635_4426_1_1868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_710 ec91635_4426_1_677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1867 P (ec91635_4426_1_296 P)

theorem ec91635_4426_1_1871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_364 P) (ec91635_4426_1_80 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_364 P) (ec91635_4426_1_80 P)) (ec91635_4426_1_382 P) (ec91635_4426_1_446 P) (ec91635_4426_1_109 (ec91635_4426_1_364 P) (ec91635_4426_1_37 P) (ec91635_4426_1_1336 P)) (ec91635_4426_1_1863 P)

theorem ec91635_4426_1_1872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_80 P) (ec91635_4426_1_364 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_375 P (ec91635_4426_1_80 P) (ec91635_4426_1_1871 P)

theorem ec91635_4426_1_1873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 3276799)) ec91635_4426_1_947) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_947 Bool.false (nat_lit 3276799) (ec91635_4426_1_1868 P)

theorem ec91635_4426_1_1875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_151 P) (ec91635_4426_1_382 P))) (Nat.add ec91635_4426_1_650 ec91635_4426_1_683) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1607 P (ec91635_4426_1_1577 P)

theorem ec91635_4426_1_1876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4426_1_58 ec91635_4426_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1015 ec91635_4426_1_743) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1707 P (ec91635_4426_1_1498 P)

theorem ec91635_4426_1_1877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1015 ec91635_4426_1_743) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1876 P ec91635_4426_1_255

theorem ec91635_4426_1_1885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_478 P) ec91635_4426_1_605 → @Eq.{1} Real (ec91635_4426_1_478 P) (ec91635_4426_1_460 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_936 ec91635_4426_1_605) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P (ec91635_4426_1_460 P) (ec91635_4426_1_478 P) ec91635_4426_1_936 ec91635_4426_1_605 (ec91635_4426_1_1875 P)

theorem ec91635_4426_1_1886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1185 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_951 ec91635_4426_1_1185) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_951 ec91635_4426_1_1185 Bool.false Bool.false (ec91635_4426_1_1873 P)

theorem ec91635_4426_1_1887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 655359999)) ec91635_4426_1_1119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1119 Bool.false (nat_lit 655359999) (ec91635_4426_1_1877 P)

theorem ec91635_4426_1_1897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_98 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_711 ec91635_4426_1_568) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1561 P (ec91635_4426_1_1686 P)

theorem ec91635_4426_1_1898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_823 ec91635_4426_1_1046) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1893 P (ec91635_4426_1_1339 P)

theorem ec91635_4426_1_1902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52428799)) ec91635_4426_1_1142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1142 Bool.false (nat_lit 52428799) (ec91635_4426_1_1898 P)

theorem ec91635_4426_1_1904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_858 ec91635_4426_1_949) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1385 P (ec91635_4426_1_1853 P)

theorem ec91635_4426_1_1905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_858 ec91635_4426_1_949) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1904 P (ec91635_4426_1_366 P)

theorem ec91635_4426_1_1907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 214748364799)) ec91635_4426_1_1113) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1113 Bool.true (nat_lit 214748364799) (ec91635_4426_1_1905 P)

theorem ec91635_4426_1_1916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_162 ec91635_4426_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_562 ec91635_4426_1_654) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1709 P (ec91635_4426_1_1619 P)

theorem ec91635_4426_1_1917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_562 ec91635_4426_1_654) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1916 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec91635_4426_1_1922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 217599997)) ec91635_4426_1_918) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_918 Bool.true (nat_lit 217599997) (ec91635_4426_1_1917 P)

theorem ec91635_4426_1_1926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_715 P) (ec91635_4426_1_119 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_621 ec91635_4426_1_820) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1813 P (ec91635_4426_1_1509 P)

theorem ec91635_4426_1_1928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_471 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_569 ec91635_4426_1_568) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1675 P (ec91635_4426_1_1686 P)

theorem ec91635_4426_1_1929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1158 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_924 ec91635_4426_1_1158) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_924 ec91635_4426_1_1158 Bool.true Bool.false (ec91635_4426_1_1922 P)

theorem ec91635_4426_1_1951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_827 ec91635_4426_1_789) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1824 P (ec91635_4426_1_1652 P)

theorem ec91635_4426_1_1959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 14757170078986272767999)) ec91635_4426_1_1019) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1019 Bool.true (nat_lit 14757170078986272767999) (ec91635_4426_1_1951 P)

theorem ec91635_4426_1_1960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_780 ec91635_4426_1_929) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1511 P (ec91635_4426_1_1897 P)

theorem ec91635_4426_1_1961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_780 ec91635_4426_1_929) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1960 P (ec91635_4426_1_397 P)

theorem ec91635_4426_1_1963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_988 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1032 ec91635_4426_1_988) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1032 ec91635_4426_1_988 Bool.true Bool.true (ec91635_4426_1_1959 P)

theorem ec91635_4426_1_1964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 3276799)) ec91635_4426_1_1084) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1084 Bool.true (nat_lit 3276799) (ec91635_4426_1_1961 P)

theorem ec91635_4426_1_1966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_993 ec91635_4426_1_588) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1815 P (ec91635_4426_1_1726 P)

theorem ec91635_4426_1_1968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1043 ec91635_4426_1_958) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1633 P (ec91635_4426_1_1857 P)

theorem ec91635_4426_1_1969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1115 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1090 ec91635_4426_1_1115) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1090 ec91635_4426_1_1115 Bool.true Bool.true (ec91635_4426_1_1964 P)

theorem ec91635_4426_1_1971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1190 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1097 ec91635_4426_1_1190) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1097 ec91635_4426_1_1190 Bool.true Bool.true (ec91635_4426_1_1966 P)

theorem ec91635_4426_1_1977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_966 ec91635_4426_1_1008) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1843 P (ec91635_4426_1_1733 P)

theorem ec91635_4426_1_1978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_619 ec91635_4426_1_818) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1894 P (ec91635_4426_1_1606 P)

theorem ec91635_4426_1_1979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_478 P) (ec91635_4426_1_460 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_936 ec91635_4426_1_605) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1885 P (ec91635_4426_1_1625 P)

theorem ec91635_4426_1_1983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 3777835540220485828607374)) ec91635_4426_1_970) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_970 Bool.true (nat_lit 3777835540220485828607374) (ec91635_4426_1_1978 P)

theorem ec91635_4426_1_1985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_936 ec91635_4426_1_605) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1979 P (ec91635_4426_1_1339 P)

theorem ec91635_4426_1_1990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 3276799)) ec91635_4426_1_1051) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1051 Bool.false (nat_lit 3276799) (ec91635_4426_1_1985 P)

theorem ec91635_4426_1_1992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_859 ec91635_4426_1_928) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1986 P (ec91635_4426_1_1335 P)

theorem ec91635_4426_1_1994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_985 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1055 ec91635_4426_1_985) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1055 ec91635_4426_1_985 Bool.false Bool.true (ec91635_4426_1_1990 P)

theorem ec91635_4426_1_1995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 159999)) ec91635_4426_1_1102) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1102 Bool.true (nat_lit 159999) (ec91635_4426_1_1992 P)

theorem ec91635_4426_1_1997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_791 ec91635_4426_1_950) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1996 P (ec91635_4426_1_366 P)

theorem ec91635_4426_1_1999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 225176545394687999)) ec91635_4426_1_1100) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1100 Bool.true (nat_lit 225176545394687999) (ec91635_4426_1_1997 P)

theorem ec91635_4426_1_2000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1106 ec91635_4426_1_1145) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1106 ec91635_4426_1_1145 Bool.true Bool.false (ec91635_4426_1_1995 P)

theorem ec91635_4426_1_2001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1207 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1104 ec91635_4426_1_1207) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1104 ec91635_4426_1_1207 Bool.true Bool.true (ec91635_4426_1_1999 P)

theorem ec91635_4426_1_2003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_778 ec91635_4426_1_939) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2002 P (ec91635_4426_1_297 P)

theorem ec91635_4426_1_2004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52427999)) ec91635_4426_1_1093) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1093 Bool.true (nat_lit 52427999) (ec91635_4426_1_2003 P)

theorem ec91635_4426_1_2006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_741 ec91635_4426_1_934) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2005 P (ec91635_4426_1_397 P)

theorem ec91635_4426_1_2007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_478 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_471 P) ec91635_4426_1_148) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_623 ec91635_4426_1_905) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1661 P (ec91635_4426_1_1928 P)

theorem ec91635_4426_1_2008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_623 ec91635_4426_1_905) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2007 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4426_1_471 P)).2.1 ((ec91635_4426_1_450 P).1 (ec91635_4426_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91635_4426_1_37 P) ec91635_4426_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1))

theorem ec91635_4426_1_2009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 3435921407999)) ec91635_4426_1_1083) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1083 Bool.true (nat_lit 3435921407999) (ec91635_4426_1_2006 P)

theorem ec91635_4426_1_2010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 49)) ec91635_4426_1_1022) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1022 Bool.true (nat_lit 49) (ec91635_4426_1_2008 P)

theorem ec91635_4426_1_2011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1095 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1085 ec91635_4426_1_1095) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1085 ec91635_4426_1_1095 Bool.true Bool.true (ec91635_4426_1_2009 P)

theorem ec91635_4426_1_2012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1174 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1028 ec91635_4426_1_1174) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1028 ec91635_4426_1_1174 Bool.true Bool.true (ec91635_4426_1_2010 P)

theorem ec91635_4426_1_2013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_976 ec91635_4426_1_1132) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1820 P (ec91635_4426_1_1887 P)

theorem ec91635_4426_1_2020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_681 ec91635_4426_1_818) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1884 P (ec91635_4426_1_1872 P)

theorem ec91635_4426_1_2022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 624)) ec91635_4426_1_981) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_981 Bool.true (nat_lit 624) (ec91635_4426_1_2020 P)

theorem ec91635_4426_1_2037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_962 ec91635_4426_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1849 P (ec91635_4426_1_1968 P)

theorem ec91635_4426_1_2038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1055 ec91635_4426_1_985) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1994 P (ec91635_4426_1_1848 P)

theorem ec91635_4426_1_2039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1150 ec91635_4426_1_977) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1866 P (ec91635_4426_1_1983 P)

theorem ec91635_4426_1_2040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1170 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1195 ec91635_4426_1_1170) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1195 ec91635_4426_1_1170 Bool.true Bool.true (ec91635_4426_1_2039 P)

theorem ec91635_4426_1_2041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1090 ec91635_4426_1_1115) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1969 P (ec91635_4426_1_1907 P)

theorem ec91635_4426_1_2045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1106 ec91635_4426_1_1145) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2000 P (ec91635_4426_1_1902 P)

theorem ec91635_4426_1_2046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_924 ec91635_4426_1_1158) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1929 P (ec91635_4426_1_1977 P)

theorem ec91635_4426_1_2049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_951 ec91635_4426_1_1185) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1886 P (ec91635_4426_1_2013 P)

theorem ec91635_4426_1_2050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1214 ec91635_4426_1_1201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1214 ec91635_4426_1_1201 Bool.false Bool.false (ec91635_4426_1_2049 P)

theorem ec91635_4426_1_2055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_982 ec91635_4426_1_1196) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1800 P (ec91635_4426_1_2041 P)

theorem ec91635_4426_1_2056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1212 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1225 ec91635_4426_1_1212) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1225 ec91635_4426_1_1212 Bool.true Bool.true (ec91635_4426_1_2055 P)

theorem ec91635_4426_1_2057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1032 ec91635_4426_1_988) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1963 P (ec91635_4426_1_2022 P)

theorem ec91635_4426_1_2058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1085 ec91635_4426_1_1095) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2011 P (ec91635_4426_1_2004 P)

theorem ec91635_4426_1_2066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1097 ec91635_4426_1_1190) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1971 P (ec91635_4426_1_2046 P)

theorem ec91635_4426_1_2067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1232 ec91635_4426_1_1257) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1232 ec91635_4426_1_1257 Bool.true Bool.false (ec91635_4426_1_2066 P)

theorem ec91635_4426_1_2068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1045 ec91635_4426_1_1188) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1779 P (ec91635_4426_1_2058 P)

theorem ec91635_4426_1_2069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1028 ec91635_4426_1_1174) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2012 P (ec91635_4426_1_2038 P)

theorem ec91635_4426_1_2070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1104 ec91635_4426_1_1207) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2001 P (ec91635_4426_1_2045 P)

theorem ec91635_4426_1_2071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1244 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1241 ec91635_4426_1_1244) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1241 ec91635_4426_1_1244 Bool.true Bool.true (ec91635_4426_1_2070 P)

theorem ec91635_4426_1_2076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1214 ec91635_4426_1_1201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2050 P (ec91635_4426_1_2037 P)

theorem ec91635_4426_1_2077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1279 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1261 ec91635_4426_1_1279) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1261 ec91635_4426_1_1279 Bool.false Bool.true (ec91635_4426_1_2076 P)

theorem ec91635_4426_1_2079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1195 ec91635_4426_1_1170) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2040 P (ec91635_4426_1_2057 P)

theorem ec91635_4426_1_2080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1237 ec91635_4426_1_1226) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2030 P (ec91635_4426_1_2068 P)

theorem ec91635_4426_1_2081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1328 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1309 ec91635_4426_1_1328) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1309 ec91635_4426_1_1328 Bool.true Bool.true (ec91635_4426_1_2080 P)

theorem ec91635_4426_1_2084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1225 ec91635_4426_1_1212) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2056 P (ec91635_4426_1_2069 P)

theorem ec91635_4426_1_2085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1232 ec91635_4426_1_1257) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2067 P (ec91635_4426_1_2065 P)

theorem ec91635_4426_1_2086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1344 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1331 ec91635_4426_1_1344 Bool.true Bool.true (ec91635_4426_1_2085 P)

theorem ec91635_4426_1_2089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1241 ec91635_4426_1_1244) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2071 P (ec91635_4426_1_2079 P)

theorem ec91635_4426_1_2092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1261 ec91635_4426_1_1279) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2077 P (ec91635_4426_1_2084 P)

theorem ec91635_4426_1_2093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1309 ec91635_4426_1_1328) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2081 P (ec91635_4426_1_2089 P)

theorem ec91635_4426_1_2094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2086 P (ec91635_4426_1_2092 P)

theorem ec91635_4426_1_2095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_850 P) (ec91635_4426_1_705 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1841 P (ec91635_4426_1_2094 P)

theorem ec91635_4426_1_2096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_690 P) (ec91635_4426_1_713 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_690 P) (ec91635_4426_1_713 P)) (ec91635_4426_1_705 P) (ec91635_4426_1_850 P) (ec91635_4426_1_109 (ec91635_4426_1_690 P) (ec91635_4426_1_693 P) (ec91635_4426_1_699 P)) (ec91635_4426_1_2095 P)

theorem ec91635_4426_1_2097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_713 P) (ec91635_4426_1_690 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91635_4426_1_690 P) (ec91635_4426_1_713 P) (ec91635_4426_1_2096 P)

theorem ec91635_4426_1_2098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_763 P) (ec91635_4426_1_748 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91635_4426_1_713 P) (ec91635_4426_1_690 P) (ec91635_4426_1_763 P) (ec91635_4426_1_748 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (nat_lit 256) (ec91635_4426_1_693 P) (ec91635_4426_1_750 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec91635_4426_1_172 P (ec91635_4426_1_693 P)) (ec91635_4426_1_750 P) (ec91635_4426_1_833 P) (ec91635_4426_1_2 P (ec91635_4426_1_693 P) (ec91635_4426_1_321 P) (ec91635_4426_1_785 P) (ec91635_4426_1_833 P) (ec91635_4426_1_41 P) (ec91635_4426_1_702 P) (ec91635_4426_1_205 P (ec91635_4426_1_785 P) (ec91635_4426_1_785 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec91635_4426_1_785 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec91635_4426_1_693 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91635_4426_1_785 P) (ec91635_4426_1_321 P) (ec91635_4426_1_833 P) (ec91635_4426_1_702 P) (ec91635_4426_1_41 P) (ec91635_4426_1_3 P (ec91635_4426_1_785 P) ec91635_4426_1_97 (ec91635_4426_1_785 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec91635_4426_1_785 P)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec91635_4426_1_172 P (ec91635_4426_1_690 P)) (ec91635_4426_1_748 P) (ec91635_4426_1_838 P) (ec91635_4426_1_2 P (ec91635_4426_1_690 P) (ec91635_4426_1_321 P) (ec91635_4426_1_784 P) (ec91635_4426_1_838 P) (ec91635_4426_1_41 P) (ec91635_4426_1_701 P) (ec91635_4426_1_205 P (ec91635_4426_1_784 P) (ec91635_4426_1_784 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec91635_4426_1_784 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91635_4426_1_784 P) (ec91635_4426_1_321 P) (ec91635_4426_1_838 P) (ec91635_4426_1_701 P) (ec91635_4426_1_41 P) (ec91635_4426_1_3 P (ec91635_4426_1_784 P) ec91635_4426_1_97 (ec91635_4426_1_784 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec91635_4426_1_784 P))))) (ec91635_4426_1_384 P) (ec91635_4426_1_2097 P)

theorem ec91635_4426_1_2099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_860 ec91635_4426_1_731) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1829 P (ec91635_4426_1_2098 P)

theorem ec91635_4426_1_2100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 12)) ec91635_4426_1_1020) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1020 Bool.true (nat_lit 12) (ec91635_4426_1_2099 P)

theorem ec91635_4426_1_2101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2091 P (ec91635_4426_1_2093 P)

theorem ec91635_4426_1_2102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_849 P) (ec91635_4426_1_170 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1954 P (ec91635_4426_1_2101 P)

theorem ec91635_4426_1_2103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_119 P) (ec91635_4426_1_715 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_119 P) (ec91635_4426_1_715 P)) (ec91635_4426_1_170 P) (ec91635_4426_1_849 P) (ec91635_4426_1_19 Bool.true (nat_lit 0) (nat_lit 8) (ec91635_4426_1_119 P) (ec91635_4426_1_685 P) (ec91635_4426_1_141 P)) (ec91635_4426_1_2102 P)

theorem ec91635_4426_1_2104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_715 P) (ec91635_4426_1_119 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91635_4426_1_119 P) (ec91635_4426_1_715 P) (ec91635_4426_1_2103 P)

theorem ec91635_4426_1_2105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_621 ec91635_4426_1_820) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1926 P (ec91635_4426_1_2104 P)

theorem ec91635_4426_1_2106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 844287)) ec91635_4426_1_969) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_969 Bool.true (nat_lit 844287) (ec91635_4426_1_2105 P)

theorem ec91635_4426_1_2107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1031 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_979 ec91635_4426_1_1031) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_979 ec91635_4426_1_1031 Bool.true Bool.true (ec91635_4426_1_2106 P)

theorem ec91635_4426_1_2108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_979 ec91635_4426_1_1031) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2107 P (ec91635_4426_1_2100 P)

theorem ec91635_4426_1_2109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1151 ec91635_4426_1_1165) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2064 P (ec91635_4426_1_2108 P)

theorem ec91635_4426_1_2111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec91635_4426_1_836 P) (ec91635_4426_1_748 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_4426_1_836 P) (ec91635_4426_1_748 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) (Nat.add ec91635_4426_1_1342 ec91635_4426_1_1348) (ec91635_4426_1_1322 P ec91635_4426_1_1342 ec91635_4426_1_1348 Bool.true Bool.true (ec91635_4426_1_1322 P ec91635_4426_1_1247 ec91635_4426_1_1283 Bool.true Bool.false (ec91635_4426_1_2062 P (ec91635_4426_1_1322 P ec91635_4426_1_984 ec91635_4426_1_1159 Bool.true Bool.false (ec91635_4426_1_1323 P ec91635_4426_1_972 Bool.true (nat_lit 12) (ec91635_4426_1_1908 P (ec91635_4426_1_2110 P h))) (ec91635_4426_1_2035 P))) (ec91635_4426_1_2074 P)) (ec91635_4426_1_2088 P (ec91635_4426_1_1322 P ec91635_4426_1_1231 ec91635_4426_1_1227 Bool.true Bool.true (ec91635_4426_1_1890 P (ec91635_4426_1_1322 P ec91635_4426_1_1003 ec91635_4426_1_1092 Bool.true Bool.true (ec91635_4426_1_1323 P ec91635_4426_1_994 Bool.true (nat_lit 217251839) (ec91635_4426_1_1874 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91635_4426_1_748 P) (ec91635_4426_1_836 P) (ec91635_4426_1_2110 P h) (ec91635_4426_1_1007 P)))) (ec91635_4426_1_1323 P ec91635_4426_1_1088 Bool.true (nat_lit 3314) (ec91635_4426_1_2024 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4426_1_836 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_748 P) (ec91635_4426_1_836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_748 P) (ec91635_4426_1_1007 P)) (ec91635_4426_1_2110 P h)))))))) (ec91635_4426_1_2109 P)))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem exp_helper :
    P.σ.n + exp (-390 * P.X) * P.H ≤ exp (-388 * P.X) * P.H := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec91635_4426_1_836 P) (ec91635_4426_1_748 P)) (ec91635_4426_1_2111 P))

section

variable {W : PacketSys (G P.s ℤ)} {z : Fin P.σ.N → Fin P.σ.n → ℤ} (net : Network P T W z)

theorem ec91635_5525_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_18) ec91635_5525_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91635_5525_1_18)) (Nat.mul n ec91635_5525_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_386 P T ec91635_5525_1_18 ec91635_5525_1_224

theorem ec91635_5525_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_133 ec91635_5525_1_116 (ec91635_5525_1_370 P T) (ec91635_5525_1_392 P T)

theorem ec91635_5525_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_133 ec91635_5525_1_116 (ec91635_5525_1_370 P T) (ec91635_5525_1_392 P T)

theorem ec91635_5525_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_28 P) ec91635_5525_1_233 → @LE.le.{0} Real Real.instLE ec91635_5525_1_116 (ec91635_5525_1_28 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_240 ec91635_5525_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_379 P T ec91635_5525_1_116 (ec91635_5525_1_28 P) ec91635_5525_1_240 ec91635_5525_1_233 (ec91635_5525_1_395 P T)

theorem ec91635_5525_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_131 (ec91635_5525_1_126 P) (ec91635_5525_1_368 P T) (ec91635_5525_1_393 P T)

theorem ec91635_5525_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_131 (ec91635_5525_1_126 P) (ec91635_5525_1_368 P T) (ec91635_5525_1_393 P T)

theorem ec91635_5525_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (ec91635_5525_1_109 P))) ec91635_5525_1_221 → @Eq.{1} Real (ec91635_5525_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (ec91635_5525_1_109 P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_238 ec91635_5525_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T (ec91635_5525_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (ec91635_5525_1_109 P))) ec91635_5525_1_238 ec91635_5525_1_221 (ec91635_5525_1_397 P T)

theorem ec91635_5525_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_28 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_127 (ec91635_5525_1_28 P) (ec91635_5525_1_367 P T) (ec91635_5525_1_398 P T)

theorem ec91635_5525_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_28 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_127 (ec91635_5525_1_28 P) (ec91635_5525_1_367 P T) (ec91635_5525_1_398 P T)

theorem ec91635_5525_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real ec91635_5525_1_116 ec91635_5525_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_241 ec91635_5525_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T ec91635_5525_1_22 ec91635_5525_1_116 ec91635_5525_1_241 ec91635_5525_1_239 (ec91635_5525_1_375 P T ec91635_5525_1_134 ec91635_5525_1_22 (ec91635_5525_1_371 P T) (ec91635_5525_1_374 P T)) (ec91635_5525_1_394 P T)

theorem ec91635_5525_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_241 ec91635_5525_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_404 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91635_5525_1_114 Bool.false (nat_lit 10000000000) (nat_lit 1) ec91635_5525_1_103)

theorem ec91635_5525_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec91635_5525_1_28 P))) (Nat.mul (nat_lit 200) ec91635_5525_1_234) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_386 P T (ec91635_5525_1_28 P) ec91635_5525_1_234 (nat_lit 200) (ec91635_5525_1_403 P T)

theorem ec91635_5525_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 4194304006399)) ec91635_5525_1_302) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_302 Bool.false (nat_lit 4194304006399) (ec91635_5525_1_405 P T)

theorem ec91635_5525_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_96 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_125) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_125 (ec91635_5525_1_96 P) (ec91635_5525_1_365 P T) (ec91635_5525_1_402 P T)

theorem ec91635_5525_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_96 P) ec91635_5525_1_230 → @Eq.{1} Real (ec91635_5525_1_96 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec91635_5525_1_28 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_236 ec91635_5525_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec91635_5525_1_28 P)) (ec91635_5525_1_96 P) ec91635_5525_1_236 ec91635_5525_1_230 (ec91635_5525_1_406 P T)

theorem ec91635_5525_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_304 ec91635_5525_1_334) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_304 ec91635_5525_1_334 Bool.false Bool.false (ec91635_5525_1_407 P T)

theorem ec91635_5525_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_111 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_123 (ec91635_5525_1_111 P) (ec91635_5525_1_363 P T) (ec91635_5525_1_410 P T)

theorem ec91635_5525_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_5525_1_111 P))) (Nat.mul (nat_lit 65536) ec91635_5525_1_228) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_386 P T (ec91635_5525_1_111 P) ec91635_5525_1_228 (nat_lit 65536) (ec91635_5525_1_415 P T)

theorem ec91635_5525_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_121 ec91635_5525_1_18 (ec91635_5525_1_362 P T) (ec91635_5525_1_414 P T)

theorem ec91635_5525_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_121 ec91635_5525_1_18 (ec91635_5525_1_362 P T) (ec91635_5525_1_414 P T)

theorem ec91635_5525_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_109 P) ec91635_5525_1_46) ec91635_5525_1_268 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_5525_1_111 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_109 P) ec91635_5525_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_231 ec91635_5525_1_268) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_381 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_5525_1_111 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_109 P) ec91635_5525_1_46) ec91635_5525_1_231 ec91635_5525_1_268 (ec91635_5525_1_416 P T)

theorem ec91635_5525_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LE.le.{0} Real Real.instLE ec91635_5525_1_116 (ec91635_5525_1_28 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_240 ec91635_5525_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_396 P T (ec91635_5525_1_401 P T)

theorem ec91635_5525_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91635_5525_1_18)) (Nat.mul (nat_lit 2) ec91635_5525_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_389 P T (nat_lit 2) (ec91635_5525_1_419 P T)

theorem ec91635_5525_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_5525_1_18)) (Nat.mul (nat_lit 10) ec91635_5525_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_389 P T (nat_lit 10) (ec91635_5525_1_419 P T)

theorem ec91635_5525_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_240 ec91635_5525_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_421 P T (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91635_5525_1_114 (ec91635_5525_1_11 P) (ec91635_5525_1_2 P) ec91635_5525_1_364)

theorem ec91635_5525_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_50 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_120 (ec91635_5525_1_50 P) (ec91635_5525_1_359 P T) (ec91635_5525_1_418 P T)

theorem ec91635_5525_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_50 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_120 (ec91635_5525_1_50 P) (ec91635_5525_1_359 P T) (ec91635_5525_1_418 P T)

theorem ec91635_5525_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_21) ec91635_5525_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_5525_1_32 ec91635_5525_1_21)) (Nat.add ec91635_5525_1_227 ec91635_5525_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_388 P T ec91635_5525_1_32 ec91635_5525_1_21 ec91635_5525_1_227 ec91635_5525_1_157 (ec91635_5525_1_423 P T)

theorem ec91635_5525_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) ec91635_5525_1_20 ec91635_5525_1_211 → @Eq.{1} Real ec91635_5525_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91635_5525_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_229 ec91635_5525_1_211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91635_5525_1_18) ec91635_5525_1_20 ec91635_5525_1_229 ec91635_5525_1_211 (ec91635_5525_1_422 P T)

theorem ec91635_5525_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 4194304006399)) ec91635_5525_1_299) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_299 Bool.false (nat_lit 4194304006399) (ec91635_5525_1_424 P T)

theorem ec91635_5525_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_28 P)) ec91635_5525_1_234 → @Eq.{1} Real (ec91635_5525_1_50 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_28 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_223 ec91635_5525_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T (ec91635_5525_1_50 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_28 P)) ec91635_5525_1_223 ec91635_5525_1_234 (ec91635_5525_1_425 P T)

theorem ec91635_5525_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_132 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_118 (ec91635_5525_1_132 P) (ec91635_5525_1_358 P T) (ec91635_5525_1_427 P T)

theorem ec91635_5525_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_126 P) ec91635_5525_1_237 → @Eq.{1} Real (ec91635_5525_1_132 P) (ec91635_5525_1_126 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_218 ec91635_5525_1_237) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T (ec91635_5525_1_132 P) (ec91635_5525_1_126 P) ec91635_5525_1_218 ec91635_5525_1_237 (ec91635_5525_1_434 P T)

theorem ec91635_5525_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_109 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_117) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_117 (ec91635_5525_1_109 P) (ec91635_5525_1_357 P T) (ec91635_5525_1_433 P T)

theorem ec91635_5525_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_109 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_117) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_117 (ec91635_5525_1_109 P) (ec91635_5525_1_357 P T) (ec91635_5525_1_433 P T)

theorem ec91635_5525_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (ec91635_5525_1_109 P)) (Nat.mul (nat_lit 160) ec91635_5525_1_213) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_382 P T (ec91635_5525_1_109 P) ec91635_5525_1_213 (nat_lit 160) (ec91635_5525_1_438 P T)

theorem ec91635_5525_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (ec91635_5525_1_109 P))) (Nat.mul (nat_lit 210) ec91635_5525_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_386 P T (ec91635_5525_1_109 P) ec91635_5525_1_214 (nat_lit 210) (ec91635_5525_1_437 P T)

theorem ec91635_5525_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) ec91635_5525_1_46 ec91635_5525_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_109 P) ec91635_5525_1_46) (Nat.add ec91635_5525_1_213 ec91635_5525_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_384 P T (ec91635_5525_1_109 P) ec91635_5525_1_46 ec91635_5525_1_213 ec91635_5525_1_147 (ec91635_5525_1_438 P T)

theorem ec91635_5525_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_115 ec91635_5525_1_20 (ec91635_5525_1_356 P T) (ec91635_5525_1_439 P T)

theorem ec91635_5525_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_115 ec91635_5525_1_20 (ec91635_5525_1_356 P T) (ec91635_5525_1_439 P T)

theorem ec91635_5525_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_113 P))) ec91635_5525_1_220 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91635_5525_1_377 P T) (ec91635_5525_1_113 P) ec91635_5525_1_220 (ec91635_5525_1_440 P T)

theorem ec91635_5525_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_96 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec91635_5525_1_28 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_236 ec91635_5525_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_411 P T (ec91635_5525_1_409 P T)

theorem ec91635_5525_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_236 ec91635_5525_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_447 P T (ec91635_5525_1_73 P).2.1

theorem ec91635_5525_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_146 P) ec91635_5525_1_200 → @Eq.{1} Real (ec91635_5525_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_113 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_220 ec91635_5525_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_113 P)) (ec91635_5525_1_146 P) ec91635_5525_1_220 ec91635_5525_1_200 (ec91635_5525_1_446 P T)

theorem ec91635_5525_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 20971519999)) ec91635_5525_1_296) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_296 Bool.false (nat_lit 20971519999) (ec91635_5525_1_448 P T)

theorem ec91635_5525_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_298 ec91635_5525_1_294) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_298 ec91635_5525_1_294 Bool.false Bool.false (ec91635_5525_1_453 P T)

theorem ec91635_5525_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_93 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_108 (ec91635_5525_1_93 P) (ec91635_5525_1_353 P T) (ec91635_5525_1_449 P T)

theorem ec91635_5525_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_50 P) ec91635_5525_1_222 → @Eq.{1} Real (ec91635_5525_1_93 P) (ec91635_5525_1_50 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_203 ec91635_5525_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T (ec91635_5525_1_93 P) (ec91635_5525_1_50 P) ec91635_5525_1_203 ec91635_5525_1_222 (ec91635_5525_1_456 P T)

theorem ec91635_5525_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_146 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_107 (ec91635_5525_1_146 P) (ec91635_5525_1_351 P T) (ec91635_5525_1_457 P T)

theorem ec91635_5525_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_107 (ec91635_5525_1_146 P) (ec91635_5525_1_351 P T) (ec91635_5525_1_457 P T)

theorem ec91635_5525_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_132 P) (ec91635_5525_1_126 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_218 ec91635_5525_1_237) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_436 P T (ec91635_5525_1_399 P T)

theorem ec91635_5525_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_218 ec91635_5525_1_237) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_464 P T (ec91635_5525_1_128 P).2

theorem ec91635_5525_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_50 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_28 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_223 ec91635_5525_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_431 P T (ec91635_5525_1_403 P T)

theorem ec91635_5525_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_223 ec91635_5525_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_466 P T (ec91635_5525_1_25 P).1

theorem ec91635_5525_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_156 P) ec91635_5525_1_189 → @Eq.{1} Real (ec91635_5525_1_156 P) (ec91635_5525_1_146 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_201 ec91635_5525_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (ec91635_5525_1_146 P) (ec91635_5525_1_156 P) ec91635_5525_1_201 ec91635_5525_1_189 (ec91635_5525_1_462 P T)

theorem ec91635_5525_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 6399)) ec91635_5525_1_290) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_290 Bool.false (nat_lit 6399) (ec91635_5525_1_465 P T)

theorem ec91635_5525_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 6399)) ec91635_5525_1_291) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_291 Bool.false (nat_lit 6399) (ec91635_5525_1_467 P T)

theorem ec91635_5525_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_105 ec91635_5525_1_14 (ec91635_5525_1_350 P T) (ec91635_5525_1_461 P T)

theorem ec91635_5525_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_276 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_293 ec91635_5525_1_276) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_293 ec91635_5525_1_276 Bool.false Bool.false (ec91635_5525_1_469 P T)

theorem ec91635_5525_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_20) ec91635_5525_1_209 → @Eq.{1} Real ec91635_5525_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_199 ec91635_5525_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T ec91635_5525_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_20) ec91635_5525_1_199 ec91635_5525_1_209 (ec91635_5525_1_471 P T)

theorem ec91635_5525_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (ec91635_5525_1_109 P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_238 ec91635_5525_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_400 P T (ec91635_5525_1_441 P T)

theorem ec91635_5525_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_238 ec91635_5525_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_476 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91635_5525_1_126 P) (ec91635_5525_1_109 P) Bool.true (nat_lit 210) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91635_5525_1_68 (ec91635_5525_1_109 P) Bool.true (nat_lit 210) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec91635_5525_1_48 Bool.false (nat_lit 210) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 210)))))

theorem ec91635_5525_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 6399)) ec91635_5525_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_289 Bool.false (nat_lit 6399) (ec91635_5525_1_477 P T)

theorem ec91635_5525_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_100 (ec91635_5525_1_49 P) (ec91635_5525_1_344 P T) (ec91635_5525_1_478 P T)

theorem ec91635_5525_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_156 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_91 (ec91635_5525_1_156 P) (ec91635_5525_1_340 P T) (ec91635_5525_1_488 P T)

theorem ec91635_5525_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real ec91635_5525_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91635_5525_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_229 ec91635_5525_1_211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_429 P T (ec91635_5525_1_443 P T)

theorem ec91635_5525_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_229 ec91635_5525_1_211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_507 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

theorem ec91635_5525_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 6399)) ec91635_5525_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_287 Bool.false (nat_lit 6399) (ec91635_5525_1_508 P T)

theorem ec91635_5525_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_65 P)) ec91635_5525_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_194 P T) (ec91635_5525_1_65 P))) (Nat.add ec91635_5525_1_176 ec91635_5525_1_180) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_388 P T (ec91635_5525_1_194 P T) (ec91635_5525_1_65 P) ec91635_5525_1_176 ec91635_5525_1_180 (ec91635_5525_1_509 P T)

theorem ec91635_5525_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_288 ec91635_5525_1_292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_288 ec91635_5525_1_292 Bool.false Bool.false (ec91635_5525_1_512 P T)

theorem ec91635_5525_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_54 ec91635_5525_1_92 ec91635_5525_1_124 (ec91635_5525_1_515 P T)

theorem ec91635_5525_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_54 ec91635_5525_1_92 ec91635_5525_1_124 (ec91635_5525_1_515 P T)

theorem ec91635_5525_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_44 ec91635_5525_1_17 ec91635_5525_1_110 (ec91635_5525_1_518 P T)

theorem ec91635_5525_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_44 ec91635_5525_1_17 ec91635_5525_1_110 (ec91635_5525_1_518 P T)

theorem ec91635_5525_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91635_5525_1_92)) (Nat.mul (nat_lit 594) ec91635_5525_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_386 P T ec91635_5525_1_92 ec91635_5525_1_167 (nat_lit 594) (ec91635_5525_1_519 P T)

theorem ec91635_5525_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_5525_1_92) (Nat.mul (nat_lit 100) ec91635_5525_1_166) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_382 P T ec91635_5525_1_92 ec91635_5525_1_166 (nat_lit 100) (ec91635_5525_1_520 P T)

theorem ec91635_5525_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) ec91635_5525_1_18 ec91635_5525_1_225 → @Eq.{1} Real ec91635_5525_1_18 ec91635_5525_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_167 ec91635_5525_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T ec91635_5525_1_92 ec91635_5525_1_18 ec91635_5525_1_167 ec91635_5525_1_225 (ec91635_5525_1_519 P T)

theorem ec91635_5525_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_93 P) (ec91635_5525_1_50 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_203 ec91635_5525_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_459 P T (ec91635_5525_1_426 P T)

theorem ec91635_5525_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_203 ec91635_5525_1_222) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_528 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec91635_5525_1_87 P) (ec91635_5525_1_34 P) (ec91635_5525_1_122 P))

theorem ec91635_5525_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_29 ec91635_5525_1_21 ec91635_5525_1_99 (ec91635_5525_1_523 P T)

theorem ec91635_5525_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_29 ec91635_5525_1_21 ec91635_5525_1_99 (ec91635_5525_1_523 P T)

theorem ec91635_5525_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_5525_1_17) (Nat.mul (nat_lit 256) ec91635_5525_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_382 P T ec91635_5525_1_17 ec91635_5525_1_161 (nat_lit 256) (ec91635_5525_1_524 P T)

theorem ec91635_5525_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_5525_1_17)) (Nat.mul (nat_lit 10) ec91635_5525_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_386 P T ec91635_5525_1_17 ec91635_5525_1_162 (nat_lit 10) (ec91635_5525_1_522 P T)

theorem ec91635_5525_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_5525_1_17) ec91635_5525_1_165 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91635_5525_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_5525_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_170 ec91635_5525_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_379 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91635_5525_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_5525_1_17) ec91635_5525_1_170 ec91635_5525_1_165 (ec91635_5525_1_525 P T)

theorem ec91635_5525_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 6399)) ec91635_5525_1_285) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_285 Bool.false (nat_lit 6399) (ec91635_5525_1_529 P T)

theorem ec91635_5525_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_1 ec91635_5525_1_47 ec91635_5525_1_67 (ec91635_5525_1_531 P T)

theorem ec91635_5525_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) ec91635_5525_1_21 ec91635_5525_1_158 → @Eq.{1} Real ec91635_5525_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_5525_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_168 ec91635_5525_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_5525_1_17) ec91635_5525_1_21 ec91635_5525_1_168 ec91635_5525_1_158 (ec91635_5525_1_535 P T)

theorem ec91635_5525_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_286 ec91635_5525_1_332) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_286 ec91635_5525_1_332 Bool.false Bool.false (ec91635_5525_1_537 P T)

theorem ec91635_5525_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T (nat_lit 1) ec91635_5525_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1344413376294228)) (ec91635_5525_1_538 P T)

theorem ec91635_5525_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_49 P) ec91635_5525_1_195 → @LE.le.{0} Real Real.instLE ec91635_5525_1_47 (ec91635_5525_1_49 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_153 ec91635_5525_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_379 P T ec91635_5525_1_47 (ec91635_5525_1_49 P) ec91635_5525_1_153 ec91635_5525_1_195 (ec91635_5525_1_540 P T)

theorem ec91635_5525_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91635_5525_1_38) (Nat.mul (nat_lit 1048576) ec91635_5525_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_382 P T ec91635_5525_1_38 ec91635_5525_1_144 (nat_lit 1048576) (ec91635_5525_1_545 P T)

theorem ec91635_5525_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91635_5525_1_38)) (Nat.mul (nat_lit 69) ec91635_5525_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_386 P T ec91635_5525_1_38 ec91635_5525_1_145 (nat_lit 69) (ec91635_5525_1_544 P T)

theorem ec91635_5525_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_5525_1_92) ec91635_5525_1_171 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91635_5525_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_5525_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_150 ec91635_5525_1_171) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_381 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91635_5525_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_5525_1_92) ec91635_5525_1_150 ec91635_5525_1_171 (ec91635_5525_1_550 P T)

theorem ec91635_5525_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_113 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_220 ec91635_5525_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_452 P T (ec91635_5525_1_463 P T)

theorem ec91635_5525_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_220 ec91635_5525_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_558 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91635_5525_1_146 P) (ec91635_5525_1_109 P) Bool.true (nat_lit 160) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91635_5525_1_94 (ec91635_5525_1_109 P) Bool.true (nat_lit 160) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec91635_5525_1_86 Bool.false (nat_lit 160) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 160)))))

theorem ec91635_5525_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real ec91635_5525_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_5525_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_199 ec91635_5525_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_475 P T (ec91635_5525_1_445 P T)

theorem ec91635_5525_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_199 ec91635_5525_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_560 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 4))

theorem ec91635_5525_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 6399)) ec91635_5525_1_281) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_281 Bool.false (nat_lit 6399) (ec91635_5525_1_559 P T)

theorem ec91635_5525_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 6399)) ec91635_5525_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_278 Bool.false (nat_lit 6399) (ec91635_5525_1_561 P T)

theorem ec91635_5525_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_284 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_280 ec91635_5525_1_284) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_280 ec91635_5525_1_284 Bool.false Bool.false (ec91635_5525_1_564 P T)

theorem ec91635_5525_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_298 ec91635_5525_1_294) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_455 P T (ec91635_5525_1_481 P T)

theorem ec91635_5525_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real ec91635_5525_1_18 ec91635_5525_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_167 ec91635_5525_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_527 P T (ec91635_5525_1_417 P T)

theorem ec91635_5525_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_167 ec91635_5525_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_567 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec91635_5525_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 41943040076799)) ec91635_5525_1_273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_273 Bool.false (nat_lit 41943040076799) (ec91635_5525_1_568 P T)

theorem ec91635_5525_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_5525_1_32 ec91635_5525_1_21)) (Nat.add ec91635_5525_1_227 ec91635_5525_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_428 P T (ec91635_5525_1_533 P T)

theorem ec91635_5525_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) ec91635_5525_1_22 ec91635_5525_1_242 → @Eq.{1} Real ec91635_5525_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_5525_1_32 ec91635_5525_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_272 ec91635_5525_1_242) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_5525_1_32 ec91635_5525_1_21) ec91635_5525_1_22 ec91635_5525_1_272 ec91635_5525_1_242 (ec91635_5525_1_574 P T)

theorem ec91635_5525_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_156 P) (ec91635_5525_1_146 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_201 ec91635_5525_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_468 P T (ec91635_5525_1_493 P T)

theorem ec91635_5525_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_201 ec91635_5525_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_577 P T (ec91635_5525_1_148 P).2

theorem ec91635_5525_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 6399)) ec91635_5525_1_271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_271 Bool.false (nat_lit 6399) (ec91635_5525_1_578 P T)

theorem ec91635_5525_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real ec91635_5525_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_5525_1_32 ec91635_5525_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_272 ec91635_5525_1_242) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_576 P T (ec91635_5525_1_373 P T ec91635_5525_1_134 ec91635_5525_1_22 (ec91635_5525_1_371 P T) (ec91635_5525_1_374 P T))

theorem ec91635_5525_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_272 ec91635_5525_1_242) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_580 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91635_5525_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 4194304006399)) ec91635_5525_1_320) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_320 Bool.false (nat_lit 4194304006399) (ec91635_5525_1_581 P T)

theorem ec91635_5525_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_322 ec91635_5525_1_251) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_322 ec91635_5525_1_251 Bool.false Bool.false (ec91635_5525_1_582 P T)

theorem ec91635_5525_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_109 P) ec91635_5525_1_46) (Nat.add ec91635_5525_1_213 ec91635_5525_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_442 P T (ec91635_5525_1_549 P T)

theorem ec91635_5525_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_288 ec91635_5525_1_292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_517 P T (ec91635_5525_1_470 P T)

theorem ec91635_5525_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LE.le.{0} Real Real.instLE ec91635_5525_1_47 (ec91635_5525_1_49 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_153 ec91635_5525_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_546 P T (ec91635_5525_1_485 P T)

theorem ec91635_5525_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_153 ec91635_5525_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_590 P T (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91635_5525_1_38 (ec91635_5525_1_35 P) ((ec91635_5525_1_16 P).2 (ec91635_5525_1_79 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

theorem ec91635_5525_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 20971519999)) ec91635_5525_1_262) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_262 Bool.false (nat_lit 20971519999) (ec91635_5525_1_591 P T)

theorem ec91635_5525_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_194 P T) (ec91635_5525_1_65 P))) (Nat.add ec91635_5525_1_176 ec91635_5525_1_180) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_516 P T (ec91635_5525_1_504 P T)

theorem ec91635_5525_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_219 P T) ec91635_5525_1_172 → @Eq.{1} Real (ec91635_5525_1_219 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_194 P T) (ec91635_5525_1_65 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_263 ec91635_5525_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_194 P T) (ec91635_5525_1_65 P)) (ec91635_5525_1_219 P T) ec91635_5525_1_263 ec91635_5525_1_172 (ec91635_5525_1_593 P T)

theorem ec91635_5525_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_5525_1_111 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_109 P) ec91635_5525_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_231 ec91635_5525_1_268) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_420 P T (ec91635_5525_1_585 P T)

theorem ec91635_5525_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_231 ec91635_5525_1_268) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_597 P T ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_5525_1_109 P)).2.1 ((ec91635_5525_1_106 P).1 (ec91635_5525_1_23 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91635_5525_1_11 P) ec91635_5525_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1))

theorem ec91635_5525_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 319999)) ec91635_5525_1_314) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_314 Bool.true (nat_lit 319999) (ec91635_5525_1_598 P T)

theorem ec91635_5525_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_265 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_315 ec91635_5525_1_265) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_315 ec91635_5525_1_265 Bool.true Bool.false (ec91635_5525_1_599 P T)

theorem ec91635_5525_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91635_5525_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_5525_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_170 ec91635_5525_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_536 P T (ec91635_5525_1_534 P T)

theorem ec91635_5525_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_170 ec91635_5525_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_601 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec91635_5525_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_293 ec91635_5525_1_276) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_474 P T (ec91635_5525_1_571 P T)

theorem ec91635_5525_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real ec91635_5525_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_5525_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_168 ec91635_5525_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_542 P T (ec91635_5525_1_532 P T)

theorem ec91635_5525_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_168 ec91635_5525_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_604 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec91635_5525_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 163840000249)) ec91635_5525_1_256) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_256 Bool.false (nat_lit 163840000249) (ec91635_5525_1_602 P T)

theorem ec91635_5525_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_331 ec91635_5525_1_335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_331 ec91635_5525_1_335 Bool.false Bool.false (ec91635_5525_1_603 P T)

theorem ec91635_5525_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 4194304006399)) ec91635_5525_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_250 Bool.false (nat_lit 4194304006399) (ec91635_5525_1_605 P T)

theorem ec91635_5525_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_259 ec91635_5525_1_300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_259 ec91635_5525_1_300 Bool.false Bool.false (ec91635_5525_1_606 P T)

theorem ec91635_5525_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91635_5525_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_5525_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_150 ec91635_5525_1_171) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_554 P T (ec91635_5525_1_526 P T)

theorem ec91635_5525_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_150 ec91635_5525_1_171) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_610 P T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec91635_5525_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 1392640002252)) ec91635_5525_1_249) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_249 Bool.true (nat_lit 1392640002252) (ec91635_5525_1_611 P T)

theorem ec91635_5525_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_274 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_252 ec91635_5525_1_274) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_252 ec91635_5525_1_274 Bool.true Bool.false (ec91635_5525_1_612 P T)

theorem ec91635_5525_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_280 ec91635_5525_1_284) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_565 P T (ec91635_5525_1_562 P T)

theorem ec91635_5525_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_259 ec91635_5525_1_300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_609 P T (ec91635_5525_1_430 P T)

theorem ec91635_5525_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_333 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_328 ec91635_5525_1_333) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_328 ec91635_5525_1_333 Bool.false Bool.true (ec91635_5525_1_617 P T)

theorem ec91635_5525_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_286 ec91635_5525_1_332) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_543 P T (ec91635_5525_1_587 P T)

theorem ec91635_5525_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_339 ec91635_5525_1_349) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_339 ec91635_5525_1_349 Bool.false Bool.false (ec91635_5525_1_621 P T)

theorem ec91635_5525_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_219 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_194 P T) (ec91635_5525_1_65 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_263 ec91635_5525_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_595 P T (ec91635_5525_1_513 P T)

theorem ec91635_5525_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_331 ec91635_5525_1_335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_607 P T (ec91635_5525_1_566 P T)

theorem ec91635_5525_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_252 ec91635_5525_1_274) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_613 P T (ec91635_5525_1_579 P T)

theorem ec91635_5525_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_322 ec91635_5525_1_251) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_583 P T (ec91635_5525_1_608 P T)

theorem ec91635_5525_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_329 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_325 ec91635_5525_1_329) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_325 ec91635_5525_1_329 Bool.true Bool.false (ec91635_5525_1_625 P T)

theorem ec91635_5525_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_315 ec91635_5525_1_265) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_600 P T (ec91635_5525_1_592 P T)

theorem ec91635_5525_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_304 ec91635_5525_1_334) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_412 P T (ec91635_5525_1_626 P T)

theorem ec91635_5525_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_348 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_341 ec91635_5525_1_348) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_341 ec91635_5525_1_348 Bool.false Bool.true (ec91635_5525_1_629 P T)

theorem ec91635_5525_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_339 ec91635_5525_1_349) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_622 P T (ec91635_5525_1_624 P T)

theorem ec91635_5525_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_325 ec91635_5525_1_329) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_627 P T (ec91635_5525_1_616 P T)

theorem ec91635_5525_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_328 ec91635_5525_1_333) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_619 P T (ec91635_5525_1_628 P T)

theorem ec91635_5525_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_341 ec91635_5525_1_348) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_630 P T (ec91635_5525_1_633 P T)

theorem ec91635_5525_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_369 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_361 ec91635_5525_1_369) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_361 ec91635_5525_1_369 Bool.true Bool.true (ec91635_5525_1_634 P T)

theorem ec91635_5525_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T

theorem ec91635_5525_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T

theorem ec91635_5525_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_650 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91635_5525_1_650 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_5525_1_650 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec91635_5525_1_641 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec91635_5525_1_651 P T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_87 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_34 P) (ec91635_5525_1_87 P) ((ec91635_5525_1_25 P).2.1 (ec91635_5525_1_366 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec91635_5525_1_87 P) (ec91635_5525_1_34 P) (ec91635_5525_1_122 P))))) (ec91635_5525_1_662 P T h))

theorem ec91635_5525_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T))) ↦ (ec91635_5525_1_183 P T).1 (ec91635_5525_1_154 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91635_5525_1_645 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_5525_1_645 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec91635_5525_1_650 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec91635_5525_1_659 P T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_130 P) (ec91635_5525_1_128 P).1)) (ec91635_5525_1_663 P T h)))

theorem ec91635_5525_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T))) ↦ (ec91635_5525_1_204 P T).1 (ec91635_5525_1_664 P T h) ((ec91635_5525_1_51 P).1 (ec91635_5525_1_79 P))

theorem ec91635_5525_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) (Nat.add ec91635_5525_1_390 ec91635_5525_1_391) (ec91635_5525_1_657 P T ec91635_5525_1_390 ec91635_5525_1_391 Bool.true Bool.true (ec91635_5525_1_657 P T ec91635_5525_1_354 ec91635_5525_1_360 Bool.true Bool.false (ec91635_5525_1_657 P T ec91635_5525_1_327 ec91635_5525_1_342 Bool.true Bool.true (ec91635_5525_1_657 P T ec91635_5525_1_297 ec91635_5525_1_248 Bool.false Bool.true (ec91635_5525_1_638 P T ec91635_5525_1_295 Bool.false (nat_lit 6399) (ec91635_5525_1_623 P T ((ec91635_5525_1_639 P T).2.2.2.2.2.2.1 (ec91635_5525_1_665 P T h)))) (ec91635_5525_1_615 P T)) (ec91635_5525_1_632 P T)) (ec91635_5525_1_631 P T)) (ec91635_5525_1_635 P T (ec91635_5525_1_657 P T ec91635_5525_1_347 ec91635_5525_1_352 Bool.false Bool.true (ec91635_5525_1_575 P T (ec91635_5525_1_657 P T ec91635_5525_1_303 ec91635_5525_1_308 Bool.false Bool.false (ec91635_5525_1_638 P T ec91635_5525_1_301 Bool.false (nat_lit 6399) (ec91635_5525_1_620 P T ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_5525_1_244 P T) (ec91635_5525_1_58 P)).2.2.2.2.2.2.2.2.2.2.1 (ec91635_5525_1_661 P T h)))) (ec91635_5525_1_638 P T ec91635_5525_1_307 Bool.false (nat_lit 6399) (ec91635_5525_1_614 P T ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91635_5525_1_652 P T) (ec91635_5525_1_641 P T) Bool.false (nat_lit 1) (nat_lit 4) (ec91635_5525_1_654 P T) (@Eq.refl.{1} Bool Bool.true)).1 (ec91635_5525_1_662 P T h)))))) (ec91635_5525_1_657 P T ec91635_5525_1_338 ec91635_5525_1_330 Bool.false Bool.true (ec91635_5525_1_657 P T ec91635_5525_1_317 ec91635_5525_1_319 Bool.false Bool.false (ec91635_5525_1_638 P T ec91635_5525_1_316 Bool.false (nat_lit 6399) (ec91635_5525_1_596 P T ((ec91635_5525_1_651 P T).2.2.2.2.2.1 (ec91635_5525_1_662 P T h)))) (ec91635_5525_1_638 P T ec91635_5525_1_318 Bool.false (nat_lit 6399) (ec91635_5525_1_589 P T ((ec91635_5525_1_659 P T).2.2.2.2.2.1 (ec91635_5525_1_663 P T h))))) (ec91635_5525_1_657 P T ec91635_5525_1_306 ec91635_5525_1_264 Bool.false Bool.true (ec91635_5525_1_638 P T ec91635_5525_1_305 Bool.false (nat_lit 6399) (ec91635_5525_1_618 P T ((ec91635_5525_1_658 P T).2.2.2.2.2.2.1 (ec91635_5525_1_664 P T h)))) (ec91635_5525_1_638 P T ec91635_5525_1_261 Bool.true (nat_lit 6399) (ec91635_5525_1_594 P T (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91635_5525_1_643 P T) (ec91635_5525_1_644 P T) (ec91635_5525_1_660 P T h) (ec91635_5525_1_665 P T h))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec91635_5525_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T)) (ec91635_5525_1_666 P T)

theorem ec91635_5525_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P (ec91635_5525_1_174 P T i)) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P (ec91635_5525_1_174 P T i)) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T)) (@LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P (ec91635_5525_1_119 P T)) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P (ec91635_5525_1_174 P T i)) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T)) (@LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P (ec91635_5525_1_119 P T)) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T))) (@ec91635_5525_1_8 (ec91635_5525_1_174 P T i) (ec91635_5525_1_119 P T) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P _a) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T)) (@if_neg.{1} (@Eq.{1} (Fin (ec91635_5525_1_9 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec91635_5525_1_42 P i) hi Real (ec91635_5525_1_71 P T) (ec91635_5525_1_119 P T)))) (ec91635_5525_1_667 P T)

theorem ec91635_5525_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_135 P T i) (ec91635_5525_1_160 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91635_5525_1_135 P T i) (ec91635_5525_1_160 P T)) (@LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P (ec91635_5525_1_174 P T i)) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec91635_5525_1_135 P T i) (ec91635_5525_1_160 P T)) (@LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P (ec91635_5525_1_174 P T i)) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T))) (@ec91635_5525_1_8 (ec91635_5525_1_15 P T i) (ec91635_5525_1_174 P T i) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P _a) ec91635_5525_1_88) (ec91635_5525_1_35 P)) (ec91635_5525_1_160 P T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.height.eq_1 P T i))) (ec91635_5525_1_668 P T i hi)

theorem ec91635_5525_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_136 P T i) (ec91635_5525_1_164 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Iff.mpr (@LE.le.{0} Real Real.instLE (ec91635_5525_1_136 P T i) (ec91635_5525_1_164 P T)) (@LE.le.{0} Real Real.instLE (ec91635_5525_1_135 P T i) (ec91635_5525_1_160 P T)) (@Real.exp_le_exp (ec91635_5525_1_135 P T i) (ec91635_5525_1_160 P T)) (ec91635_5525_1_669 P T i hi)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
open Classical in
/-- Compose the legs. -/
def stage (d : Probes P T) : Stage P T where
  toProbes := d
  D := net.D
  Minus := Box P.s net.start
  Plus := Box P.s net.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.size_minus
  size_plus := net.size_plus
  R := R net
  det_ne j := by
    rw [R, Matrix.det_mul]
    exact mul_ne_zero (net.leg_good P.star j).det_ne (net.via_good P.star).det_ne
  small_R j y x := by simpa only [height, ite_eq_left] using R_small net P.star j y x
  tiny_R i hi j y x := by
    exact (@LE.le.trans Real Real.instPreorder (@abs Real Real.lattice Real.instAddGroup (@Int.cast Real Real.instIntCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.R P T W z net i j y x))) (ec91635_5525_1_136 P T i) (ec91635_5525_1_164 P T) (@OAI.NumberTheory.EffectiveVojta.Obstruction.R_small P T W z net i j y x) (ec91635_5525_1_670 P T i hi))
  sim_R i hi j := by simp only [R, red_mul, net.leg_cong i hi]

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

end

/-- The network theorem implies the one-target obstruction. -/
theorem probe_obstruction_of_networks (networks : PrimeTransport.NetworksExist) :
    ProbeObstruction := by
  intro P w probes
  obtain ⟨A, signs, moments⟩ :=
    Polar.signs w.Q w.two_le_Q w.power_two w.Axis P.σ.n w.card_le_Q w.n_mult

  -- Choose compatible sizes.
  obtain ⟨v, nets⟩ := networks P
  have joint := eventually_fit P.σ ((eventually_ge_atTop (P.s ^ 3)).and nets)
  obtain ⟨u, probes⟩ := probes
  obtain ⟨T, ⟨d, hr, hc, certs⟩, ⟨q, f, hq, make⟩, bad⟩ :=
    (probes.and_eventually (joint.and (eventually_undecodable P u (2*v)))).exists

  -- Packets and network.
  obtain ⟨W, strong, decode⟩ := packets w A moments f hq d
  have cong (i) (hi : i ≠ P.star) j : (P.prime i : ℤ)^P.s ∣ y w A P.star j - y w A i j := by
    rw [dvd_sub_comm, y, y, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun x _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (w.sim i hi x) _)
  obtain ⟨net, sz⟩ := make T W (y w A) f.lo f.hi strong
    (fun j => (y_bound w A signs _ j w.small).trans (exp_le_exp.mpr exp_target))
    (fun i hi j => (y_bound w A signs i j (w.tiny i hi)).trans (exp_le_exp.mpr exp_helper))
    cong
  refine bad (stage net d) hr hc ?_ ?_
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left f.q_le v)

  -- Residue evidence at certificate primes.
  obtain ⟨e, size⟩ := packet_size strong
  refine ⟨e, (certs.and_eventually (size.and (decode.and (split net)))).mono ?_⟩
  rintro p ⟨⟨inst, cert⟩, small, dec, spl⟩
  let witness : (stage net d).Residue p := {
    V := (W p).V
    B := (W p).B
    aspect := packet_aspect P.s_hi (strong p)
    «π» := (W p).π
    Fminus := fun m => (W p).F (Box.val m)
    Fplus := fun i j m => (W p).F (Box.val m * central P.s (y w A i j))
    proj_minus := fun _ => (W p).left_inv _
    proj_plus := fun _ _ _ => (W p).left_inv _
    split := spl
    decode := fun mask => dec cert (Box.val ∘ mask)
  }
  exact ⟨inst, witness, small⟩

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end


