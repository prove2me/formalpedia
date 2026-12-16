-- Prove2me | Definitions.hex_e0.hex_97.Def_OAIQ844VE162
-- name    : OAIQ844VE162
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:54:20.642621+00:00
-- url     : https://prove2.me/theorems/e097bd8f-e1d0-5257-bbce-487f3f3a5b3b
-- title:
--   Definitions bundle OAIQ844VE162 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 780 declarations of OpenAI's Lean: 394 definitions and 386 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4282_1_142` and 354 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ManySortedModel_FieldHomomorphism`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/FieldHomomorphism.lean), [`EffectiveVojta_Obstruction_ObstructionOfNetworks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE125`, `OAIQ844VE139` and `OAIQ844VE140` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE167`, `OAIQ844VE181` and `OAIQ844VE182`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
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
import Mathlib.Algebra.Order.Ring.StandardPart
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
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Order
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
import Mathlib.NumberTheory.NumberField.Discriminant.Different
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
import Mathlib.RingTheory.Kaehler.Basic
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
import Mathlib.RingTheory.Valuation.ValuationSubring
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
import Definitions.hex_11.hex_25.Def_OAIQ844VE125
import Definitions.hex_28.hex_7d.Def_OAIQ844VE139
import Definitions.hex_55.hex_ec.Def_OAIQ844VE140

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldHomomorphism
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of number field

Along an internal homomorphism `f : M.Hom K L`, absolute values
restrict correctly on the map of places, and means are unchanged
by pullback. See also the raw `NFHom` laws.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

namespace Hom

variable {M K L} [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] [M.NFHom K L]
variable (f : M.Hom K L)

/-! ### Pullback -/

section
omit [M.Basic]

@[simp] lemma pull_add (a b) : f.pull (a + b) = f.pull a + f.pull b := by
  ext; simp

end

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec91635_4282_1_10 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4282_1_8 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4282_1_8 P))) (ec91635_4282_1_8 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4282_1_8 P)

theorem ec91635_4282_1_12 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

theorem ec91635_4282_1_15 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4282_1_11 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4282_1_11 P))) (ec91635_4282_1_11 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4282_1_11 P)

theorem ec91635_4282_1_22 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat) (x y : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) x) y → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) x)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec91635_4282_1_18 P)

theorem ec91635_4282_1_26 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4282_1_16 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4282_1_16 P))) (ec91635_4282_1_16 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4282_1_16 P)

theorem ec91635_4282_1_27 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec91635_4282_1_18 P)

theorem ec91635_4282_1_28 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y a b c : Real), @Eq.{1} Real (ec91635_4282_1_18 P) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) y) c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec91635_4282_1_18 P)

theorem ec91635_4282_1_30 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_18 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec91635_4282_1_18 P)

theorem ec91635_4282_1_31 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4282_1_16 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4282_1_26 P).1

theorem ec91635_4282_1_35 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4282_1_29 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4282_1_29 P))) (ec91635_4282_1_29 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4282_1_29 P)

theorem ec91635_4282_1_38 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4282_1_33 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4282_1_33 P))) (ec91635_4282_1_33 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4282_1_33 P)

theorem ec91635_4282_1_42 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4282_1_33 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4282_1_38 P).1

theorem ec91635_4282_1_53 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_52 P) (ec91635_4282_1_52 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec91635_4282_1_52 P)

theorem ec91635_4282_1_60 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4282_1_24 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4282_1_31 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K_lo P)

theorem ec91635_4282_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_70 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_70 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec91635_4282_1_70 P)

theorem ec91635_4282_1_74 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_71 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_71 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec91635_4282_1_71 P)

@[reducible] noncomputable def ec91635_4282_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94

@[reducible] noncomputable def ec91635_4282_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94

@[reducible] noncomputable def ec91635_4282_1_97 :
    Nat :=
  ec91635_4282_1_96 (nat_lit 1)

@[reducible] noncomputable def ec91635_4282_1_98 :
    Nat :=
  ec91635_4282_1_95 (nat_lit 1)

@[reducible] noncomputable def ec91635_4282_1_100 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_9

@[reducible] noncomputable def ec91635_4282_1_101 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4282_1_98

@[reducible] noncomputable def ec91635_4282_1_102 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_9

@[reducible] noncomputable def ec91635_4282_1_103 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec91635_4282_1_97

@[reducible] noncomputable def ec91635_4282_1_104 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91635_4282_1_98

@[reducible] noncomputable def ec91635_4282_1_107 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_21

@[reducible] noncomputable def ec91635_4282_1_108 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4282_1_102

@[reducible] noncomputable def ec91635_4282_1_109 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_21

@[reducible] noncomputable def ec91635_4282_1_111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 792281623690503177407238148744848343039)) ec91635_4282_1_101

@[reducible] noncomputable def ec91635_4282_1_112 :
    Nat :=
  Nat.mul (nat_lit 3) ec91635_4282_1_107

@[reducible] noncomputable def ec91635_4282_1_113 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_36

@[reducible] noncomputable def ec91635_4282_1_114 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_36

@[reducible] noncomputable def ec91635_4282_1_115 :
    Nat :=
  Nat.mul (nat_lit 2) ec91635_4282_1_109

@[reducible] noncomputable def ec91635_4282_1_116 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_45

@[reducible] noncomputable def ec91635_4282_1_117 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_45

@[reducible] noncomputable def ec91635_4282_1_118 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_49

@[reducible] noncomputable def ec91635_4282_1_119 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4282_1_117

@[reducible] noncomputable def ec91635_4282_1_120 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_49

@[reducible] noncomputable def ec91635_4282_1_121 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_51

@[reducible] noncomputable def ec91635_4282_1_122 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_51

@[reducible] noncomputable def ec91635_4282_1_123 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_54

@[reducible] noncomputable def ec91635_4282_1_124 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_54

@[reducible] noncomputable def ec91635_4282_1_125 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_58

@[reducible] noncomputable def ec91635_4282_1_126 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_58

@[reducible] noncomputable def ec91635_4282_1_127 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_62

@[reducible] noncomputable def ec91635_4282_1_128 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_62

@[reducible] noncomputable def ec91635_4282_1_129 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_65

@[reducible] noncomputable def ec91635_4282_1_130 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_65

@[reducible] noncomputable def ec91635_4282_1_131 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_67

@[reducible] noncomputable def ec91635_4282_1_132 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_67

@[reducible] noncomputable def ec91635_4282_1_133 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_68

@[reducible] noncomputable def ec91635_4282_1_134 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_68

@[reducible] noncomputable def ec91635_4282_1_135 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4282_1_133

@[reducible] noncomputable def ec91635_4282_1_136 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_69

@[reducible] noncomputable def ec91635_4282_1_137 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_69

@[reducible] noncomputable def ec91635_4282_1_138 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_72

@[reducible] noncomputable def ec91635_4282_1_139 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_72

@[reducible] noncomputable def ec91635_4282_1_140 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_75

@[reducible] noncomputable def ec91635_4282_1_141 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_75

@[reducible] noncomputable def ec91635_4282_1_142 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4282_1_138

@[reducible] noncomputable def ec91635_4282_1_143 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_76

@[reducible] noncomputable def ec91635_4282_1_144 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_76

@[reducible] noncomputable def ec91635_4282_1_145 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_78

@[reducible] noncomputable def ec91635_4282_1_146 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_78

@[reducible] noncomputable def ec91635_4282_1_147 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_81

@[reducible] noncomputable def ec91635_4282_1_148 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_81

@[reducible] noncomputable def ec91635_4282_1_150 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_84

@[reducible] noncomputable def ec91635_4282_1_151 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_84

@[reducible] noncomputable def ec91635_4282_1_152 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4282_1_150

@[reducible] noncomputable def ec91635_4282_1_153 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_88

@[reducible] noncomputable def ec91635_4282_1_154 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_88

@[reducible] noncomputable def ec91635_4282_1_155 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_91

@[reducible] noncomputable def ec91635_4282_1_156 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_91

@[reducible] noncomputable def ec91635_4282_1_157 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_92

@[reducible] noncomputable def ec91635_4282_1_158 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4282_1_155

@[reducible] noncomputable def ec91635_4282_1_159 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_92

@[reducible] noncomputable def ec91635_4282_1_160 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4282_1_159

@[reducible] noncomputable def ec91635_4282_1_161 :
    Nat :=
  ec91635_4282_1_95 ec91635_4282_1_93

@[reducible] noncomputable def ec91635_4282_1_162 :
    Nat :=
  ec91635_4282_1_96 ec91635_4282_1_93

@[reducible] noncomputable def ec91635_4282_1_163 :
    Nat :=
  Nat.add ec91635_4282_1_109 ec91635_4282_1_104

@[reducible] noncomputable def ec91635_4282_1_164 :
    Nat :=
  Nat.add ec91635_4282_1_103 ec91635_4282_1_113

@[reducible] noncomputable def ec91635_4282_1_165 :
    Nat :=
  ec91635_4282_1_3 ec91635_4282_1_164

@[reducible] noncomputable def ec91635_4282_1_166 :
    Nat :=
  Nat.add ec91635_4282_1_118 ec91635_4282_1_100

@[reducible] noncomputable def ec91635_4282_1_168 :
    Nat :=
  Nat.add ec91635_4282_1_121 ec91635_4282_1_104

@[reducible] noncomputable def ec91635_4282_1_169 :
    Nat :=
  ec91635_4282_1_3 ec91635_4282_1_166

@[reducible] noncomputable def ec91635_4282_1_170 :
    Nat :=
  Nat.add ec91635_4282_1_124 ec91635_4282_1_104

@[reducible] noncomputable def ec91635_4282_1_171 :
    Nat :=
  Nat.add ec91635_4282_1_114 ec91635_4282_1_120

@[reducible] noncomputable def ec91635_4282_1_172 :
    Nat :=
  Nat.add ec91635_4282_1_126 ec91635_4282_1_104

@[reducible] noncomputable def ec91635_4282_1_173 :
    Nat :=
  ec91635_4282_1_3 ec91635_4282_1_171

@[reducible] noncomputable def ec91635_4282_1_174 :
    Nat :=
  Nat.add ec91635_4282_1_122 ec91635_4282_1_124

@[reducible] noncomputable def ec91635_4282_1_175 :
    Nat :=
  Nat.add ec91635_4282_1_112 ec91635_4282_1_129

@[reducible] noncomputable def ec91635_4282_1_176 :
    Nat :=
  Nat.add ec91635_4282_1_137 ec91635_4282_1_104

@[reducible] noncomputable def ec91635_4282_1_178 :
    Nat :=
  ec91635_4282_1_4 ec91635_4282_1_174

@[reducible] noncomputable def ec91635_4282_1_179 :
    Nat :=
  Nat.add ec91635_4282_1_144 ec91635_4282_1_104

@[reducible] noncomputable def ec91635_4282_1_180 :
    Nat :=
  Nat.add ec91635_4282_1_125 ec91635_4282_1_127

@[reducible] noncomputable def ec91635_4282_1_181 :
    Nat :=
  ec91635_4282_1_7 ec91635_4282_1_180

@[reducible] noncomputable def ec91635_4282_1_182 :
    Nat :=
  Nat.add ec91635_4282_1_148 ec91635_4282_1_115

@[reducible] noncomputable def ec91635_4282_1_183 :
    Nat :=
  Nat.add ec91635_4282_1_130 ec91635_4282_1_132

@[reducible] noncomputable def ec91635_4282_1_184 :
    Nat :=
  Nat.add ec91635_4282_1_123 ec91635_4282_1_139

@[reducible] noncomputable def ec91635_4282_1_185 :
    Nat :=
  Nat.add ec91635_4282_1_153 ec91635_4282_1_104

@[reducible] noncomputable def ec91635_4282_1_186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 281474976645119)) ec91635_4282_1_184

@[reducible] noncomputable def ec91635_4282_1_188 :
    Nat :=
  Nat.add ec91635_4282_1_136 ec91635_4282_1_134

@[reducible] noncomputable def ec91635_4282_1_189 :
    Nat :=
  ec91635_4282_1_0 ec91635_4282_1_188

@[reducible] noncomputable def ec91635_4282_1_190 :
    Nat :=
  Nat.add ec91635_4282_1_127 ec91635_4282_1_147

@[reducible] noncomputable def ec91635_4282_1_191 :
    Nat :=
  Nat.add ec91635_4282_1_128 ec91635_4282_1_156

@[reducible] noncomputable def ec91635_4282_1_192 :
    Nat :=
  Nat.add ec91635_4282_1_143 ec91635_4282_1_140

@[reducible] noncomputable def ec91635_4282_1_193 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4294967295)) ec91635_4282_1_191

@[reducible] noncomputable def ec91635_4282_1_194 :
    Nat :=
  ec91635_4282_1_5 ec91635_4282_1_192

@[reducible] noncomputable def ec91635_4282_1_196 :
    Nat :=
  Nat.add ec91635_4282_1_119 ec91635_4282_1_163

@[reducible] noncomputable def ec91635_4282_1_197 :
    Nat :=
  Nat.add ec91635_4282_1_111 ec91635_4282_1_173

@[reducible] noncomputable def ec91635_4282_1_198 :
    Nat :=
  Nat.add ec91635_4282_1_141 ec91635_4282_1_161

@[reducible] noncomputable def ec91635_4282_1_199 :
    Nat :=
  Nat.add ec91635_4282_1_154 ec91635_4282_1_151

@[reducible] noncomputable def ec91635_4282_1_200 :
    Nat :=
  Nat.add ec91635_4282_1_157 ec91635_4282_1_145

@[reducible] noncomputable def ec91635_4282_1_201 :
    Nat :=
  ec91635_4282_1_5 ec91635_4282_1_198

@[reducible] noncomputable def ec91635_4282_1_202 :
    Nat :=
  Nat.add ec91635_4282_1_146 ec91635_4282_1_162

@[reducible] noncomputable def ec91635_4282_1_203 :
    Nat :=
  ec91635_4282_1_5 ec91635_4282_1_200

@[reducible] noncomputable def ec91635_4282_1_204 :
    Nat :=
  ec91635_4282_1_1 ec91635_4282_1_199

@[reducible] noncomputable def ec91635_4282_1_206 :
    Nat :=
  Nat.add ec91635_4282_1_135 ec91635_4282_1_168

@[reducible] noncomputable def ec91635_4282_1_207 :
    Nat :=
  ec91635_4282_1_4 ec91635_4282_1_206

@[reducible] noncomputable def ec91635_4282_1_208 :
    Nat :=
  Nat.add ec91635_4282_1_108 ec91635_4282_1_185

@[reducible] noncomputable def ec91635_4282_1_209 :
    Nat :=
  Nat.add ec91635_4282_1_142 ec91635_4282_1_172

@[reducible] noncomputable def ec91635_4282_1_210 :
    Nat :=
  ec91635_4282_1_1 ec91635_4282_1_208

@[reducible] noncomputable def ec91635_4282_1_211 :
    Nat :=
  ec91635_4282_1_7 ec91635_4282_1_209

@[reducible] noncomputable def ec91635_4282_1_212 :
    Nat :=
  Nat.add ec91635_4282_1_160 ec91635_4282_1_170

@[reducible] noncomputable def ec91635_4282_1_214 :
    Nat :=
  Nat.add ec91635_4282_1_152 ec91635_4282_1_176

@[reducible] noncomputable def ec91635_4282_1_215 :
    Nat :=
  ec91635_4282_1_0 ec91635_4282_1_214

@[reducible] noncomputable def ec91635_4282_1_216 :
    Nat :=
  Nat.add ec91635_4282_1_131 ec91635_4282_1_190

@[reducible] noncomputable def ec91635_4282_1_217 :
    Nat :=
  Nat.add ec91635_4282_1_158 ec91635_4282_1_179

@[reducible] noncomputable def ec91635_4282_1_218 :
    Nat :=
  ec91635_4282_1_5 ec91635_4282_1_217

@[reducible] noncomputable def ec91635_4282_1_219 :
    Nat :=
  Nat.add ec91635_4282_1_202 ec91635_4282_1_116

@[reducible] noncomputable def ec91635_4282_1_220 :
    Nat :=
  ec91635_4282_1_5 ec91635_4282_1_219

@[reducible] noncomputable def ec91635_4282_1_222 :
    Nat :=
  Nat.add ec91635_4282_1_181 ec91635_4282_1_183

@[reducible] noncomputable def ec91635_4282_1_223 :
    Nat :=
  Nat.add ec91635_4282_1_203 ec91635_4282_1_169

@[reducible] noncomputable def ec91635_4282_1_224 :
    Nat :=
  Nat.add ec91635_4282_1_189 ec91635_4282_1_186

@[reducible] noncomputable def ec91635_4282_1_225 :
    Nat :=
  Nat.add ec91635_4282_1_182 ec91635_4282_1_201

@[reducible] noncomputable def ec91635_4282_1_228 :
    Nat :=
  Nat.add ec91635_4282_1_212 ec91635_4282_1_197

@[reducible] noncomputable def ec91635_4282_1_229 :
    Nat :=
  Nat.add ec91635_4282_1_216 ec91635_4282_1_204

@[reducible] noncomputable def ec91635_4282_1_230 :
    Nat :=
  Nat.add ec91635_4282_1_220 ec91635_4282_1_196

@[reducible] noncomputable def ec91635_4282_1_231 :
    Nat :=
  Nat.add ec91635_4282_1_178 ec91635_4282_1_222

@[reducible] noncomputable def ec91635_4282_1_232 :
    Nat :=
  Nat.add ec91635_4282_1_165 ec91635_4282_1_224

@[reducible] noncomputable def ec91635_4282_1_234 :
    Nat :=
  Nat.add ec91635_4282_1_211 ec91635_4282_1_215

@[reducible] noncomputable def ec91635_4282_1_235 :
    Nat :=
  Nat.add ec91635_4282_1_218 ec91635_4282_1_210

@[reducible] noncomputable def ec91635_4282_1_236 :
    Nat :=
  Nat.add ec91635_4282_1_175 ec91635_4282_1_225

@[reducible] noncomputable def ec91635_4282_1_238 :
    Nat :=
  Nat.add ec91635_4282_1_193 ec91635_4282_1_223

@[reducible] noncomputable def ec91635_4282_1_241 :
    Nat :=
  Nat.add ec91635_4282_1_194 ec91635_4282_1_229

@[reducible] noncomputable def ec91635_4282_1_243 :
    Nat :=
  Nat.add ec91635_4282_1_207 ec91635_4282_1_234

@[reducible] noncomputable def ec91635_4282_1_247 :
    Nat :=
  Nat.add ec91635_4282_1_228 ec91635_4282_1_231

@[reducible] noncomputable def ec91635_4282_1_249 :
    Nat :=
  Nat.add ec91635_4282_1_235 ec91635_4282_1_230

@[reducible] noncomputable def ec91635_4282_1_252 :
    Nat :=
  Nat.add ec91635_4282_1_238 ec91635_4282_1_236

theorem ec91635_4282_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)

theorem ec91635_4282_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)

theorem ec91635_4282_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_94 (ec91635_4282_1_251 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)

theorem ec91635_4282_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)

theorem ec91635_4282_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4282_1_253 P)

theorem ec91635_4282_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4282_1_253 P)

theorem ec91635_4282_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91635_4282_1_253 P)

theorem ec91635_4282_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4282_1_253 P)

theorem ec91635_4282_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91635_4282_1_253 P)

theorem ec91635_4282_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_4282_1_253 P)

theorem ec91635_4282_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4282_1_253 P)

theorem ec91635_4282_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4282_1_253 P)

theorem ec91635_4282_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4282_1_253 P)

@[reducible] noncomputable def ec91635_4282_1_267 :
    Nat :=
  Nat.add ec91635_4282_1_232 ec91635_4282_1_241

@[reducible] noncomputable def ec91635_4282_1_268 :
    Nat :=
  Nat.add ec91635_4282_1_243 ec91635_4282_1_249

@[reducible] noncomputable def ec91635_4282_1_269 :
    Nat :=
  Nat.add ec91635_4282_1_247 ec91635_4282_1_267

@[reducible] noncomputable def ec91635_4282_1_270 :
    Nat :=
  Nat.add ec91635_4282_1_252 ec91635_4282_1_268

theorem ec91635_4282_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_93 (ec91635_4282_1_250 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_93 (ec91635_4282_1_14 P) (ec91635_4282_1_250 P) (ec91635_4282_1_256 P)

theorem ec91635_4282_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_92 (ec91635_4282_1_248 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_92 (ec91635_4282_1_13 P) (ec91635_4282_1_248 P) (ec91635_4282_1_271 P)

theorem ec91635_4282_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_91 (ec91635_4282_1_246 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_91 (ec91635_4282_1_46 P) (ec91635_4282_1_246 P) (ec91635_4282_1_272 P)

theorem ec91635_4282_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_88 (ec91635_4282_1_245 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_88 (ec91635_4282_1_11 P) (ec91635_4282_1_245 P) (ec91635_4282_1_273 P)

theorem ec91635_4282_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_84 (ec91635_4282_1_244 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_84 (ec91635_4282_1_37 P) (ec91635_4282_1_244 P) (ec91635_4282_1_274 P)

theorem ec91635_4282_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_37 P))) (Nat.mul (nat_lit 65536) ec91635_4282_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_264 P (ec91635_4282_1_37 P) ec91635_4282_1_150 (nat_lit 65536) (ec91635_4282_1_254 P ec91635_4282_1_84 (ec91635_4282_1_37 P) (ec91635_4282_1_244 P) (ec91635_4282_1_274 P))

theorem ec91635_4282_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_85 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_81 (ec91635_4282_1_85 P) (ec91635_4282_1_242 P) (ec91635_4282_1_275 P)

theorem ec91635_4282_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_81 (ec91635_4282_1_242 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_81 (ec91635_4282_1_85 P) (ec91635_4282_1_242 P) (ec91635_4282_1_275 P)

theorem ec91635_4282_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_85 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_81 (ec91635_4282_1_85 P) (ec91635_4282_1_242 P) (ec91635_4282_1_275 P)

theorem ec91635_4282_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_16 P) ec91635_4282_1_39) ec91635_4282_1_176 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_37 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_16 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_152 ec91635_4282_1_176) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_37 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_16 P) ec91635_4282_1_39) ec91635_4282_1_152 ec91635_4282_1_176 (ec91635_4282_1_276 P)

theorem ec91635_4282_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_57 P) ec91635_4282_1_115 → @Eq.{1} Real (ec91635_4282_1_85 P) (ec91635_4282_1_57 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_148 ec91635_4282_1_115) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_262 P (ec91635_4282_1_85 P) (ec91635_4282_1_57 P) ec91635_4282_1_148 ec91635_4282_1_115 (ec91635_4282_1_279 P)

theorem ec91635_4282_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_78 (ec91635_4282_1_240 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_78 (ec91635_4282_1_34 P) (ec91635_4282_1_240 P) (ec91635_4282_1_278 P)

theorem ec91635_4282_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_34 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_78 (ec91635_4282_1_34 P) (ec91635_4282_1_240 P) (ec91635_4282_1_278 P)

theorem ec91635_4282_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_34 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_78 (ec91635_4282_1_34 P) (ec91635_4282_1_240 P) (ec91635_4282_1_278 P)

theorem ec91635_4282_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_14 P)) ec91635_4282_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_34 P) (ec91635_4282_1_14 P))) (Nat.add ec91635_4282_1_146 ec91635_4282_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91635_4282_1_253 P) (ec91635_4282_1_34 P) (ec91635_4282_1_14 P) ec91635_4282_1_146 ec91635_4282_1_162 (ec91635_4282_1_283 P)

theorem ec91635_4282_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_76 (ec91635_4282_1_239 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_76 (ec91635_4282_1_33 P) (ec91635_4282_1_239 P) (ec91635_4282_1_282 P)

theorem ec91635_4282_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_33 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_76 (ec91635_4282_1_33 P) (ec91635_4282_1_239 P) (ec91635_4282_1_282 P)

theorem ec91635_4282_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_33 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_76 (ec91635_4282_1_33 P) (ec91635_4282_1_239 P) (ec91635_4282_1_282 P)

theorem ec91635_4282_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) ec91635_4282_1_39 ec91635_4282_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_33 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_144 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_263 P (ec91635_4282_1_33 P) ec91635_4282_1_39 ec91635_4282_1_144 ec91635_4282_1_104 (ec91635_4282_1_287 P)

theorem ec91635_4282_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_47 P) ec91635_4282_1_140 → @Eq.{1} Real (ec91635_4282_1_47 P) (ec91635_4282_1_33 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_143 ec91635_4282_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (ec91635_4282_1_33 P) (ec91635_4282_1_47 P) ec91635_4282_1_143 ec91635_4282_1_140 (ec91635_4282_1_288 P)

theorem ec91635_4282_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_47 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_75 (ec91635_4282_1_47 P) (ec91635_4282_1_237 P) (ec91635_4282_1_286 P)

theorem ec91635_4282_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_75 (ec91635_4282_1_237 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_75 (ec91635_4282_1_47 P) (ec91635_4282_1_237 P) (ec91635_4282_1_286 P)

theorem ec91635_4282_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_47 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_75 (ec91635_4282_1_47 P) (ec91635_4282_1_237 P) (ec91635_4282_1_286 P)

theorem ec91635_4282_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_34 P) (ec91635_4282_1_14 P))) (Nat.add ec91635_4282_1_146 ec91635_4282_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_285 P (ec91635_4282_1_254 P ec91635_4282_1_93 (ec91635_4282_1_14 P) (ec91635_4282_1_250 P) (ec91635_4282_1_256 P))

theorem ec91635_4282_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_14 P) ec91635_4282_1_161 → @LE.le.{0} Real Real.instLE (ec91635_4282_1_47 P) (ec91635_4282_1_14 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_141 ec91635_4282_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_261 P (ec91635_4282_1_47 P) (ec91635_4282_1_14 P) ec91635_4282_1_141 ec91635_4282_1_161 (ec91635_4282_1_291 P)

theorem ec91635_4282_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_72 (ec91635_4282_1_19 P) (ec91635_4282_1_233 P) (ec91635_4282_1_292 P)

theorem ec91635_4282_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_72 (ec91635_4282_1_233 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_72 (ec91635_4282_1_19 P) (ec91635_4282_1_233 P) (ec91635_4282_1_292 P)

theorem ec91635_4282_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_19 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_72 (ec91635_4282_1_19 P) (ec91635_4282_1_233 P) (ec91635_4282_1_292 P)

theorem ec91635_4282_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_55 P) ec91635_4282_1_116 → @Eq.{1} Real (ec91635_4282_1_55 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_34 P) (ec91635_4282_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_202 ec91635_4282_1_116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_34 P) (ec91635_4282_1_14 P)) (ec91635_4282_1_55 P) ec91635_4282_1_202 ec91635_4282_1_116 (ec91635_4282_1_294 P)

theorem ec91635_4282_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_19 P))) (Nat.mul (nat_lit 65536) ec91635_4282_1_138) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_264 P (ec91635_4282_1_19 P) ec91635_4282_1_138 (nat_lit 65536) (ec91635_4282_1_296 P)

theorem ec91635_4282_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_16 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_69 (ec91635_4282_1_16 P) (ec91635_4282_1_227 P) (ec91635_4282_1_297 P)

theorem ec91635_4282_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_69 (ec91635_4282_1_227 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_69 (ec91635_4282_1_16 P) (ec91635_4282_1_227 P) (ec91635_4282_1_297 P)

theorem ec91635_4282_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_16 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_69 (ec91635_4282_1_16 P) (ec91635_4282_1_227 P) (ec91635_4282_1_297 P)

theorem ec91635_4282_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_37 P) (ec91635_4282_1_11 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_154 ec91635_4282_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (ec91635_4282_1_11 P) (ec91635_4282_1_37 P) ec91635_4282_1_154 ec91635_4282_1_151 (ec91635_4282_1_254 P ec91635_4282_1_88 (ec91635_4282_1_11 P) (ec91635_4282_1_245 P) (ec91635_4282_1_273 P)) (ec91635_4282_1_255 P ec91635_4282_1_84 (ec91635_4282_1_37 P) (ec91635_4282_1_244 P) (ec91635_4282_1_274 P))

theorem ec91635_4282_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_154 ec91635_4282_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_304 P (ec91635_4282_1_15 P).2

theorem ec91635_4282_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_6 P) ec91635_4282_1_39) ec91635_4282_1_172 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_6 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_142 ec91635_4282_1_172) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_6 P) ec91635_4282_1_39) ec91635_4282_1_142 ec91635_4282_1_172 (ec91635_4282_1_300 P)

theorem ec91635_4282_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_34 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_13 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_157 ec91635_4282_1_145) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_13 P)) (ec91635_4282_1_34 P) ec91635_4282_1_157 ec91635_4282_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91635_4282_1_253 P) (ec91635_4282_1_13 P) ec91635_4282_1_157 (ec91635_4282_1_255 P ec91635_4282_1_92 (ec91635_4282_1_13 P) (ec91635_4282_1_248 P) (ec91635_4282_1_271 P))) (ec91635_4282_1_284 P)

theorem ec91635_4282_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) ec91635_4282_1_39 ec91635_4282_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_16 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_137 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_263 P (ec91635_4282_1_16 P) ec91635_4282_1_39 ec91635_4282_1_137 ec91635_4282_1_104 (ec91635_4282_1_301 P)

theorem ec91635_4282_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_157 ec91635_4282_1_145) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_307 P (ec91635_4282_1_12 P).1

theorem ec91635_4282_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_40 P) ec91635_4282_1_134 → @Eq.{1} Real (ec91635_4282_1_40 P) (ec91635_4282_1_16 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_136 ec91635_4282_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (ec91635_4282_1_16 P) (ec91635_4282_1_40 P) ec91635_4282_1_136 ec91635_4282_1_134 (ec91635_4282_1_303 P)

theorem ec91635_4282_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4282_1_47 P) (ec91635_4282_1_14 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_141 ec91635_4282_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_295 P (ec91635_4282_1_255 P ec91635_4282_1_93 (ec91635_4282_1_14 P) (ec91635_4282_1_250 P) (ec91635_4282_1_256 P))

theorem ec91635_4282_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_141 ec91635_4282_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_311 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91635_4282_1_41 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H_lo P) (ec91635_4282_1_42 P))

theorem ec91635_4282_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_40 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_68 (ec91635_4282_1_40 P) (ec91635_4282_1_226 P) (ec91635_4282_1_302 P)

theorem ec91635_4282_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_68 (ec91635_4282_1_40 P) (ec91635_4282_1_226 P) (ec91635_4282_1_302 P)

theorem ec91635_4282_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_68 (ec91635_4282_1_226 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_68 (ec91635_4282_1_40 P) (ec91635_4282_1_226 P) (ec91635_4282_1_302 P)

theorem ec91635_4282_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 1208925819333149903028223)) ec91635_4282_1_199) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_199 Bool.false (nat_lit 1208925819333149903028223) (ec91635_4282_1_305 P)

theorem ec91635_4282_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91635_4282_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_200 Bool.false (nat_lit 65535) (ec91635_4282_1_309 P)

theorem ec91635_4282_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91635_4282_1_198) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_198 Bool.false (nat_lit 65535) (ec91635_4282_1_312 P)

theorem ec91635_4282_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_40 P))) (Nat.mul (nat_lit 65536) ec91635_4282_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_264 P (ec91635_4282_1_40 P) ec91635_4282_1_133 (nat_lit 65536) (ec91635_4282_1_313 P)

theorem ec91635_4282_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_67 (ec91635_4282_1_99 P) (ec91635_4282_1_221 P) (ec91635_4282_1_315 P)

theorem ec91635_4282_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_99 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_67 (ec91635_4282_1_99 P) (ec91635_4282_1_221 P) (ec91635_4282_1_315 P)

theorem ec91635_4282_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_67 (ec91635_4282_1_221 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_67 (ec91635_4282_1_99 P) (ec91635_4282_1_221 P) (ec91635_4282_1_315 P)

theorem ec91635_4282_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_169 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_203 ec91635_4282_1_169) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_203 ec91635_4282_1_169 Bool.false Bool.false (ec91635_4282_1_317 P)

theorem ec91635_4282_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_24 P) ec91635_4282_1_39) ec91635_4282_1_168 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_40 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_24 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_135 ec91635_4282_1_168) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_40 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_24 P) ec91635_4282_1_39) ec91635_4282_1_135 ec91635_4282_1_168 (ec91635_4282_1_319 P)

theorem ec91635_4282_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_65 (ec91635_4282_1_213 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_65 (ec91635_4282_1_86 P) (ec91635_4282_1_213 P) (ec91635_4282_1_322 P)

theorem ec91635_4282_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_65 (ec91635_4282_1_86 P) (ec91635_4282_1_213 P) (ec91635_4282_1_322 P)

theorem ec91635_4282_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_65 (ec91635_4282_1_86 P) (ec91635_4282_1_213 P) (ec91635_4282_1_322 P)

theorem ec91635_4282_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_29 P) (ec91635_4282_1_85 P)) ec91635_4282_1_190 → @Eq.{1} Real (ec91635_4282_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_29 P) (ec91635_4282_1_85 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_131 ec91635_4282_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_262 P (ec91635_4282_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_29 P) (ec91635_4282_1_85 P)) ec91635_4282_1_131 ec91635_4282_1_190 (ec91635_4282_1_321 P)

theorem ec91635_4282_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_29 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_62 (ec91635_4282_1_29 P) (ec91635_4282_1_205 P) (ec91635_4282_1_325 P)

theorem ec91635_4282_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_62 (ec91635_4282_1_205 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_62 (ec91635_4282_1_29 P) (ec91635_4282_1_205 P) (ec91635_4282_1_325 P)

theorem ec91635_4282_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_29 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_62 (ec91635_4282_1_29 P) (ec91635_4282_1_205 P) (ec91635_4282_1_325 P)

theorem ec91635_4282_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_99 P) ec91635_4282_1_132 → @LT.lt.{0} Real Real.instLT (ec91635_4282_1_86 P) (ec91635_4282_1_99 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_130 ec91635_4282_1_132) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P (ec91635_4282_1_86 P) (ec91635_4282_1_99 P) ec91635_4282_1_130 ec91635_4282_1_132 (ec91635_4282_1_327 P)

theorem ec91635_4282_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_46 P) ec91635_4282_1_156 → @Eq.{1} Real (ec91635_4282_1_46 P) (ec91635_4282_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_128 ec91635_4282_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (ec91635_4282_1_29 P) (ec91635_4282_1_46 P) ec91635_4282_1_128 ec91635_4282_1_156 (ec91635_4282_1_329 P)

theorem ec91635_4282_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_58 (ec91635_4282_1_195 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_58 (ec91635_4282_1_6 P) (ec91635_4282_1_195 P) (ec91635_4282_1_330 P)

theorem ec91635_4282_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_6 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_58 (ec91635_4282_1_6 P) (ec91635_4282_1_195 P) (ec91635_4282_1_330 P)

theorem ec91635_4282_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_6 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_58 (ec91635_4282_1_6 P) (ec91635_4282_1_195 P) (ec91635_4282_1_330 P)

theorem ec91635_4282_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_85 P) ec91635_4282_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_29 P) (ec91635_4282_1_85 P)) (Nat.add ec91635_4282_1_127 ec91635_4282_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_263 P (ec91635_4282_1_29 P) (ec91635_4282_1_85 P) ec91635_4282_1_127 ec91635_4282_1_147 (ec91635_4282_1_331 P)

theorem ec91635_4282_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) ec91635_4282_1_39 ec91635_4282_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_6 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_126 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_263 P (ec91635_4282_1_6 P) ec91635_4282_1_39 ec91635_4282_1_126 ec91635_4282_1_104 (ec91635_4282_1_336 P)

theorem ec91635_4282_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_29 P) ec91635_4282_1_127 → @LE.le.{0} Real Real.instLE (ec91635_4282_1_6 P) (ec91635_4282_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_125 ec91635_4282_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_261 P (ec91635_4282_1_6 P) (ec91635_4282_1_29 P) ec91635_4282_1_125 ec91635_4282_1_127 (ec91635_4282_1_335 P)

theorem ec91635_4282_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4282_1_187 P) (ec91635_4282_1_334 P)

theorem ec91635_4282_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4282_1_187 P) (ec91635_4282_1_334 P)

theorem ec91635_4282_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_54 (ec91635_4282_1_187 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4282_1_187 P) (ec91635_4282_1_334 P)

theorem ec91635_4282_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) ec91635_4282_1_39 ec91635_4282_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_124 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_263 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4282_1_39 ec91635_4282_1_124 ec91635_4282_1_104 (ec91635_4282_1_341 P)

theorem ec91635_4282_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_24 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_51 (ec91635_4282_1_24 P) (ec91635_4282_1_177 P) (ec91635_4282_1_342 P)

theorem ec91635_4282_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_24 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_51 (ec91635_4282_1_24 P) (ec91635_4282_1_177 P) (ec91635_4282_1_342 P)

theorem ec91635_4282_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_51 (ec91635_4282_1_177 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_51 (ec91635_4282_1_24 P) (ec91635_4282_1_177 P) (ec91635_4282_1_342 P)

theorem ec91635_4282_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_19 P) ec91635_4282_1_139 → @Eq.{1} Real (ec91635_4282_1_19 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_123 ec91635_4282_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4282_1_19 P) ec91635_4282_1_123 ec91635_4282_1_139 (ec91635_4282_1_340 P)

theorem ec91635_4282_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_8 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_49 (ec91635_4282_1_8 P) (ec91635_4282_1_167 P) (ec91635_4282_1_346 P)

theorem ec91635_4282_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_8 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_49 (ec91635_4282_1_8 P) (ec91635_4282_1_167 P) (ec91635_4282_1_346 P)

theorem ec91635_4282_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_49 (ec91635_4282_1_167 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_49 (ec91635_4282_1_8 P) (ec91635_4282_1_167 P) (ec91635_4282_1_346 P)

theorem ec91635_4282_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) ec91635_4282_1_39 ec91635_4282_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_24 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_121 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_263 P (ec91635_4282_1_24 P) ec91635_4282_1_39 ec91635_4282_1_121 ec91635_4282_1_104 (ec91635_4282_1_344 P)

theorem ec91635_4282_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4282_1_124 → @LE.le.{0} Real Real.instLE (ec91635_4282_1_24 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_122 ec91635_4282_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_261 P (ec91635_4282_1_24 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4282_1_122 ec91635_4282_1_124 (ec91635_4282_1_345 P)

theorem ec91635_4282_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_55 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_45 (ec91635_4282_1_55 P) (ec91635_4282_1_149 P) (ec91635_4282_1_350 P)

theorem ec91635_4282_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_45 (ec91635_4282_1_55 P) (ec91635_4282_1_149 P) (ec91635_4282_1_350 P)

theorem ec91635_4282_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_45 (ec91635_4282_1_149 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_45 (ec91635_4282_1_55 P) (ec91635_4282_1_149 P) (ec91635_4282_1_350 P)

theorem ec91635_4282_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_25 P) ec91635_4282_1_100 → @Eq.{1} Real (ec91635_4282_1_25 P) (ec91635_4282_1_8 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_118 ec91635_4282_1_100) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (ec91635_4282_1_8 P) (ec91635_4282_1_25 P) ec91635_4282_1_118 ec91635_4282_1_100 (ec91635_4282_1_348 P)

theorem ec91635_4282_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_55 P))) (Nat.mul (nat_lit 65536) ec91635_4282_1_117) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_264 P (ec91635_4282_1_55 P) ec91635_4282_1_117 (nat_lit 65536) (ec91635_4282_1_354 P)

theorem ec91635_4282_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_36 (ec91635_4282_1_90 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_36 ec91635_4282_1_80 (ec91635_4282_1_90 P) (ec91635_4282_1_355 P)

theorem ec91635_4282_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4282_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_36 ec91635_4282_1_80 (ec91635_4282_1_90 P) (ec91635_4282_1_355 P)

theorem ec91635_4282_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) ec91635_4282_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_36 ec91635_4282_1_80 (ec91635_4282_1_90 P) (ec91635_4282_1_355 P)

theorem ec91635_4282_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_46 P) (ec91635_4282_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_128 ec91635_4282_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_333 P (ec91635_4282_1_255 P ec91635_4282_1_91 (ec91635_4282_1_46 P) (ec91635_4282_1_246 P) (ec91635_4282_1_272 P))

theorem ec91635_4282_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_128 ec91635_4282_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_361 P (ec91635_4282_1_35 P).2

theorem ec91635_4282_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_52 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_21 (ec91635_4282_1_52 P) (ec91635_4282_1_66 P) (ec91635_4282_1_358 P)

theorem ec91635_4282_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_52 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_21 (ec91635_4282_1_52 P) (ec91635_4282_1_66 P) (ec91635_4282_1_358 P)

theorem ec91635_4282_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_21 (ec91635_4282_1_66 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_21 (ec91635_4282_1_52 P) (ec91635_4282_1_66 P) (ec91635_4282_1_358 P)

theorem ec91635_4282_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_8 P) ec91635_4282_1_120 → @LE.le.{0} Real Real.instLE ec91635_4282_1_80 (ec91635_4282_1_8 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_114 ec91635_4282_1_120) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_261 P ec91635_4282_1_80 (ec91635_4282_1_8 P) ec91635_4282_1_114 ec91635_4282_1_120 (ec91635_4282_1_359 P)

theorem ec91635_4282_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_47 P) (ec91635_4282_1_33 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_143 ec91635_4282_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_290 P (ec91635_4282_1_293 P)

theorem ec91635_4282_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_143 ec91635_4282_1_140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_367 P (ec91635_4282_1_38 P).2

theorem ec91635_4282_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_52 P) ec91635_4282_1_39) ec91635_4282_1_163 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_52 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_119 ec91635_4282_1_163) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_52 P) ec91635_4282_1_39) ec91635_4282_1_119 ec91635_4282_1_163 (ec91635_4282_1_357 P)

theorem ec91635_4282_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4282_1_25 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 ec91635_4282_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P ec91635_4282_1_9 (ec91635_4282_1_25 P) ec91635_4282_1_48 (ec91635_4282_1_365 P)

theorem ec91635_4282_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (ec91635_4282_1_25 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 ec91635_4282_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P ec91635_4282_1_9 (ec91635_4282_1_25 P) ec91635_4282_1_48 (ec91635_4282_1_365 P)

theorem ec91635_4282_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) ec91635_4282_1_9 ec91635_4282_1_48 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_257 P ec91635_4282_1_9 (ec91635_4282_1_25 P) ec91635_4282_1_48 (ec91635_4282_1_365 P)

theorem ec91635_4282_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec91635_4282_1_52 P)) (Nat.mul (nat_lit 2) ec91635_4282_1_109) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_266 P (ec91635_4282_1_52 P) ec91635_4282_1_109 (nat_lit 2) (ec91635_4282_1_364 P)

theorem ec91635_4282_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec91635_4282_1_52 P))) (Nat.mul (nat_lit 3) ec91635_4282_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_264 P (ec91635_4282_1_52 P) ec91635_4282_1_107 (nat_lit 3) (ec91635_4282_1_363 P)

theorem ec91635_4282_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 4294967295)) ec91635_4282_1_191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_191 Bool.false (nat_lit 4294967295) (ec91635_4282_1_362 P)

theorem ec91635_4282_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91635_4282_1_192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_192 Bool.false (nat_lit 65535) (ec91635_4282_1_368 P)

theorem ec91635_4282_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4282_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4282_1_94 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_254 P (nat_lit 1) ec91635_4282_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3169126500783440103298247262604093554704)) (ec91635_4282_1_372 P)

theorem ec91635_4282_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)) ec91635_4282_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4282_1_94 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_255 P (nat_lit 1) ec91635_4282_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3169126500783440103298247262604093554704)) (ec91635_4282_1_372 P)

theorem ec91635_4282_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_25 P))) (Nat.mul (nat_lit 65536) ec91635_4282_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_264 P (ec91635_4282_1_25 P) ec91635_4282_1_102 (nat_lit 65536) (ec91635_4282_1_370 P)

theorem ec91635_4282_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (ec91635_4282_1_86 P) ec91635_4282_1_129 → @Eq.{1} Real (ec91635_4282_1_86 P) (ec91635_4282_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_112 ec91635_4282_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (ec91635_4282_1_56 P) (ec91635_4282_1_86 P) ec91635_4282_1_112 ec91635_4282_1_129 (ec91635_4282_1_374 P)

theorem ec91635_4282_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_223 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_193 ec91635_4282_1_223) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_193 ec91635_4282_1_223 Bool.false Bool.false (ec91635_4282_1_376 P)

theorem ec91635_4282_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_194 ec91635_4282_1_229) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_194 ec91635_4282_1_229 Bool.false Bool.false (ec91635_4282_1_377 P)

theorem ec91635_4282_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec91635_4282_1_23)) (Nat.mul (nat_lit 10000000000) ec91635_4282_1_97) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_264 P ec91635_4282_1_23 ec91635_4282_1_97 (nat_lit 10000000000) (ec91635_4282_1_378 P)

theorem ec91635_4282_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91635_4282_1_23) (Nat.mul (nat_lit 1048576) ec91635_4282_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_266 P ec91635_4282_1_23 ec91635_4282_1_98 (nat_lit 1048576) (ec91635_4282_1_379 P)

theorem ec91635_4282_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_11 P) ec91635_4282_1_39) ec91635_4282_1_185 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_25 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_11 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_108 ec91635_4282_1_185) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_25 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_11 P) ec91635_4282_1_39) ec91635_4282_1_108 ec91635_4282_1_185 (ec91635_4282_1_380 P)

theorem ec91635_4282_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4282_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add (nat_lit 0) ec91635_4282_1_98) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4282_1_23 (nat_lit 0) ec91635_4282_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_4282_1_253 P)) (ec91635_4282_1_379 P)

theorem ec91635_4282_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add (nat_lit 0) ec91635_4282_1_98) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_387 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec91635_4282_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) ec91635_4282_1_80 ec91635_4282_1_113 → @Eq.{1} Real ec91635_4282_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec91635_4282_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_103 ec91635_4282_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_260 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec91635_4282_1_23) ec91635_4282_1_80 ec91635_4282_1_103 ec91635_4282_1_113 (ec91635_4282_1_384 P)

theorem ec91635_4282_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 792281623690503177407238148744848343039)) ec91635_4282_1_101) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_101 Bool.true (nat_lit 792281623690503177407238148744848343039) (ec91635_4282_1_388 P)

theorem ec91635_4282_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_29 P) (ec91635_4282_1_85 P)) (Nat.add ec91635_4282_1_127 ec91635_4282_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_337 P (ec91635_4282_1_277 P)

theorem ec91635_4282_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_173 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_111 ec91635_4282_1_173) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_111 ec91635_4282_1_173 Bool.true Bool.false (ec91635_4282_1_390 P)

theorem ec91635_4282_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_40 P) (ec91635_4282_1_16 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_136 ec91635_4282_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_310 P (ec91635_4282_1_314 P)

theorem ec91635_4282_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_136 ec91635_4282_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_393 P (ec91635_4282_1_26 P).2

theorem ec91635_4282_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 18446744069414518783)) ec91635_4282_1_188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_188 Bool.false (nat_lit 18446744069414518783) (ec91635_4282_1_394 P)

theorem ec91635_4282_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_189 ec91635_4282_1_186) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_189 ec91635_4282_1_186 Bool.false Bool.false (ec91635_4282_1_395 P)

theorem ec91635_4282_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_11 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_153 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_263 P (ec91635_4282_1_11 P) ec91635_4282_1_39 ec91635_4282_1_153 ec91635_4282_1_104 (ec91635_4282_1_255 P ec91635_4282_1_88 (ec91635_4282_1_11 P) (ec91635_4282_1_245 P) (ec91635_4282_1_273 P)) (ec91635_4282_1_385 P)

theorem ec91635_4282_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_19 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_123 ec91635_4282_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_347 P (ec91635_4282_1_298 P)

theorem ec91635_4282_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_123 ec91635_4282_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_398 P (ec91635_4282_1_2 P).2

theorem ec91635_4282_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_85 P) (ec91635_4282_1_57 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_148 ec91635_4282_1_115) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_281 P (ec91635_4282_1_373 P)

theorem ec91635_4282_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4282_1_86 P) (ec91635_4282_1_99 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_130 ec91635_4282_1_132) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_332 P (ec91635_4282_1_320 P)

theorem ec91635_4282_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 281474976645119)) ec91635_4282_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_184 Bool.false (nat_lit 281474976645119) (ec91635_4282_1_399 P)

theorem ec91635_4282_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_148 ec91635_4282_1_115) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_400 P (ec91635_4282_1_27 P (ec91635_4282_1_70 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec91635_4282_1_85 P) (ec91635_4282_1_57 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec91635_4282_1_50 P (ec91635_4282_1_70 P)) (ec91635_4282_1_85 P) (ec91635_4282_1_105 P) (ec91635_4282_1_28 P (ec91635_4282_1_70 P) (ec91635_4282_1_59 P) (ec91635_4282_1_87 P) (ec91635_4282_1_105 P) (ec91635_4282_1_30 P) (ec91635_4282_1_73 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec91635_4282_1_18 P) ec91635_4282_1_23 (ec91635_4282_1_87 P) (ec91635_4282_1_87 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec91635_4282_1_87 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec91635_4282_1_70 P) (ec91635_4282_1_18 P) (ec91635_4282_1_87 P) (ec91635_4282_1_59 P) (ec91635_4282_1_105 P) (ec91635_4282_1_73 P) (ec91635_4282_1_30 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec91635_4282_1_18 P) (ec91635_4282_1_87 P) ec91635_4282_1_23 (ec91635_4282_1_87 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec91635_4282_1_87 P))))) (ec91635_4282_1_22 P (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91635_4282_1_52 P) (ec91635_4282_1_53 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91635_4282_1_70 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91635_4282_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

theorem ec91635_4282_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_182 ec91635_4282_1_201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_182 ec91635_4282_1_201 Bool.false Bool.false (ec91635_4282_1_403 P)

theorem ec91635_4282_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_55 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_34 P) (ec91635_4282_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_202 ec91635_4282_1_116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_299 P (ec91635_4282_1_353 P)

theorem ec91635_4282_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4282_1_6 P) (ec91635_4282_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_125 ec91635_4282_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_339 P (ec91635_4282_1_331 P)

theorem ec91635_4282_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_125 ec91635_4282_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_408 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P)

theorem ec91635_4282_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_33 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_144 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_289 P (ec91635_4282_1_385 P)

theorem ec91635_4282_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 4294967294)) ec91635_4282_1_180) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_180 Bool.false (nat_lit 4294967294) (ec91635_4282_1_409 P)

theorem ec91635_4282_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_183 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_181 ec91635_4282_1_183) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_181 ec91635_4282_1_183 Bool.false Bool.true (ec91635_4282_1_412 P)

theorem ec91635_4282_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_16 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_137 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_308 P (ec91635_4282_1_385 P)

theorem ec91635_4282_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4282_1_24 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_122 ec91635_4282_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_352 P (ec91635_4282_1_341 P)

theorem ec91635_4282_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_122 ec91635_4282_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_415 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K_lo P)

theorem ec91635_4282_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 281474976645118)) ec91635_4282_1_174) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_174 Bool.false (nat_lit 281474976645118) (ec91635_4282_1_416 P)

theorem ec91635_4282_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_86 P) (ec91635_4282_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_112 ec91635_4282_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_381 P (ec91635_4282_1_326 P)

theorem ec91635_4282_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_222 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_178 ec91635_4282_1_222) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_178 ec91635_4282_1_222 Bool.false Bool.true (ec91635_4282_1_417 P)

theorem ec91635_4282_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_112 ec91635_4282_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_418 P (ec91635_4282_1_27 P (ec91635_4282_1_71 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec91635_4282_1_86 P) (ec91635_4282_1_56 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec91635_4282_1_50 P (ec91635_4282_1_71 P)) (ec91635_4282_1_86 P) (ec91635_4282_1_106 P) (ec91635_4282_1_28 P (ec91635_4282_1_71 P) (ec91635_4282_1_59 P) (ec91635_4282_1_89 P) (ec91635_4282_1_106 P) (ec91635_4282_1_30 P) (ec91635_4282_1_74 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec91635_4282_1_71 P) (ec91635_4282_1_59 P) ec91635_4282_1_23 (ec91635_4282_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec91635_4282_1_59 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec91635_4282_1_71 P) (ec91635_4282_1_18 P) (ec91635_4282_1_89 P) (ec91635_4282_1_59 P) (ec91635_4282_1_106 P) (ec91635_4282_1_74 P) (ec91635_4282_1_30 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec91635_4282_1_71 P) ec91635_4282_1_23 (ec91635_4282_1_59 P) (ec91635_4282_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec91635_4282_1_59 P))))) (ec91635_4282_1_22 P (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91635_4282_1_52 P) (ec91635_4282_1_53 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91635_4282_1_71 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91635_4282_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))))

theorem ec91635_4282_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_175 ec91635_4282_1_225) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_175 ec91635_4282_1_225 Bool.false Bool.false (ec91635_4282_1_420 P)

theorem ec91635_4282_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_46 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_33 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_158 ec91635_4282_1_179) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_46 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_33 P) ec91635_4282_1_39) ec91635_4282_1_158 ec91635_4282_1_179 (ec91635_4282_1_264 P (ec91635_4282_1_46 P) ec91635_4282_1_155 (nat_lit 65536) (ec91635_4282_1_254 P ec91635_4282_1_91 (ec91635_4282_1_46 P) (ec91635_4282_1_246 P) (ec91635_4282_1_272 P))) (ec91635_4282_1_410 P)

theorem ec91635_4282_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_158 ec91635_4282_1_179) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_422 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4282_1_33 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4282_1_33 P) (ec91635_4282_1_35 P).1))

theorem ec91635_4282_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_29 P) (ec91635_4282_1_85 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_131 ec91635_4282_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_328 P (ec91635_4282_1_391 P)

theorem ec91635_4282_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_131 ec91635_4282_1_190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_424 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec91635_4282_1_29 P) (ec91635_4282_1_82 P))

theorem ec91635_4282_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec91635_4282_1_80 (ec91635_4282_1_8 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_114 ec91635_4282_1_120) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_366 P (ec91635_4282_1_349 P)

theorem ec91635_4282_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_114 ec91635_4282_1_120) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_426 P (OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))

theorem ec91635_4282_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91635_4282_1_217) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_217 Bool.true (nat_lit 65535) (ec91635_4282_1_423 P)

theorem ec91635_4282_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_6 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_126 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_338 P (ec91635_4282_1_385 P)

theorem ec91635_4282_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_216 ec91635_4282_1_204) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_216 ec91635_4282_1_204 Bool.false Bool.false (ec91635_4282_1_425 P)

theorem ec91635_4282_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 79228162495817312044857688063)) ec91635_4282_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_171 Bool.false (nat_lit 79228162495817312044857688063) (ec91635_4282_1_427 P)

theorem ec91635_4282_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_210 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_218 ec91635_4282_1_210) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_218 ec91635_4282_1_210 Bool.true Bool.true (ec91635_4282_1_428 P)

theorem ec91635_4282_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_124 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_343 P (ec91635_4282_1_385 P)

theorem ec91635_4282_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4282_1_25 P) (ec91635_4282_1_8 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_118 ec91635_4282_1_100) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_356 P (ec91635_4282_1_371 P)

theorem ec91635_4282_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_118 ec91635_4282_1_100) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_434 P (ec91635_4282_1_10 P).2

theorem ec91635_4282_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_24 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_121 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_351 P (ec91635_4282_1_385 P)

theorem ec91635_4282_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 79228162495817312044857688063)) ec91635_4282_1_166) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_166 Bool.false (nat_lit 79228162495817312044857688063) (ec91635_4282_1_435 P)

theorem ec91635_4282_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4282_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec91635_4282_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_103 ec91635_4282_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_389 P (ec91635_4282_1_360 P)

theorem ec91635_4282_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_103 ec91635_4282_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_438 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91635_4282_1_80 ec91635_4282_1_23 Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec91635_4282_1_61 ec91635_4282_1_20 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))

theorem ec91635_4282_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_37 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_16 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_152 ec91635_4282_1_176) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_280 P (ec91635_4282_1_414 P)

theorem ec91635_4282_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_152 ec91635_4282_1_176) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_440 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4282_1_16 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4282_1_16 P) (ec91635_4282_1_15 P).1))

theorem ec91635_4282_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 79228162495817312044857688063)) ec91635_4282_1_164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_164 Bool.false (nat_lit 79228162495817312044857688063) (ec91635_4282_1_439 P)

theorem ec91635_4282_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 18446744069414518783)) ec91635_4282_1_214) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_214 Bool.true (nat_lit 18446744069414518783) (ec91635_4282_1_441 P)

theorem ec91635_4282_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_182 ec91635_4282_1_201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_404 P (ec91635_4282_1_318 P)

theorem ec91635_4282_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_165 ec91635_4282_1_224) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_165 ec91635_4282_1_224 Bool.false Bool.false (ec91635_4282_1_443 P)

theorem ec91635_4282_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_13 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_160 ec91635_4282_1_170) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_265 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_13 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4282_1_39) ec91635_4282_1_160 ec91635_4282_1_170 (ec91635_4282_1_264 P (ec91635_4282_1_13 P) ec91635_4282_1_159 (nat_lit 65536) (ec91635_4282_1_254 P ec91635_4282_1_92 (ec91635_4282_1_13 P) (ec91635_4282_1_248 P) (ec91635_4282_1_271 P))) (ec91635_4282_1_433 P)

theorem ec91635_4282_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_160 ec91635_4282_1_170) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_447 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4282_1_60 P)))

theorem ec91635_4282_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_197 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_212 ec91635_4282_1_197) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_212 ec91635_4282_1_197 Bool.true Bool.true (ec91635_4282_1_448 P)

theorem ec91635_4282_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_25 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_11 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_108 ec91635_4282_1_185) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_386 P (ec91635_4282_1_397 P)

theorem ec91635_4282_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_108 ec91635_4282_1_185) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_450 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4282_1_11 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4282_1_11 P) (ec91635_4282_1_10 P).1))

theorem ec91635_4282_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 1208925819333149903028223)) ec91635_4282_1_208) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_208 Bool.true (nat_lit 1208925819333149903028223) (ec91635_4282_1_451 P)

theorem ec91635_4282_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_6 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_142 ec91635_4282_1_172) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_306 P (ec91635_4282_1_429 P)

theorem ec91635_4282_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_142 ec91635_4282_1_172) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_453 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4282_1_6 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4282_1_6 P) (ec91635_4282_1_2 P).1))

theorem ec91635_4282_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_216 ec91635_4282_1_204) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_430 P (ec91635_4282_1_316 P)

theorem ec91635_4282_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 4294967294)) ec91635_4282_1_209) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_209 Bool.true (nat_lit 4294967294) (ec91635_4282_1_454 P)

theorem ec91635_4282_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_215 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_211 ec91635_4282_1_215) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_211 ec91635_4282_1_215 Bool.true Bool.true (ec91635_4282_1_456 P)

theorem ec91635_4282_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_40 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_24 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_135 ec91635_4282_1_168) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_324 P (ec91635_4282_1_436 P)

theorem ec91635_4282_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_135 ec91635_4282_1_168) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_458 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4282_1_24 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4282_1_24 P) (ec91635_4282_1_31 P)))

theorem ec91635_4282_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_203 ec91635_4282_1_169) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_323 P (ec91635_4282_1_437 P)

theorem ec91635_4282_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 281474976645118)) ec91635_4282_1_206) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_206 Bool.true (nat_lit 281474976645118) (ec91635_4282_1_459 P)

theorem ec91635_4282_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_234 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_207 ec91635_4282_1_234) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_207 ec91635_4282_1_234 Bool.true Bool.true (ec91635_4282_1_461 P)

theorem ec91635_4282_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_189 ec91635_4282_1_186) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_396 P (ec91635_4282_1_402 P)

theorem ec91635_4282_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_111 ec91635_4282_1_173) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_392 P (ec91635_4282_1_431 P)

theorem ec91635_4282_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_194 ec91635_4282_1_229) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_383 P (ec91635_4282_1_455 P)

theorem ec91635_4282_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_193 ec91635_4282_1_223) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_382 P (ec91635_4282_1_460 P)

theorem ec91635_4282_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_236 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_238 ec91635_4282_1_236) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_238 ec91635_4282_1_236 Bool.false Bool.false (ec91635_4282_1_468 P)

theorem ec91635_4282_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_175 ec91635_4282_1_225) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_421 P (ec91635_4282_1_445 P)

theorem ec91635_4282_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_218 ec91635_4282_1_210) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_432 P (ec91635_4282_1_452 P)

theorem ec91635_4282_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_230 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_235 ec91635_4282_1_230) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_235 ec91635_4282_1_230 Bool.true Bool.true (ec91635_4282_1_471 P)

theorem ec91635_4282_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_211 ec91635_4282_1_215) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_457 P (ec91635_4282_1_444 P)

theorem ec91635_4282_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_165 ec91635_4282_1_224) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_446 P (ec91635_4282_1_463 P)

theorem ec91635_4282_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_232 ec91635_4282_1_241) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_232 ec91635_4282_1_241 Bool.false Bool.false (ec91635_4282_1_475 P)

theorem ec91635_4282_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_212 ec91635_4282_1_197) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_449 P (ec91635_4282_1_464 P)

theorem ec91635_4282_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_231 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_228 ec91635_4282_1_231) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_228 ec91635_4282_1_231 Bool.true Bool.true (ec91635_4282_1_477 P)

theorem ec91635_4282_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_207 ec91635_4282_1_234) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_462 P (ec91635_4282_1_474 P)

theorem ec91635_4282_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_249 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_243 ec91635_4282_1_249) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_243 ec91635_4282_1_249 Bool.true Bool.true (ec91635_4282_1_479 P)

theorem ec91635_4282_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_238 ec91635_4282_1_236) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_469 P (ec91635_4282_1_470 P)

theorem ec91635_4282_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_268 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_252 ec91635_4282_1_268) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_252 ec91635_4282_1_268 Bool.false Bool.true (ec91635_4282_1_481 P)

theorem ec91635_4282_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_232 ec91635_4282_1_241) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_476 P (ec91635_4282_1_467 P)

theorem ec91635_4426_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y a b c : Real), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) y) c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec91635_4426_1_3 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) c) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec91635_4426_1_25 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

theorem ec91635_4426_1_41 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec91635_4426_1_60 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_37 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_37 P))) (ec91635_4426_1_37 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4426_1_37 P)

theorem ec91635_4426_1_63 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_37 P))) (ec91635_4426_1_37 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_60 P).2

theorem ec91635_4426_1_64 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec91635_4426_1_4 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec91635_4426_1_4 P)).1

theorem ec91635_4426_1_65 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_37 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_60 P).1

theorem ec91635_4426_1_75 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (b : Real), (@LE.le.{0} Real Real.instLE (ec91635_4426_1_56 P) b → False) → @LT.lt.{0} Real Real.instLT b (ec91635_4426_1_56 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91635_4426_1_56 P)

@[reducible] noncomputable def ec91635_4426_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_88

@[reducible] noncomputable def ec91635_4426_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_88

@[reducible] noncomputable def ec91635_4426_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_83

@[reducible] noncomputable def ec91635_4426_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_83

@[reducible] noncomputable def ec91635_4426_1_127 :
    Nat :=
  ec91635_4426_1_92 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_128 :
    Nat :=
  ec91635_4426_1_93 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_129 :
    Nat :=
  ec91635_4426_1_95 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_131 :
    Nat :=
  ec91635_4426_1_94 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_122

@[reducible] noncomputable def ec91635_4426_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_122

@[reducible] noncomputable def ec91635_4426_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_117

@[reducible] noncomputable def ec91635_4426_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_138

@[reducible] noncomputable def ec91635_4426_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_115

@[reducible] noncomputable def ec91635_4426_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_117

@[reducible] noncomputable def ec91635_4426_1_160 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_115

@[reducible] noncomputable def ec91635_4426_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_133

@[reducible] noncomputable def ec91635_4426_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_138

@[reducible] noncomputable def ec91635_4426_1_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_133

@[reducible] noncomputable def ec91635_4426_1_173 :
    Nat :=
  ec91635_4426_1_158 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_174 :
    Nat :=
  ec91635_4426_1_149 (nat_lit 1)

theorem ec91635_4426_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec91635_4426_1_138), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 s ec91635_4426_1_138 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec91635_4426_1_138

@[reducible] noncomputable def ec91635_4426_1_176 :
    Nat :=
  ec91635_4426_1_161 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_178 :
    Nat :=
  ec91635_4426_1_155 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_179 :
    Nat :=
  Nat.mul (nat_lit 70) ec91635_4426_1_129

@[reducible] noncomputable def ec91635_4426_1_181 :
    Nat :=
  ec91635_4426_1_145 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_185 :
    Nat :=
  ec91635_4426_1_154 (nat_lit 1)

theorem ec91635_4426_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec91635_4426_1_138) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec91635_4426_1_138

@[reducible] noncomputable def ec91635_4426_1_187 :
    Nat :=
  ec91635_4426_1_94 ec91635_4426_1_47

theorem ec91635_4426_1_188 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec91635_4426_1_138) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec91635_4426_1_138

@[reducible] noncomputable def ec91635_4426_1_190 :
    Nat :=
  ec91635_4426_1_160 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_192 :
    Nat :=
  ec91635_4426_1_165 (nat_lit 1)

theorem ec91635_4426_1_193 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec91635_4426_1_138) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec91635_4426_1_138

theorem ec91635_4426_1_195 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec91635_4426_1_138) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec91635_4426_1_138 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec91635_4426_1_138

@[reducible] noncomputable def ec91635_4426_1_198 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec91635_4426_1_128

@[reducible] noncomputable def ec91635_4426_1_199 :
    Nat :=
  ec91635_4426_1_92 ec91635_4426_1_28

@[reducible] noncomputable def ec91635_4426_1_200 :
    Nat :=
  ec91635_4426_1_147 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_201 :
    Nat :=
  ec91635_4426_1_95 ec91635_4426_1_47

@[reducible] noncomputable def ec91635_4426_1_202 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4426_1_127

@[reducible] noncomputable def ec91635_4426_1_203 :
    Nat :=
  ec91635_4426_1_167 (nat_lit 1)

theorem ec91635_4426_1_205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec91635_4426_1_97 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec91635_4426_1_97) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) c) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_196

@[reducible] noncomputable def ec91635_4426_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_182

@[reducible] noncomputable def ec91635_4426_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_184

@[reducible] noncomputable def ec91635_4426_1_212 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_196

@[reducible] noncomputable def ec91635_4426_1_213 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_182

@[reducible] noncomputable def ec91635_4426_1_214 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_184

@[reducible] noncomputable def ec91635_4426_1_216 :
    Nat :=
  ec91635_4426_1_214 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_217 :
    Nat :=
  Nat.mul (nat_lit 5865) ec91635_4426_1_192

@[reducible] noncomputable def ec91635_4426_1_220 :
    Nat :=
  ec91635_4426_1_207 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_221 :
    Nat :=
  Nat.mul (nat_lit 69) ec91635_4426_1_181

@[reducible] noncomputable def ec91635_4426_1_222 :
    Nat :=
  ec91635_4426_1_147 ec91635_4426_1_36

@[reducible] noncomputable def ec91635_4426_1_223 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_4426_1_187

@[reducible] noncomputable def ec91635_4426_1_224 :
    Nat :=
  ec91635_4426_1_213 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_226 :
    Nat :=
  ec91635_4426_1_145 ec91635_4426_1_36

@[reducible] noncomputable def ec91635_4426_1_228 :
    Nat :=
  ec91635_4426_1_209 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_229 :
    Nat :=
  ec91635_4426_1_165 ec91635_4426_1_12

@[reducible] noncomputable def ec91635_4426_1_231 :
    Nat :=
  ec91635_4426_1_212 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_232 :
    Nat :=
  ec91635_4426_1_155 ec91635_4426_1_22

@[reducible] noncomputable def ec91635_4426_1_236 :
    Nat :=
  Nat.mul (nat_lit 69) ec91635_4426_1_178

@[reducible] noncomputable def ec91635_4426_1_237 :
    Nat :=
  Nat.mul (nat_lit 5865) ec91635_4426_1_185

@[reducible] noncomputable def ec91635_4426_1_238 :
    Nat :=
  ec91635_4426_1_167 ec91635_4426_1_42

@[reducible] noncomputable def ec91635_4426_1_239 :
    Nat :=
  Nat.mul (nat_lit 5865) ec91635_4426_1_173

@[reducible] noncomputable def ec91635_4426_1_240 :
    Nat :=
  ec91635_4426_1_154 ec91635_4426_1_12

@[reducible] noncomputable def ec91635_4426_1_241 :
    Nat :=
  ec91635_4426_1_160 ec91635_4426_1_22

@[reducible] noncomputable def ec91635_4426_1_242 :
    Nat :=
  ec91635_4426_1_208 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_245 :
    Nat :=
  ec91635_4426_1_158 ec91635_4426_1_16

@[reducible] noncomputable def ec91635_4426_1_250 :
    Nat :=
  ec91635_4426_1_149 ec91635_4426_1_16

@[reducible] noncomputable def ec91635_4426_1_252 :
    Nat :=
  ec91635_4426_1_161 ec91635_4426_1_42

@[reducible] noncomputable def ec91635_4426_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec91635_4426_1_202

@[reducible] noncomputable def ec91635_4426_1_262 :
    Nat :=
  ec91635_4426_1_167 ec91635_4426_1_82

@[reducible] noncomputable def ec91635_4426_1_263 :
    Nat :=
  Nat.mul (nat_lit 20493) ec91635_4426_1_252

@[reducible] noncomputable def ec91635_4426_1_264 :
    Nat :=
  ec91635_4426_1_155 ec91635_4426_1_85

@[reducible] noncomputable def ec91635_4426_1_265 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4426_1_220

@[reducible] noncomputable def ec91635_4426_1_268 :
    Nat :=
  ec91635_4426_1_214 ec91635_4426_1_11

@[reducible] noncomputable def ec91635_4426_1_269 :
    Nat :=
  ec91635_4426_1_158 ec91635_4426_1_78

@[reducible] noncomputable def ec91635_4426_1_270 :
    Nat :=
  Nat.mul (nat_lit 7) ec91635_4426_1_228

@[reducible] noncomputable def ec91635_4426_1_271 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_241

@[reducible] noncomputable def ec91635_4426_1_272 :
    Nat :=
  ec91635_4426_1_154 ec91635_4426_1_87

@[reducible] noncomputable def ec91635_4426_1_273 :
    Nat :=
  ec91635_4426_1_147 ec91635_4426_1_74

@[reducible] noncomputable def ec91635_4426_1_275 :
    Nat :=
  ec91635_4426_1_213 ec91635_4426_1_32

@[reducible] noncomputable def ec91635_4426_1_276 :
    Nat :=
  ec91635_4426_1_208 ec91635_4426_1_32

@[reducible] noncomputable def ec91635_4426_1_277 :
    Nat :=
  ec91635_4426_1_149 ec91635_4426_1_78

@[reducible] noncomputable def ec91635_4426_1_278 :
    Nat :=
  ec91635_4426_1_207 ec91635_4426_1_39

@[reducible] noncomputable def ec91635_4426_1_279 :
    Nat :=
  ec91635_4426_1_161 ec91635_4426_1_82

@[reducible] noncomputable def ec91635_4426_1_280 :
    Nat :=
  Nat.mul (nat_lit 146625) ec91635_4426_1_231

@[reducible] noncomputable def ec91635_4426_1_281 :
    Nat :=
  ec91635_4426_1_209 ec91635_4426_1_11

@[reducible] noncomputable def ec91635_4426_1_282 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec91635_4426_1_216

@[reducible] noncomputable def ec91635_4426_1_283 :
    Nat :=
  Nat.mul (nat_lit 7) ec91635_4426_1_220

@[reducible] noncomputable def ec91635_4426_1_284 :
    Nat :=
  ec91635_4426_1_212 ec91635_4426_1_39

@[reducible] noncomputable def ec91635_4426_1_285 :
    Nat :=
  ec91635_4426_1_145 ec91635_4426_1_74

@[reducible] noncomputable def ec91635_4426_1_287 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_4426_1_222

@[reducible] noncomputable def ec91635_4426_1_288 :
    Nat :=
  ec91635_4426_1_165 ec91635_4426_1_87

@[reducible] noncomputable def ec91635_4426_1_290 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4426_1_228

@[reducible] noncomputable def ec91635_4426_1_291 :
    Nat :=
  Nat.mul (nat_lit 1280) ec91635_4426_1_224

@[reducible] noncomputable def ec91635_4426_1_292 :
    Nat :=
  ec91635_4426_1_160 ec91635_4426_1_85

@[reducible] noncomputable def ec91635_4426_1_293 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_229

theorem ec91635_4426_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_37 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91635_4426_1_37 P) ec91635_4426_1_76)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91635_4426_1_37 P) ec91635_4426_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91635_4426_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_37 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_37 P) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_37 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91635_4426_1_37 P) ec91635_4426_1_76) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91635_4426_1_37 P) ec91635_4426_1_76 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec91635_4426_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91635_4426_1_37 P) ec91635_4426_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91635_4426_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_37 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_294 P).2.1

@[reducible] noncomputable def ec91635_4426_1_298 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_4426_1_279

@[reducible] noncomputable def ec91635_4426_1_299 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_277

@[reducible] noncomputable def ec91635_4426_1_301 :
    Nat :=
  ec91635_4426_1_209 ec91635_4426_1_66

@[reducible] noncomputable def ec91635_4426_1_302 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_272

@[reducible] noncomputable def ec91635_4426_1_303 :
    Nat :=
  Nat.mul (nat_lit 20493) ec91635_4426_1_276

@[reducible] noncomputable def ec91635_4426_1_304 :
    Nat :=
  ec91635_4426_1_208 ec91635_4426_1_70

@[reducible] noncomputable def ec91635_4426_1_307 :
    Nat :=
  ec91635_4426_1_213 ec91635_4426_1_70

@[reducible] noncomputable def ec91635_4426_1_308 :
    Nat :=
  Nat.mul (nat_lit 200) ec91635_4426_1_269

@[reducible] noncomputable def ec91635_4426_1_309 :
    Nat :=
  Nat.mul (nat_lit 69) ec91635_4426_1_276

@[reducible] noncomputable def ec91635_4426_1_310 :
    Nat :=
  Nat.mul (nat_lit 594) ec91635_4426_1_264

@[reducible] noncomputable def ec91635_4426_1_312 :
    Nat :=
  Nat.mul (nat_lit 12800) ec91635_4426_1_262

@[reducible] noncomputable def ec91635_4426_1_313 :
    Nat :=
  ec91635_4426_1_207 ec91635_4426_1_86

@[reducible] noncomputable def ec91635_4426_1_315 :
    Nat :=
  Nat.add ec91635_4426_1_284 (nat_lit 0)

@[reducible] noncomputable def ec91635_4426_1_316 :
    Nat :=
  Nat.add ec91635_4426_1_268 (nat_lit 0)

@[reducible] noncomputable def ec91635_4426_1_317 :
    Nat :=
  ec91635_4426_1_212 ec91635_4426_1_86

@[reducible] noncomputable def ec91635_4426_1_319 :
    Nat :=
  ec91635_4426_1_214 ec91635_4426_1_66

@[reducible] noncomputable def ec91635_4426_1_320 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_4426_1_292

@[reducible] noncomputable def ec91635_4426_1_322 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_311

@[reducible] noncomputable def ec91635_4426_1_323 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99999999551)) ec91635_4426_1_290

@[reducible] noncomputable def ec91635_4426_1_324 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_311

@[reducible] noncomputable def ec91635_4426_1_325 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1451913)) ec91635_4426_1_265

@[reducible] noncomputable def ec91635_4426_1_327 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_4426_1_317

@[reducible] noncomputable def ec91635_4426_1_328 :
    Nat :=
  ec91635_4426_1_322 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_329 :
    Nat :=
  ec91635_4426_1_209 ec91635_4426_1_132

@[reducible] noncomputable def ec91635_4426_1_330 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_4426_1_319

@[reducible] noncomputable def ec91635_4426_1_332 :
    Nat :=
  ec91635_4426_1_213 ec91635_4426_1_135

@[reducible] noncomputable def ec91635_4426_1_333 :
    Nat :=
  ec91635_4426_1_207 ec91635_4426_1_114

@[reducible] noncomputable def ec91635_4426_1_335 :
    Nat :=
  Nat.mul (nat_lit 64) ec91635_4426_1_301

@[reducible] noncomputable def ec91635_4426_1_336 :
    Nat :=
  ec91635_4426_1_208 ec91635_4426_1_135

@[reducible] noncomputable def ec91635_4426_1_337 :
    Nat :=
  Nat.mul (nat_lit 64) ec91635_4426_1_313

@[reducible] noncomputable def ec91635_4426_1_338 :
    Nat :=
  ec91635_4426_1_324 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_340 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 319)) ec91635_4426_1_315

@[reducible] noncomputable def ec91635_4426_1_341 :
    Nat :=
  ec91635_4426_1_14 ec91635_4426_1_316

@[reducible] noncomputable def ec91635_4426_1_342 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4426_1_338

@[reducible] noncomputable def ec91635_4426_1_343 :
    Nat :=
  Nat.add ec91635_4426_1_198 ec91635_4426_1_199

@[reducible] noncomputable def ec91635_4426_1_346 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_4426_1_336

@[reducible] noncomputable def ec91635_4426_1_349 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_4426_1_332

@[reducible] noncomputable def ec91635_4426_1_350 :
    Nat :=
  ec91635_4426_1_322 ec91635_4426_1_31

@[reducible] noncomputable def ec91635_4426_1_351 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91635_4426_1_338

@[reducible] noncomputable def ec91635_4426_1_352 :
    Nat :=
  ec91635_4426_1_324 ec91635_4426_1_31

@[reducible] noncomputable def ec91635_4426_1_354 :
    Nat :=
  Nat.mul (nat_lit 32) ec91635_4426_1_333

@[reducible] noncomputable def ec91635_4426_1_355 :
    Nat :=
  Nat.mul (nat_lit 70) ec91635_4426_1_338

@[reducible] noncomputable def ec91635_4426_1_357 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec91635_4426_1_328

@[reducible] noncomputable def ec91635_4426_1_362 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_353

@[reducible] noncomputable def ec91635_4426_1_363 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_353

@[reducible] noncomputable def ec91635_4426_1_367 :
    Nat :=
  ec91635_4426_1_322 ec91635_4426_1_72

@[reducible] noncomputable def ec91635_4426_1_368 :
    Nat :=
  ec91635_4426_1_363 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_372 :
    Nat :=
  ec91635_4426_1_324 ec91635_4426_1_72

@[reducible] noncomputable def ec91635_4426_1_373 :
    Nat :=
  ec91635_4426_1_362 (nat_lit 1)

theorem ec91635_4426_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (b : Real), (@LE.le.{0} Real Real.instLE (ec91635_4426_1_364 P) b → False) → @LT.lt.{0} Real Real.instLT b (ec91635_4426_1_364 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91635_4426_1_364 P)

@[reducible] noncomputable def ec91635_4426_1_377 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_4426_1_350

@[reducible] noncomputable def ec91635_4426_1_378 :
    Nat :=
  Nat.mul (nat_lit 8) ec91635_4426_1_352

@[reducible] noncomputable def ec91635_4426_1_379 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2041749343493119)) ec91635_4426_1_342

@[reducible] noncomputable def ec91635_4426_1_385 :
    Nat :=
  ec91635_4426_1_362 ec91635_4426_1_45

@[reducible] noncomputable def ec91635_4426_1_386 :
    Nat :=
  ec91635_4426_1_324 ec91635_4426_1_134

@[reducible] noncomputable def ec91635_4426_1_394 :
    Nat :=
  ec91635_4426_1_322 ec91635_4426_1_134

@[reducible] noncomputable def ec91635_4426_1_396 :
    Nat :=
  ec91635_4426_1_363 ec91635_4426_1_45

@[reducible] noncomputable def ec91635_4426_1_401 :
    Nat :=
  ec91635_4426_1_324 ec91635_4426_1_183

@[reducible] noncomputable def ec91635_4426_1_402 :
    Nat :=
  Nat.add ec91635_4426_1_226 ec91635_4426_1_273

@[reducible] noncomputable def ec91635_4426_1_403 :
    Nat :=
  Nat.add ec91635_4426_1_221 ec91635_4426_1_287

@[reducible] noncomputable def ec91635_4426_1_404 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4426_1_396

@[reducible] noncomputable def ec91635_4426_1_405 :
    Nat :=
  ec91635_4426_1_362 ec91635_4426_1_67

@[reducible] noncomputable def ec91635_4426_1_406 :
    Nat :=
  Nat.add ec91635_4426_1_298 ec91635_4426_1_203

@[reducible] noncomputable def ec91635_4426_1_408 :
    Nat :=
  ec91635_4426_1_322 ec91635_4426_1_183

@[reducible] noncomputable def ec91635_4426_1_410 :
    Nat :=
  ec91635_4426_1_363 ec91635_4426_1_67

@[reducible] noncomputable def ec91635_4426_1_411 :
    Nat :=
  Nat.mul (nat_lit 69) ec91635_4426_1_385

@[reducible] noncomputable def ec91635_4426_1_413 :
    Nat :=
  Nat.add ec91635_4426_1_288 ec91635_4426_1_240

@[reducible] noncomputable def ec91635_4426_1_414 :
    Nat :=
  ec91635_4426_1_324 ec91635_4426_1_218

@[reducible] noncomputable def ec91635_4426_1_417 :
    Nat :=
  Nat.add ec91635_4426_1_239 ec91635_4426_1_299

@[reducible] noncomputable def ec91635_4426_1_418 :
    Nat :=
  Nat.add ec91635_4426_1_308 ec91635_4426_1_250

@[reducible] noncomputable def ec91635_4426_1_419 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_4426_1_410

@[reducible] noncomputable def ec91635_4426_1_420 :
    Nat :=
  Nat.add ec91635_4426_1_236 ec91635_4426_1_320

@[reducible] noncomputable def ec91635_4426_1_421 :
    Nat :=
  Nat.mul (nat_lit 594) ec91635_4426_1_405

@[reducible] noncomputable def ec91635_4426_1_422 :
    Nat :=
  Nat.add ec91635_4426_1_217 ec91635_4426_1_302

@[reducible] noncomputable def ec91635_4426_1_423 :
    Nat :=
  ec91635_4426_1_363 ec91635_4426_1_130

@[reducible] noncomputable def ec91635_4426_1_424 :
    Nat :=
  ec91635_4426_1_322 ec91635_4426_1_218

@[reducible] noncomputable def ec91635_4426_1_425 :
    Nat :=
  Nat.mul (nat_lit 8) ec91635_4426_1_410

@[reducible] noncomputable def ec91635_4426_1_427 :
    Nat :=
  ec91635_4426_1_362 ec91635_4426_1_130

@[reducible] noncomputable def ec91635_4426_1_428 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29143046)) ec91635_4426_1_404

@[reducible] noncomputable def ec91635_4426_1_429 :
    Nat :=
  ec91635_4426_1_24 ec91635_4426_1_413

@[reducible] noncomputable def ec91635_4426_1_430 :
    Nat :=
  ec91635_4426_1_33 ec91635_4426_1_406

theorem ec91635_4426_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_105 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_364 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_105 P) → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_364 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_4426_1_105 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_364 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_4426_1_105 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_364 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_105 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_364 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_105 P) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_364 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_4426_1_105 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_364 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_4426_1_105 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_364 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_105 P) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_105 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_364 P) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_364 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_364 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_364 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)

@[reducible] noncomputable def ec91635_4426_1_432 :
    Nat :=
  ec91635_4426_1_8 ec91635_4426_1_402

@[reducible] noncomputable def ec91635_4426_1_433 :
    Nat :=
  Nat.add ec91635_4426_1_303 ec91635_4426_1_291

@[reducible] noncomputable def ec91635_4426_1_435 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_424

@[reducible] noncomputable def ec91635_4426_1_436 :
    Nat :=
  Nat.add ec91635_4426_1_310 ec91635_4426_1_271

@[reducible] noncomputable def ec91635_4426_1_437 :
    Nat :=
  ec91635_4426_1_324 ec91635_4426_1_267

@[reducible] noncomputable def ec91635_4426_1_439 :
    Nat :=
  Nat.add ec91635_4426_1_263 ec91635_4426_1_312

@[reducible] noncomputable def ec91635_4426_1_442 :
    Nat :=
  Nat.mul (nat_lit 200) ec91635_4426_1_414

@[reducible] noncomputable def ec91635_4426_1_443 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_423

@[reducible] noncomputable def ec91635_4426_1_444 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_4426_1_427

@[reducible] noncomputable def ec91635_4426_1_445 :
    Nat :=
  ec91635_4426_1_363 ec91635_4426_1_191

@[reducible] noncomputable def ec91635_4426_1_447 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec91635_4426_1_420

@[reducible] noncomputable def ec91635_4426_1_448 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec91635_4426_1_417

@[reducible] noncomputable def ec91635_4426_1_449 :
    Nat :=
  ec91635_4426_1_24 ec91635_4426_1_418

theorem ec91635_4426_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_105 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_364 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_105 P) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_364 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_4426_1_105 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_364 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_4426_1_105 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_364 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_105 P) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_105 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_364 P) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_364 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_364 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_105 P) (ec91635_4426_1_364 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_364 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_431 P).2.2.2.2

@[reducible] noncomputable def ec91635_4426_1_451 :
    Nat :=
  Nat.add ec91635_4426_1_282 ec91635_4426_1_329

@[reducible] noncomputable def ec91635_4426_1_454 :
    Nat :=
  Nat.add ec91635_4426_1_346 ec91635_4426_1_242

@[reducible] noncomputable def ec91635_4426_1_456 :
    Nat :=
  ec91635_4426_1_363 ec91635_4426_1_233

@[reducible] noncomputable def ec91635_4426_1_457 :
    Nat :=
  Nat.add ec91635_4426_1_327 ec91635_4426_1_283

@[reducible] noncomputable def ec91635_4426_1_459 :
    Nat :=
  Nat.add ec91635_4426_1_330 ec91635_4426_1_270

@[reducible] noncomputable def ec91635_4426_1_461 :
    Nat :=
  ec91635_4426_1_362 ec91635_4426_1_233

@[reducible] noncomputable def ec91635_4426_1_463 :
    Nat :=
  ec91635_4426_1_14 ec91635_4426_1_439

@[reducible] noncomputable def ec91635_4426_1_464 :
    Nat :=
  ec91635_4426_1_8 ec91635_4426_1_433

@[reducible] noncomputable def ec91635_4426_1_466 :
    Nat :=
  ec91635_4426_1_8 ec91635_4426_1_436

@[reducible] noncomputable def ec91635_4426_1_467 :
    Nat :=
  Nat.mul (nat_lit 200) ec91635_4426_1_461

@[reducible] noncomputable def ec91635_4426_1_472 :
    Nat :=
  ec91635_4426_1_362 ec91635_4426_1_266

@[reducible] noncomputable def ec91635_4426_1_473 :
    Nat :=
  Nat.add ec91635_4426_1_280 ec91635_4426_1_354

@[reducible] noncomputable def ec91635_4426_1_474 :
    Nat :=
  ec91635_4426_1_363 ec91635_4426_1_266

@[reducible] noncomputable def ec91635_4426_1_475 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec91635_4426_1_459

@[reducible] noncomputable def ec91635_4426_1_476 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec91635_4426_1_457

@[reducible] noncomputable def ec91635_4426_1_477 :
    Nat :=
  ec91635_4426_1_14 ec91635_4426_1_451

@[reducible] noncomputable def ec91635_4426_1_480 :
    Nat :=
  ec91635_4426_1_363 ec91635_4426_1_318

@[reducible] noncomputable def ec91635_4426_1_484 :
    Nat :=
  ec91635_4426_1_362 ec91635_4426_1_318

@[reducible] noncomputable def ec91635_4426_1_485 :
    Nat :=
  Nat.add ec91635_4426_1_309 ec91635_4426_1_349

@[reducible] noncomputable def ec91635_4426_1_488 :
    Nat :=
  ec91635_4426_1_14 ec91635_4426_1_473

@[reducible] noncomputable def ec91635_4426_1_490 :
    Nat :=
  ec91635_4426_1_363 ec91635_4426_1_339

@[reducible] noncomputable def ec91635_4426_1_492 :
    Nat :=
  ec91635_4426_1_362 ec91635_4426_1_339

@[reducible] noncomputable def ec91635_4426_1_501 :
    Nat :=
  ec91635_4426_1_33 ec91635_4426_1_485

@[reducible] noncomputable def ec91635_4426_1_505 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_4426_1_492

theorem ec91635_4426_1_507 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455

theorem ec91635_4426_1_509 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455

theorem ec91635_4426_1_510 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455

theorem ec91635_4426_1_512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455 ec91635_4426_1_133 ec91635_4426_1_455 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455

theorem ec91635_4426_1_513 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_511 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91635_4426_1_511

@[reducible] noncomputable def ec91635_4426_1_514 :
    Nat :=
  Nat.add ec91635_4426_1_357 ec91635_4426_1_372

theorem ec91635_4426_1_515 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_511 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_511 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91635_4426_1_511

@[reducible] noncomputable def ec91635_4426_1_517 :
    Nat :=
  Nat.add ec91635_4426_1_377 ec91635_4426_1_355

theorem ec91635_4426_1_519 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91635_4426_1_511

theorem ec91635_4426_1_524 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498 ec91635_4426_1_83 ec91635_4426_1_498 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498

theorem ec91635_4426_1_525 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498

@[reducible] noncomputable def ec91635_4426_1_526 :
    Nat :=
  ec91635_4426_1_0 ec91635_4426_1_514

theorem ec91635_4426_1_529 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498

@[reducible] noncomputable def ec91635_4426_1_530 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec91635_4426_1_517

theorem ec91635_4426_1_534 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_528 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91635_4426_1_528

@[reducible] noncomputable def ec91635_4426_1_535 :
    Nat :=
  Nat.add ec91635_4426_1_401 ec91635_4426_1_351

theorem ec91635_4426_1_536 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91635_4426_1_528

@[reducible] noncomputable def ec91635_4426_1_538 :
    Nat :=
  Nat.add ec91635_4426_1_454 ec91635_4426_1_307

@[reducible] noncomputable def ec91635_4426_1_540 :
    Nat :=
  Nat.add ec91635_4426_1_367 ec91635_4426_1_401

@[reducible] noncomputable def ec91635_4426_1_555 :
    Nat :=
  ec91635_4426_1_0 ec91635_4426_1_540

@[reducible] noncomputable def ec91635_4426_1_556 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec91635_4426_1_538

@[reducible] noncomputable def ec91635_4426_1_560 :
    Nat :=
  Nat.add ec91635_4426_1_444 ec91635_4426_1_368

@[reducible] noncomputable def ec91635_4426_1_566 :
    Nat :=
  Nat.add ec91635_4426_1_477 ec91635_4426_1_323

@[reducible] noncomputable def ec91635_4426_1_575 :
    Nat :=
  Nat.add ec91635_4426_1_340 ec91635_4426_1_476

@[reducible] noncomputable def ec91635_4426_1_578 :
    Nat :=
  Nat.add ec91635_4426_1_411 ec91635_4426_1_419

@[reducible] noncomputable def ec91635_4426_1_579 :
    Nat :=
  Nat.add ec91635_4426_1_488 ec91635_4426_1_325

@[reducible] noncomputable def ec91635_4426_1_580 :
    Nat :=
  Nat.add ec91635_4426_1_394 ec91635_4426_1_442

@[reducible] noncomputable def ec91635_4426_1_583 :
    Nat :=
  Nat.add ec91635_4426_1_341 ec91635_4426_1_475

@[reducible] noncomputable def ec91635_4426_1_589 :
    Nat :=
  ec91635_4426_1_18 ec91635_4426_1_560

theorem ec91635_4426_1_594 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_182 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527

@[reducible] noncomputable def ec91635_4426_1_596 :
    Nat :=
  Nat.add ec91635_4426_1_408 ec91635_4426_1_437

theorem ec91635_4426_1_599 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_182 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527

theorem ec91635_4426_1_602 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 ec91635_4426_1_182 ec91635_4426_1_527 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527

theorem ec91635_4426_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527

@[reducible] noncomputable def ec91635_4426_1_608 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 422362)) ec91635_4426_1_578

theorem ec91635_4426_1_609 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_593 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_593 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91635_4426_1_593

theorem ec91635_4426_1_610 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_593 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_593 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_593 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91635_4426_1_593

@[reducible] noncomputable def ec91635_4426_1_611 :
    Nat :=
  Nat.add ec91635_4426_1_422 ec91635_4426_1_429

@[reducible] noncomputable def ec91635_4426_1_612 :
    Nat :=
  ec91635_4426_1_20 ec91635_4426_1_580

theorem ec91635_4426_1_613 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_593 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_593 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_593 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91635_4426_1_593

theorem ec91635_4426_1_614 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_593 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_593 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91635_4426_1_593

theorem ec91635_4426_1_615 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_593 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_593 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91635_4426_1_593

@[reducible] noncomputable def ec91635_4426_1_616 :
    Nat :=
  Nat.add ec91635_4426_1_421 ec91635_4426_1_443

theorem ec91635_4426_1_617 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545

theorem ec91635_4426_1_618 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545

theorem ec91635_4426_1_622 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546

theorem ec91635_4426_1_624 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546

theorem ec91635_4426_1_625 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546 ec91635_4426_1_122 ec91635_4426_1_546 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546

theorem ec91635_4426_1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545

theorem ec91635_4426_1_635 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546

theorem ec91635_4426_1_638 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545 ec91635_4426_1_115 ec91635_4426_1_545 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545

theorem ec91635_4426_1_639 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91635_4426_1_630

@[reducible] noncomputable def ec91635_4426_1_640 :
    Nat :=
  ec91635_4426_1_20 ec91635_4426_1_596

theorem ec91635_4426_1_642 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_630 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_630 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91635_4426_1_630

theorem ec91635_4426_1_643 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_634 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91635_4426_1_634

theorem ec91635_4426_1_644 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91635_4426_1_634

theorem ec91635_4426_1_645 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_630 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91635_4426_1_630

theorem ec91635_4426_1_647 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571

theorem ec91635_4426_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P) ec91635_4426_1_117 (ec91635_4426_1_559 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P)

theorem ec91635_4426_1_653 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571

theorem ec91635_4426_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_117 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P)

theorem ec91635_4426_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_117 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P)

theorem ec91635_4426_1_662 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571 ec91635_4426_1_88 ec91635_4426_1_571 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571

theorem ec91635_4426_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P)

theorem ec91635_4426_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_652 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_652 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_652 P)

theorem ec91635_4426_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_652 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_652 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_652 P)

theorem ec91635_4426_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_652 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_652 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_652 P)

@[reducible] noncomputable def ec91635_4426_1_674 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49749)) ec91635_4426_1_616

@[reducible] noncomputable def ec91635_4426_1_675 :
    Nat :=
  Nat.add ec91635_4426_1_505 ec91635_4426_1_373

@[reducible] noncomputable def ec91635_4426_1_692 :
    Nat :=
  Nat.add ec91635_4426_1_405 ec91635_4426_1_490

@[reducible] noncomputable def ec91635_4426_1_696 :
    Nat :=
  Nat.add ec91635_4426_1_467 ec91635_4426_1_445

theorem ec91635_4426_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_690 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec91635_4426_1_690 P)

theorem ec91635_4426_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_693 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_693 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec91635_4426_1_693 P)

@[reducible] noncomputable def ec91635_4426_1_706 :
    Nat :=
  Nat.add ec91635_4426_1_472 ec91635_4426_1_456

@[reducible] noncomputable def ec91635_4426_1_717 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12735999)) ec91635_4426_1_692

@[reducible] noncomputable def ec91635_4426_1_719 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6399)) ec91635_4426_1_696

@[reducible] noncomputable def ec91635_4426_1_729 :
    Nat :=
  Nat.add ec91635_4426_1_379 ec91635_4426_1_530

@[reducible] noncomputable def ec91635_4426_1_730 :
    Nat :=
  ec91635_4426_1_18 ec91635_4426_1_706

@[reducible] noncomputable def ec91635_4426_1_732 :
    Nat :=
  Nat.add ec91635_4426_1_484 ec91635_4426_1_474

@[reducible] noncomputable def ec91635_4426_1_749 :
    Nat :=
  ec91635_4426_1_18 ec91635_4426_1_732

theorem ec91635_4426_1_757 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716 ec91635_4426_1_138 ec91635_4426_1_716 :=
  ec91635_4426_1_175 ec91635_4426_1_716

theorem ec91635_4426_1_758 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_138 d) :=
  ec91635_4426_1_188 ec91635_4426_1_716

theorem ec91635_4426_1_759 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716 d t :=
  ec91635_4426_1_193 ec91635_4426_1_716

theorem ec91635_4426_1_760 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_138 d) :=
  ec91635_4426_1_186 ec91635_4426_1_716

theorem ec91635_4426_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_138 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_186 (ec91635_4426_1_718 P)

theorem ec91635_4426_1_767 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_593 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_97) ec91635_4426_1_276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_593 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91635_4426_1_97)) (Nat.mul n ec91635_4426_1_276) :=
  ec91635_4426_1_614 ec91635_4426_1_97 ec91635_4426_1_276

@[reducible] noncomputable def ec91635_4426_1_769 :
    Nat :=
  Nat.add ec91635_4426_1_435 ec91635_4426_1_535

theorem ec91635_4426_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_138 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_188 (ec91635_4426_1_718 P)

theorem ec91635_4426_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P) ec91635_4426_1_138 (ec91635_4426_1_718 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_175 (ec91635_4426_1_718 P)

theorem ec91635_4426_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_193 (ec91635_4426_1_718 P)

theorem ec91635_4426_1_779 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_762 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91635_4426_1_762

theorem ec91635_4426_1_781 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91635_4426_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91635_4426_1_762

theorem ec91635_4426_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_764 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_764 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_764 P)

theorem ec91635_4426_1_787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_764 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_764 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_764 P)

theorem ec91635_4426_1_796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P)

theorem ec91635_4426_1_797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_184 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P)

theorem ec91635_4426_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) ec91635_4426_1_184 (ec91635_4426_1_725 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P)

@[reducible] noncomputable def ec91635_4426_1_800 :
    Nat :=
  ec91635_4426_1_35 ec91635_4426_1_769

theorem ec91635_4426_1_801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_184 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P)

theorem ec91635_4426_1_805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_798 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_798 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_798 P)

theorem ec91635_4426_1_806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_798 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_798 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_798 P)

theorem ec91635_4426_1_809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_798 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_798 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_798 P)

theorem ec91635_4426_1_811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_798 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_798 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_798 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_798 P)

theorem ec91635_4426_1_812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_798 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_798 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_798 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_798 P)

theorem ec91635_4426_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_798 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_798 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_798 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4426_1_798 P)

@[reducible] noncomputable def ec91635_4426_1_821 :
    Nat :=
  Nat.add ec91635_4426_1_464 ec91635_4426_1_556

@[reducible] noncomputable def ec91635_4426_1_852 :
    Nat :=
  Nat.add ec91635_4426_1_674 ec91635_4426_1_428

theorem ec91635_4426_1_876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5949480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5949480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P)

theorem ec91635_4426_1_877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5949480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5949480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_196 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P)

theorem ec91635_4426_1_879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) ec91635_4426_1_196 (ec91635_4426_1_826 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P)

theorem ec91635_4426_1_880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5949480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5949480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_196 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P)

theorem ec91635_4426_1_882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_878 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_878 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_878 P)

theorem ec91635_4426_1_884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_878 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_878 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_878 P)

theorem ec91635_4426_1_885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_878 P)

theorem ec91635_4426_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_878 P)

theorem ec91635_4426_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_878 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_878 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_878 P)

@[reducible] noncomputable def ec91635_4426_1_893 :
    Nat :=
  Nat.add ec91635_4426_1_675 ec91635_4426_1_480

@[reducible] noncomputable def ec91635_4426_1_900 :
    Nat :=
  ec91635_4426_1_18 ec91635_4426_1_893

@[reducible] noncomputable def ec91635_4426_1_907 :
    Nat :=
  Nat.add ec91635_4426_1_526 ec91635_4426_1_640

theorem ec91635_4426_1_915 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455 ec91635_4426_1_82 ec91635_4426_1_365 :=
  ec91635_4426_1_510 ec91635_4426_1_82 ec91635_4426_1_59 ec91635_4426_1_365 ec91635_4426_1_512

@[reducible] noncomputable def ec91635_4426_1_930 :
    Nat :=
  Nat.add ec91635_4426_1_555 ec91635_4426_1_729

@[reducible] noncomputable def ec91635_4426_1_938 :
    Nat :=
  Nat.add ec91635_4426_1_589 ec91635_4426_1_730

@[reducible] noncomputable def ec91635_4426_1_940 :
    Nat :=
  Nat.add ec91635_4426_1_608 ec91635_4426_1_719

theorem ec91635_4426_1_941 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498 ec91635_4426_1_47 ec91635_4426_1_219 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498 ec91635_4426_1_47 ec91635_4426_1_371 ec91635_4426_1_219 ec91635_4426_1_524

@[reducible] noncomputable def ec91635_4426_1_960 :
    Nat :=
  Nat.add ec91635_4426_1_612 ec91635_4426_1_800

theorem ec91635_4426_1_1001 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 ec91635_4426_1_135 ec91635_4426_1_453 :=
  ec91635_4426_1_604 ec91635_4426_1_135 ec91635_4426_1_62 ec91635_4426_1_453 ec91635_4426_1_602

theorem ec91635_4426_1_1016 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545 ec91635_4426_1_85 ec91635_4426_1_359 :=
  ec91635_4426_1_626 ec91635_4426_1_85 ec91635_4426_1_371 ec91635_4426_1_359 ec91635_4426_1_638

theorem ec91635_4426_1_1017 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546 ec91635_4426_1_74 ec91635_4426_1_491 :=
  ec91635_4426_1_635 ec91635_4426_1_74 ec91635_4426_1_62 ec91635_4426_1_491 ec91635_4426_1_625

theorem ec91635_4426_1_1037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P) ec91635_4426_1_78 (ec91635_4426_1_500 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_668 P ec91635_4426_1_78 (ec91635_4426_1_73 P) (ec91635_4426_1_500 P) (ec91635_4426_1_651 P)

theorem ec91635_4426_1_1040 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455 ec91635_4426_1_42 ec91635_4426_1_177 :=
  ec91635_4426_1_510 ec91635_4426_1_42 ec91635_4426_1_97 ec91635_4426_1_177 ec91635_4426_1_915

theorem ec91635_4426_1_1042 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571 ec91635_4426_1_28 ec91635_4426_1_215 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571 ec91635_4426_1_28 ec91635_4426_1_487 ec91635_4426_1_215 ec91635_4426_1_662

@[reducible] noncomputable def ec91635_4426_1_1048 :
    Nat :=
  Nat.add ec91635_4426_1_749 ec91635_4426_1_900

theorem ec91635_4426_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_311 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)

theorem ec91635_4426_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) ec91635_4426_1_311 (ec91635_4426_1_1030 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)

theorem ec91635_4426_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_311 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)

theorem ec91635_4426_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)

theorem ec91635_4426_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_1058 P)

theorem ec91635_4426_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_4426_1_1058 P)

theorem ec91635_4426_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_1058 P)

theorem ec91635_4426_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_1058 P)

theorem ec91635_4426_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91635_4426_1_1058 P)

theorem ec91635_4426_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_1058 P)

theorem ec91635_4426_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_1058 P)

@[reducible] noncomputable def ec91635_4426_1_1081 :
    Nat :=
  Nat.add ec91635_4426_1_717 ec91635_4426_1_938

theorem ec91635_4426_1_1098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) ec91635_4426_1_97 ec91635_4426_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1058 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91635_4426_1_97) (Nat.mul n ec91635_4426_1_338) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1067 P ec91635_4426_1_97 ec91635_4426_1_338

theorem ec91635_4426_1_1105 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716 ec91635_4426_1_87 ec91635_4426_1_592 :=
  ec91635_4426_1_759 ec91635_4426_1_87 ec91635_4426_1_58 ec91635_4426_1_592 ec91635_4426_1_757

@[reducible] noncomputable def ec91635_4426_1_1107 :
    Nat :=
  Nat.add ec91635_4426_1_852 ec91635_4426_1_940

theorem ec91635_4426_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P) ec91635_4426_1_87 (ec91635_4426_1_370 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_775 P ec91635_4426_1_87 ec91635_4426_1_499 (ec91635_4426_1_370 P) (ec91635_4426_1_774 P)

theorem ec91635_4426_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) ec91635_4426_1_132 ec91635_4426_1_573 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_796 P ec91635_4426_1_132 (ec91635_4426_1_103 P) ec91635_4426_1_573 (ec91635_4426_1_799 P)

theorem ec91635_4426_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_353 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)

theorem ec91635_4426_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_353 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)

theorem ec91635_4426_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)

theorem ec91635_4426_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_353 (ec91635_4426_1_1103 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)

theorem ec91635_4426_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4426_1_1124 P)

theorem ec91635_4426_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91635_4426_1_1124 P)

theorem ec91635_4426_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_1124 P)

theorem ec91635_4426_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_1124 P)

theorem ec91635_4426_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_1124 P)

theorem ec91635_4426_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_1124 P)

theorem ec91635_4426_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_1124 P)

theorem ec91635_4426_1_1135 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545 ec91635_4426_1_22 ec91635_4426_1_230 :=
  ec91635_4426_1_626 ec91635_4426_1_22 ec91635_4426_1_59 ec91635_4426_1_230 ec91635_4426_1_1016

theorem ec91635_4426_1_1136 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 ec91635_4426_1_70 ec91635_4426_1_360 :=
  ec91635_4426_1_604 ec91635_4426_1_70 ec91635_4426_1_58 ec91635_4426_1_360 ec91635_4426_1_1001

@[reducible] noncomputable def ec91635_4426_1_1138 :
    Nat :=
  Nat.add ec91635_4426_1_907 ec91635_4426_1_960

theorem ec91635_4426_1_1140 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546 ec91635_4426_1_36 ec91635_4426_1_225 :=
  ec91635_4426_1_635 ec91635_4426_1_36 ec91635_4426_1_371 ec91635_4426_1_225 ec91635_4426_1_1017

theorem ec91635_4426_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P) ec91635_4426_1_16 ec91635_4426_1_251 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_668 P ec91635_4426_1_16 (ec91635_4426_1_382 P) ec91635_4426_1_251 (ec91635_4426_1_1037 P)

theorem ec91635_4426_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) ec91635_4426_1_114 ec91635_4426_1_572 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_876 P ec91635_4426_1_114 (ec91635_4426_1_382 P) ec91635_4426_1_572 (ec91635_4426_1_879 P)

theorem ec91635_4426_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) ec91635_4426_1_371 ec91635_4426_1_410 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91635_4426_1_371) (Nat.mul n ec91635_4426_1_410) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1130 P ec91635_4426_1_371 ec91635_4426_1_410

theorem ec91635_4426_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 (ec91635_4426_1_718 P) ec91635_4426_1_12 ec91635_4426_1_253 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_775 P ec91635_4426_1_12 (ec91635_4426_1_73 P) ec91635_4426_1_253 (ec91635_4426_1_1109 P)

theorem ec91635_4426_1_1168 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 ec91635_4426_1_32 ec91635_4426_1_204 :=
  ec91635_4426_1_604 ec91635_4426_1_32 ec91635_4426_1_97 ec91635_4426_1_204 ec91635_4426_1_1136

theorem ec91635_4426_1_1169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_182 ec91635_4426_1_32) :=
  ec91635_4426_1_599 ec91635_4426_1_32 ec91635_4426_1_97 ec91635_4426_1_204 ec91635_4426_1_1136

theorem ec91635_4426_1_1177 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec91635_4426_1_138 ec91635_4426_1_716 ec91635_4426_1_12 ec91635_4426_1_253 :=
  ec91635_4426_1_759 ec91635_4426_1_12 ec91635_4426_1_499 ec91635_4426_1_253 ec91635_4426_1_1105

theorem ec91635_4426_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) ec91635_4426_1_66 ec91635_4426_1_398 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_796 P ec91635_4426_1_66 ec91635_4426_1_371 ec91635_4426_1_398 (ec91635_4426_1_1114 P)

@[reducible] noncomputable def ec91635_4426_1_1183 :
    Nat :=
  Nat.add ec91635_4426_1_1048 ec91635_4426_1_1081

theorem ec91635_4426_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) ec91635_4426_1_86 ec91635_4426_1_399 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_876 P ec91635_4426_1_86 ec91635_4426_1_371 ec91635_4426_1_399 (ec91635_4426_1_1148 P)

theorem ec91635_4426_1_1204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P) ec91635_4426_1_11 ec91635_4426_1_244 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_796 P ec91635_4426_1_11 ec91635_4426_1_152 ec91635_4426_1_244 (ec91635_4426_1_1179 P)

theorem ec91635_4426_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) ec91635_4426_1_267 (ec91635_4426_1_980 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1063 P ec91635_4426_1_267 (ec91635_4426_1_103 P) (ec91635_4426_1_980 P) (ec91635_4426_1_1060 P)

theorem ec91635_4426_1_1220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) ec91635_4426_1_39 ec91635_4426_1_249 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_876 P ec91635_4426_1_39 ec91635_4426_1_152 ec91635_4426_1_249 (ec91635_4426_1_1194 P)

theorem ec91635_4426_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P)) ec91635_4426_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_184 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_797 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec91635_4426_1_1204 P)

theorem ec91635_4426_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P)) ec91635_4426_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_196 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_880 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5949480)) (ec91635_4426_1_1220 P)

theorem ec91635_4426_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_339 (ec91635_4426_1_1078 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1122 P ec91635_4426_1_339 ec91635_4426_1_62 (ec91635_4426_1_1078 P) (ec91635_4426_1_1123 P)

theorem ec91635_4426_1_1254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) ec91635_4426_1_218 (ec91635_4426_1_945 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1063 P ec91635_4426_1_218 (ec91635_4426_1_73 P) (ec91635_4426_1_945 P) (ec91635_4426_1_1218 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end


