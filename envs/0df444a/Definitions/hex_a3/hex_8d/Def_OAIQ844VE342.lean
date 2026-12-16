-- Prove2me | Definitions.hex_a3.hex_8d.Def_OAIQ844VE342
-- name    : OAIQ844VE342
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:38:58.942596+00:00
-- url     : https://prove2.me/theorems/a38d843b-eb2a-51f7-984e-b2ec5872d027
-- title:
--   Definitions bundle OAIQ844VE342 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 492 declarations of OpenAI's Lean: 172 definitions, 1 inductive type or structure and 319 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_100`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_101`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_102`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_103`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_104`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_105`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_106`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_107`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_108`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_109`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_110`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_111`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_112`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_113`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_114`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_115`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_117`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_118`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_119`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_120`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_122`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_123`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_124`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_125`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_126`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_128`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_129`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_130`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_131`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_132`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_134`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_136`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_137`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_138`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_139`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_140`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_141`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_143`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_144`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_145` and 133 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HerbrandSearch_Computability`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Transfer_GaloisAction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GaloisAction.lean), [`EffectiveVojta_Transfer_Northcott`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/Northcott.lean), [`EffectiveVojta_Transfer_NumberFieldJacobianBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/NumberFieldJacobianBound.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE320`, `OAIQ844VE321`, `OAIQ844VE322`, `OAIQ844VE323`, `OAIQ844VE324`, `OAIQ844VE325`, `OAIQ844VE326`, `OAIQ844VE327`, `OAIQ844VE328`, `OAIQ844VE329` and `OAIQ844VE330` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE351`, `OAIQ844VE352`, `OAIQ844VE353`, `OAIQ844VE354` and `OAIQ844VE355`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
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
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a1.hex_27.Def_OAIQ844VE315
import Definitions.hex_cc.hex_67.Def_OAIQ844VE316
import Definitions.hex_eb.hex_24.Def_OAIQ844VE320
import Definitions.hex_9b.hex_87.Def_OAIQ844VE321
import Definitions.hex_32.hex_82.Def_OAIQ844VE322
import Definitions.hex_73.hex_86.Def_OAIQ844VE323
import Definitions.hex_26.hex_80.Def_OAIQ844VE324
import Definitions.hex_7f.hex_ba.Def_OAIQ844VE325
import Definitions.hex_3e.hex_11.Def_OAIQ844VE326
import Definitions.hex_04.hex_57.Def_OAIQ844VE327
import Definitions.hex_85.hex_7c.Def_OAIQ844VE328
import Definitions.hex_3b.hex_9b.Def_OAIQ844VE329
import Definitions.hex_16.hex_ba.Def_OAIQ844VE330

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Computability
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness and computability of the validity test

For fixed theory, query and clock the test is computable uniformly in the
numeric parameters and the stage cutoff.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open OAI.NumberTheory.Transcendence.Effective
open Herbrand

/-! ## Effective operations on tests -/

/-! ## Computing ground terms -/

/-! ## Game and goals -/

@[reducible] noncomputable def ec49189_2943_1_93 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_92 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec49189_2943_1_94 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) ↦ ec49189_2943_1_89 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ

@[reducible] noncomputable def ec49189_2943_1_95 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) ↦ ec49189_2943_1_89 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm.all φ)

attribute [local instance] OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
@[reducible] noncomputable def ec49189_2943_1_96 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ @OAI.NumberTheory.Transcendence.Effective.Can.prog (ec49189_2943_1_94 φ) φ_ih

@[reducible] noncomputable def ec49189_2943_1_98 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.app (ec49189_2943_1_96 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_99 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_98 φ φ_ih ec49189_2943_1_10

@[reducible] noncomputable def ec49189_2943_1_100 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_98 φ φ_ih ec49189_2943_1_14

@[reducible] noncomputable def ec49189_2943_1_101 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.app (ec49189_2943_1_100 φ φ_ih) ec49189_2943_1_10

@[reducible] noncomputable def ec49189_2943_1_102 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.app (ec49189_2943_1_99 φ φ_ih) ec49189_2943_1_7

@[reducible] noncomputable def ec49189_2943_1_103 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.app (ec49189_2943_1_102 φ φ_ih) ec49189_2943_1_86

@[reducible] noncomputable def ec49189_2943_1_104 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.app (ec49189_2943_1_101 φ φ_ih) ec49189_2943_1_88

@[reducible] noncomputable def ec49189_2943_1_105 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.app (ec49189_2943_1_104 φ φ_ih) ec49189_2943_1_79

@[reducible] noncomputable def ec49189_2943_1_106 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.app (ec49189_2943_1_103 φ φ_ih) ec49189_2943_1_93

@[reducible] noncomputable def ec49189_2943_1_107 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.lam (ec49189_2943_1_105 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_108 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_69 (ec49189_2943_1_107 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_109 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_91 (ec49189_2943_1_108 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_110 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.app (ec49189_2943_1_109 φ φ_ih) (ec49189_2943_1_106 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_111 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.lam (ec49189_2943_1_110 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_112 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.lam (ec49189_2943_1_111 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_113 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.lam (ec49189_2943_1_112 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_114 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ OAI.NumberTheory.Transcendence.Effective.EProg.lam (ec49189_2943_1_113 φ φ_ih)

@[reducible] noncomputable def ec49189_2943_1_115 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_96 φ φ_ih

@[reducible] noncomputable def ec49189_2943_1_117 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ

@[reducible] noncomputable def ec49189_2943_1_118 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_110 φ φ_ih

@[reducible] noncomputable def ec49189_2943_1_119 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) ↦ ec49189_2943_1_74 (ec49189_2943_1_117 φ n)

@[reducible] noncomputable def ec49189_2943_1_120 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm.all φ)

@[reducible] noncomputable def ec49189_2943_1_122 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_115 φ φ_ih

@[reducible] noncomputable def ec49189_2943_1_123 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) ↦ ec49189_2943_1_119 φ n

@[reducible] noncomputable def ec49189_2943_1_124 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_118 φ φ_ih

@[reducible] noncomputable def ec49189_2943_1_125 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec49189_2943_1_126 :
    (b : Bool) → Decidable (@Eq.{1} Bool b Bool.true) :=
  fun (b : Bool) ↦ instDecidableEqBool b Bool.true

@[reducible] noncomputable def ec49189_2943_1_128 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec49189_2943_1_125 token)

@[reducible] noncomputable def ec49189_2943_1_129 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) (b : Bool) ↦ ec49189_2943_1_117 φ n b

@[reducible] noncomputable def ec49189_2943_1_130 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) (b : Bool) ↦ ec49189_2943_1_120 φ n b

@[reducible] noncomputable def ec49189_2943_1_131 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) (b : Bool) ↦ ec49189_2943_1_60 (ec49189_2943_1_129 φ n b)

@[reducible] noncomputable def ec49189_2943_1_132 :
    Bool → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (b : Bool) ↦ ec49189_2943_1_5 (@Eq.{1} Bool b Bool.true)

@[reducible] noncomputable def ec49189_2943_1_134 :
    Bool → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test :=
  fun (b : Bool) ↦ @ite.{1} OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (@Eq.{1} Bool b Bool.true) (ec49189_2943_1_126 b)

@[reducible] noncomputable def ec49189_2943_1_136 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_122 φ φ_ih

@[reducible] noncomputable def ec49189_2943_1_137 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec49189_2943_1_128 token token_1

@[reducible] noncomputable def ec49189_2943_1_138 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_124 φ φ_ih

@[reducible] noncomputable def ec49189_2943_1_139 :
    List.{0} Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (path : List.{0} Nat) ↦ ec49189_2943_1_17 (ec49189_2943_1_23 path)

@[reducible] noncomputable def ec49189_2943_1_140 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) ↦ ec49189_2943_1_123 φ n

@[reducible] noncomputable def ec49189_2943_1_141 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec49189_2943_1_137 token token_1)

@[reducible] noncomputable def ec49189_2943_1_143 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) (b : Bool) ↦ ec49189_2943_1_131 φ n b

@[reducible] noncomputable def ec49189_2943_1_144 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) (b : Bool) (path : List.{0} Nat) ↦ ec49189_2943_1_130 φ n b path

@[reducible] noncomputable def ec49189_2943_1_145 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) (b : Bool) (path : List.{0} Nat) ↦ ec49189_2943_1_129 φ n b (ec49189_2943_1_23 path)

@[reducible] noncomputable def ec49189_2943_1_146 :
    OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm → Nat → Bool → List.{0} Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (n : Nat) (b : Bool) (path : List.{0} Nat) ↦ ec49189_2943_1_36 (ec49189_2943_1_145 φ n b path)

@[reducible] noncomputable def ec49189_2943_1_149 :
    (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) → (@OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) → OAI.NumberTheory.Transcendence.Effective.EProg :=
  fun (φ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm) (φ_ih : @OAI.NumberTheory.Transcendence.Effective.Eff.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77 fun (n : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game n φ) ↦ ec49189_2943_1_138 φ φ_ih

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
theorem ec27162_7006_1_2607 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1051716)) (ec27162_7006_1_2589 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2627 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27162_7006_1_157)) (Nat.mul (nat_lit 69) ec27162_7006_1_1041) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2097 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_1041 (nat_lit 69) (ec27162_7006_1_2607 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2644 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1070) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1070 Bool.false (nat_lit 12799) (ec27162_7006_1_2626 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2645 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_762 ec27162_7006_1_1143 → @LT.lt.{0} Real Real.instLT ec27162_7006_1_270 ec27162_7006_1_762 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1055 ec27162_7006_1_1143) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2101 A D κ H c B K S ec27162_7006_1_270 ec27162_7006_1_762 ec27162_7006_1_1055 ec27162_7006_1_1143 (ec27162_7006_1_2627 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2654 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1497 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1114 ec27162_7006_1_1497) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1114 ec27162_7006_1_1497 Bool.false Bool.true (ec27162_7006_1_2644 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2752 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_7006_1_270 ec27162_7006_1_762 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1055 ec27162_7006_1_1143) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2645 A D κ H c B K S (ec27162_7006_1_2566 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2753 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1055 ec27162_7006_1_1143) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2752 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit g in
theorem ec27162_7006_1_2760 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 40)) ec27162_7006_1_1488) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1488 Bool.true (nat_lit 40) (ec27162_7006_1_2753 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2831 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1114 ec27162_7006_1_1497) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2654 A D κ H c B K S (ec27162_7006_1_2760 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2848 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1784 ec27162_7006_1_1697) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2774 A D κ H c B K S g (ec27162_7006_1_2831 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2850 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1988 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1921 ec27162_7006_1_1988) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1921 ec27162_7006_1_1988 Bool.true Bool.false (ec27162_7006_1_2848 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2857 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1921 ec27162_7006_1_1988) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2850 A D κ H c B K S g (ec27162_7006_1_2847 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2858 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_2133 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_2080 ec27162_7006_1_2133 Bool.true Bool.true (ec27162_7006_1_2857 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_2545 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_1477 H K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18114572)) (ec27162_8072_1_2325 H K)

omit g in
theorem ec27162_8072_1_2748 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_201 (ec27162_8072_1_1350 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2058 H K ec27162_8072_1_201 (ec27162_8072_1_108 H) (ec27162_8072_1_1350 H K) (ec27162_8072_1_2644 H K)

omit g in
theorem ec27162_8072_1_2801 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_73 ec27162_8072_1_651 :=
  fun (H K : Real) ↦ ec27162_8072_1_2058 H K ec27162_8072_1_73 (ec27162_8072_1_928 H K) ec27162_8072_1_651 (ec27162_8072_1_2748 H K)

omit g in
theorem ec27162_8072_1_3484 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_201 (ec27162_8072_1_1350 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2748 H K

omit g in
theorem ec27162_8072_1_3532 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2750 H K

omit g in
theorem ec27162_8072_1_3547 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2346 H K

omit g in
theorem ec27162_8072_1_3551 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_1945 H K

omit g in
theorem ec27162_8072_1_3559 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_2250 H B

omit g in
theorem ec27162_8072_1_3651 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {motive : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Prop} (t : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)), (∀ (fst snd : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S), motive (@Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) fst snd)) → motive t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @ec27162_8072_1_1012 A D κ H c S

omit g in
theorem ec27162_8072_1_3736 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3547 H K

omit g in
theorem ec27162_8072_1_3790 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_201 (ec27162_8072_1_1350 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3484 H K

omit g in
theorem ec27162_8072_1_3792 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3532 H K

omit g in
theorem ec27162_8072_1_3817 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3551 H K

omit g in
theorem ec27162_8072_1_3870 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_3559 H B

omit g in
theorem ec27162_8072_1_3920 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {motive : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Prop} (t : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)), (∀ (fst snd : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S), motive (@Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) fst snd)) → motive t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @ec27162_8072_1_3651 A D κ H c S

omit g in
theorem ec27162_8072_1_4007 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3792 H K

omit g in
theorem ec27162_8072_1_4023 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_3870 H B

omit g in
theorem ec27162_8072_1_4029 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3736 H K

omit g in
theorem ec27162_8072_1_4103 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3817 H K

omit g in
theorem ec27162_8072_1_4197 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {motive : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Prop} (t : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)), (∀ (fst snd : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S), motive (@Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) fst snd)) → motive t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @ec27162_8072_1_3920 A D κ H c S

omit g in
theorem ec27162_8072_1_4408 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4029 H K

omit g in
theorem ec27162_8072_1_4410 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4007 H K

omit g in
theorem ec27162_8072_1_4428 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_4023 H B

omit g in
theorem ec27162_8072_1_4518 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4103 H K

omit g in
theorem ec27162_8072_1_4720 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4518 H K

omit g in
theorem ec27162_8072_1_4808 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4410 H K

omit g in
theorem ec27162_8072_1_4809 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_4428 H B

omit g in
theorem ec27162_8072_1_4849 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4408 H K

omit g in
theorem ec27162_8072_1_5023 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4849 H K

omit g in
theorem ec27162_8072_1_5039 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4720 H K

omit g in
theorem ec27162_8072_1_5079 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4808 H K

omit g in
theorem ec27162_8072_1_5167 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_4809 H B

omit g in
theorem ec27162_8072_1_5318 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5039 H K

omit g in
theorem ec27162_8072_1_5420 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5023 H K

omit g in
theorem ec27162_8072_1_5435 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5079 H K

omit g in
theorem ec27162_8072_1_5457 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_5167 H B

omit g in
theorem ec27162_8072_1_5605 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5318 H K

omit g in
theorem ec27162_8072_1_5651 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5420 H K

omit g in
theorem ec27162_8072_1_5707 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5435 H K

omit g in
theorem ec27162_8072_1_5712 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_5457 H B

omit g in
theorem ec27162_8072_1_6041 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5707 H K

omit g in
theorem ec27162_8072_1_6056 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5651 H K

omit g in
theorem ec27162_8072_1_6086 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5605 H K

omit g in
theorem ec27162_8072_1_6137 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_5712 H B

omit g in
theorem ec27162_8072_1_6266 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6086 H K

omit g in
theorem ec27162_8072_1_6267 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6056 H K

omit g in
theorem ec27162_8072_1_6297 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6041 H K

omit g in
theorem ec27162_8072_1_6328 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_6137 H B

omit g in
theorem ec27162_8072_1_6461 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6297 H K

omit g in
theorem ec27162_8072_1_6480 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6267 H K

omit g in
theorem ec27162_8072_1_6520 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_6328 H B

omit g in
theorem ec27162_8072_1_6531 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6266 H K

omit g in
theorem ec27162_8072_1_6589 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_6520 H B

omit g in
theorem ec27162_8072_1_6697 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6461 H K

omit g in
theorem ec27162_8072_1_6712 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6480 H K

omit g in
theorem ec27162_8072_1_6717 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6531 H K

omit g in
theorem ec27162_8072_1_6789 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6717 H K

omit g in
theorem ec27162_8072_1_6822 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6712 H K

omit g in
theorem ec27162_8072_1_6830 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6697 H K

omit g in
theorem ec27162_8072_1_6862 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_6589 H B

omit g in
theorem ec27162_8072_1_7022 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6830 H K

omit g in
theorem ec27162_8072_1_7070 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_6862 H B

omit g in
theorem ec27162_8072_1_7087 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6789 H K

omit g in
theorem ec27162_8072_1_7102 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6822 H K

omit g in
theorem ec27162_8072_1_7156 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7022 H K

omit g in
theorem ec27162_8072_1_7182 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7102 H K

omit g in
theorem ec27162_8072_1_7197 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7087 H K

omit g in
theorem ec27162_8072_1_7281 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_7070 H B

omit g in
theorem ec27162_8072_1_7349 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7197 H K

omit g in
theorem ec27162_8072_1_7381 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7182 H K

omit g in
theorem ec27162_8072_1_7428 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7156 H K

omit g in
theorem ec27162_8072_1_7457 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_7281 H B

omit g in
theorem ec27162_8072_1_7653 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2264 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2264 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2264 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ ec27162_8072_1_7384 H K

omit g in
theorem ec27162_8072_1_7659 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7381 H K

omit g in
theorem ec27162_8072_1_7666 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7428 H K

omit g in
theorem ec27162_8072_1_7667 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7349 H K

omit g in
theorem ec27162_8072_1_7670 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2241 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_7457 H B

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

variable {ι : Type}

theorem ec73979_3284_1_1561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1426 g T p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

theorem ec24948_3334_1_1966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1404 g) (Nat.add ec24948_3334_1_672 ec24948_3334_1_792) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1411 g ec24948_3334_1_672 ec24948_3334_1_792 Bool.true Bool.false (ec24948_3334_1_1408 g ec24948_3334_1_637 Bool.true (nat_lit 6399) (ec24948_3334_1_1412 g ec24948_3334_1_154 ec24948_3334_1_273 ec24948_3334_1_501 ec24948_3334_1_413 (ec24948_3334_1_1409 g ec24948_3334_1_95 ec24948_3334_1_476 (nat_lit 100) (ec24948_3334_1_1405 g ec24948_3334_1_162 ec24948_3334_1_95 (ec24948_3334_1_1284 g) (ec24948_3334_1_1401 g))) (ec24948_3334_1_1474 g (nat_lit 69) (ec24948_3334_1_1815 g)) (ec24948_3334_1_245 ec24948_3334_1_620 (Nat.add ec24948_3334_1_580 ec24948_3334_1_593) ec24948_3334_1_154 ec24948_3334_1_273 ec24948_3334_1_375 ec24948_3334_1_325 (ec24948_3334_1_722 ec24948_3334_1_95 ec24948_3334_1_309 (nat_lit 100) (ec24948_3334_1_703 ec24948_3334_1_52 ec24948_3334_1_95 ec24948_3334_1_349 ec24948_3334_1_1230)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec24948_3334_1_705 ec24948_3334_1_214 ec24948_3334_1_325 (ec24948_3334_1_722 ec24948_3334_1_138 ec24948_3334_1_274 (nat_lit 69) (ec24948_3334_1_703 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec24948_3334_1_1489))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_3334_1_705 ec24948_3334_1_580 ec24948_3334_1_593 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_3334_1_705 ec24948_3334_1_214 ec24948_3334_1_145 ec24948_3334_1_346 ec24948_3334_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_3334_1_705 ec24948_3334_1_138 ec24948_3334_1_259 (nat_lit 69) (ec24948_3334_1_717 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec24948_3334_1_1489)) (ec24948_3334_1_722 ec24948_3334_1_87 ec24948_3334_1_398 (nat_lit 100) (ec24948_3334_1_703 ec24948_3334_1_116 ec24948_3334_1_87 ec24948_3334_1_511 ec24948_3334_1_708)) ec24948_3334_1_1925) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_3334_1_705 ec24948_3334_1_569 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec24948_3334_1_705 ec24948_3334_1_95 ec24948_3334_1_106 ec24948_3334_1_316 ec24948_3334_1_396 (ec24948_3334_1_717 ec24948_3334_1_52 ec24948_3334_1_95 ec24948_3334_1_349 ec24948_3334_1_1230) (ec24948_3334_1_717 ec24948_3334_1_116 ec24948_3334_1_87 ec24948_3334_1_511 ec24948_3334_1_708) ec24948_3334_1_34)))))) (ec24948_3334_1_1408 g ec24948_3334_1_775 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_3334_1_1404 g) (ec24948_3334_1_924 g) (ec24948_3334_1_713 g) ec24948_3334_1_394 ec24948_3334_1_634 (ec24948_3334_1_1405 g ec24948_3334_1_1 (ec24948_3334_1_924 g) ec24948_3334_1_341 (ec24948_3334_1_1768 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_3334_1_1404 g) (ec24948_3334_1_661 g) ec24948_3334_1_95 ec24948_3334_1_436 ec24948_3334_1_475 (ec24948_3334_1_1402 g ec24948_3334_1_111 (ec24948_3334_1_661 g) (ec24948_3334_1_1060 g) (ec24948_3334_1_1703 g)) (ec24948_3334_1_1402 g ec24948_3334_1_162 ec24948_3334_1_95 (ec24948_3334_1_1284 g) (ec24948_3334_1_1401 g))) (ec24948_3334_1_1928 g)))

theorem ec24948_3334_1_2117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_994 g) (Nat.add ec24948_3334_1_654 ec24948_3334_1_1116) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_2047 g (ec24948_3334_1_1006 g ec24948_3334_1_667 ec24948_3334_1_793 Bool.true Bool.false (ec24948_3334_1_1007 g ec24948_3334_1_631 Bool.true (nat_lit 255) (ec24948_3334_1_1002 g ec24948_3334_1_214 ec24948_3334_1_141 ec24948_3334_1_408 ec24948_3334_1_497 (ec24948_3334_1_1118 g (nat_lit 69) (ec24948_3334_1_1727 g)) (ec24948_3334_1_1010 g ec24948_3334_1_92 ec24948_3334_1_481 (nat_lit 50) (ec24948_3334_1_991 g ec24948_3334_1_171 ec24948_3334_1_92 (ec24948_3334_1_766 g) (ec24948_3334_1_989 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1752) ec24948_3334_1_163 ec24948_3334_1_614 (Nat.add ec24948_3334_1_608 ec24948_3334_1_607) ec24948_3334_1_214 ec24948_3334_1_141 (Nat.mul (nat_lit 69) ec24948_3334_1_257) (Nat.mul (nat_lit 50) ec24948_3334_1_323) (ec24948_3334_1_729 ec24948_3334_1_138 ec24948_3334_1_257 (nat_lit 69) (ec24948_3334_1_707 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1752)) ec24948_3334_1_1495)) (ec24948_3334_1_720 ec24948_3334_1_92 ec24948_3334_1_323 (nat_lit 50) (ec24948_3334_1_700 ec24948_3334_1_65 ec24948_3334_1_92 ec24948_3334_1_324 ec24948_3334_1_1223)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_3334_1_718 ec24948_3334_1_608 ec24948_3334_1_607 Bool.true Bool.false (ec24948_3334_1_730 ec24948_3334_1_581 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_3334_1_718 ec24948_3334_1_214 ec24948_3334_1_145 ec24948_3334_1_327 ec24948_3334_1_438 (ec24948_3334_1_720 ec24948_3334_1_138 ec24948_3334_1_255 (nat_lit 69) (ec24948_3334_1_700 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1752)) ec24948_3334_1_1495)) (ec24948_3334_1_729 ec24948_3334_1_87 ec24948_3334_1_412 (nat_lit 100) (ec24948_3334_1_707 ec24948_3334_1_104 ec24948_3334_1_87 ec24948_3334_1_516 ec24948_3334_1_699)) ec24948_3334_1_1925)) (ec24948_3334_1_730 ec24948_3334_1_573 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_3334_1_718 ec24948_3334_1_158 ec24948_3334_1_92 ec24948_3334_1_425 ec24948_3334_1_311 (ec24948_3334_1_720 ec24948_3334_1_87 ec24948_3334_1_390 (nat_lit 2) (ec24948_3334_1_700 ec24948_3334_1_104 ec24948_3334_1_87 ec24948_3334_1_516 ec24948_3334_1_699)) (ec24948_3334_1_707 ec24948_3334_1_65 ec24948_3334_1_92 ec24948_3334_1_324 ec24948_3334_1_1223) ec24948_3334_1_209)))))) (ec24948_3334_1_1007 g ec24948_3334_1_774 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_3334_1_994 g) (ec24948_3334_1_263 g) (ec24948_3334_1_504 g) ec24948_3334_1_642 ec24948_3334_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_3334_1_994 g) (ec24948_3334_1_90 g) ec24948_3334_1_92 ec24948_3334_1_451 ec24948_3334_1_482 (ec24948_3334_1_987 g ec24948_3334_1_108 (ec24948_3334_1_90 g) (ec24948_3334_1_657 g) (ec24948_3334_1_1544 g)) (ec24948_3334_1_987 g ec24948_3334_1_171 ec24948_3334_1_92 (ec24948_3334_1_766 g) (ec24948_3334_1_989 g))) (ec24948_3334_1_991 g ec24948_3334_1_42 (ec24948_3334_1_504 g) ec24948_3334_1_352 (ec24948_3334_1_1657 g)) (ec24948_3334_1_1894 g))))

theorem ec24948_3334_1_2130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec24948_3334_1_221 (ec24948_3334_1_521 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1397256) ec24948_3334_1_258 (ec24948_3334_1_892 g) (Nat.add ec24948_3334_1_654 ec24948_3334_1_1116) ec24948_3334_1_221 (ec24948_3334_1_521 g) (Nat.mul (nat_lit 155457) ec24948_3334_1_355) (Nat.mul (nat_lit 6400) ec24948_3334_1_376) (ec24948_3334_1_1010 g ec24948_3334_1_138 ec24948_3334_1_355 (nat_lit 155457) (ec24948_3334_1_991 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1397256)) (ec24948_3334_1_1700 g))) (ec24948_3334_1_1009 g (ec24948_3334_1_504 g) ec24948_3334_1_376 (nat_lit 6400) (ec24948_3334_1_987 g ec24948_3334_1_42 (ec24948_3334_1_504 g) ec24948_3334_1_352 (ec24948_3334_1_1657 g))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec24948_3334_1_2117 g)

theorem ec24948_3334_1_2141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1016 g) (Nat.add ec24948_3334_1_318 ec24948_3334_1_381) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_3334_1_1016 g) ec24948_3334_1_221 (ec24948_3334_1_521 g) ec24948_3334_1_318 ec24948_3334_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_3334_1_1016 g) ec24948_3334_1_138 ec24948_3334_1_240 (nat_lit 155457) (ec24948_3334_1_1026 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028)) (ec24948_3334_1_1661 g))) (ec24948_3334_1_1035 g (ec24948_3334_1_504 g) ec24948_3334_1_310 (nat_lit 6400) (ec24948_3334_1_1014 g ec24948_3334_1_54 (ec24948_3334_1_504 g) ec24948_3334_1_338 (ec24948_3334_1_1559 g))) (ec24948_3334_1_2130 g)

theorem ec24948_3334_1_2142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1016 g) ec24948_3334_1_591 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1016 g) (Nat.add ec24948_3334_1_558 ec24948_3334_1_591) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_3334_1_1016 g) ec24948_3334_1_558 ec24948_3334_1_591 Bool.true Bool.false (ec24948_3334_1_2141 g)

theorem ec24948_3334_1_2149 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1016 g) (Nat.add ec24948_3334_1_558 ec24948_3334_1_591) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_2142 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_3334_1_1016 g) ec24948_3334_1_570 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_3334_1_1016 g) (ec24948_3334_1_535 g) (ec24948_3334_1_515 g) ec24948_3334_1_388 ec24948_3334_1_306 (ec24948_3334_1_1026 g ec24948_3334_1_115 (ec24948_3334_1_535 g) (ec24948_3334_1_663 g) (ec24948_3334_1_1017 g)) (ec24948_3334_1_1026 g ec24948_3334_1_54 (ec24948_3334_1_504 g) ec24948_3334_1_338 (ec24948_3334_1_1559 g)) (ec24948_3334_1_508 g)))

theorem ec24948_3334_1_2164 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_544 g) ec24948_3334_1_236 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_237 (ec24948_3334_1_936 g) (Nat.add ec24948_3334_1_558 ec24948_3334_1_591) (ec24948_3334_1_544 g) ec24948_3334_1_236 (Nat.mul (nat_lit 6400) ec24948_3334_1_401) ec24948_3334_1_328 (ec24948_3334_1_1035 g (ec24948_3334_1_535 g) ec24948_3334_1_401 (nat_lit 6400) (ec24948_3334_1_1014 g ec24948_3334_1_115 (ec24948_3334_1_535 g) (ec24948_3334_1_663 g) (ec24948_3334_1_1017 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_3334_1_1016 g) ec24948_3334_1_221 ec24948_3334_1_328 (ec24948_3334_1_1035 g ec24948_3334_1_138 ec24948_3334_1_243 (nat_lit 155457) (ec24948_3334_1_1014 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028)) (ec24948_3334_1_1661 g)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_3334_1_2149 g)

theorem ec24948_3334_1_2176 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1119 g) (Nat.add ec24948_3334_1_448 ec24948_3334_1_318) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_3334_1_1119 g) (ec24948_3334_1_544 g) ec24948_3334_1_236 ec24948_3334_1_448 ec24948_3334_1_318 (ec24948_3334_1_1135 g (ec24948_3334_1_535 g) ec24948_3334_1_388 (nat_lit 6400) (ec24948_3334_1_1124 g ec24948_3334_1_115 (ec24948_3334_1_535 g) (ec24948_3334_1_795 g) (ec24948_3334_1_1127 g))) (ec24948_3334_1_1135 g ec24948_3334_1_138 ec24948_3334_1_240 (nat_lit 155457) (ec24948_3334_1_1124 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028)) (ec24948_3334_1_1693 g))) (ec24948_3334_1_2164 g)

theorem ec24948_3334_1_2177 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1119 g) ec24948_3334_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1119 g) (Nat.add ec24948_3334_1_575 ec24948_3334_1_587) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_3334_1_1119 g) ec24948_3334_1_575 ec24948_3334_1_587 Bool.true Bool.false (ec24948_3334_1_2176 g)

theorem ec24948_3334_1_2210 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1119 g) (Nat.add ec24948_3334_1_575 ec24948_3334_1_587) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_2177 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_3334_1_1119 g) ec24948_3334_1_567 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_3334_1_1119 g) (ec24948_3334_1_661 g) (ec24948_3334_1_535 g) ec24948_3334_1_306 ec24948_3334_1_401 (ec24948_3334_1_1124 g ec24948_3334_1_54 (ec24948_3334_1_661 g) ec24948_3334_1_338 (ec24948_3334_1_1614 g)) (ec24948_3334_1_1132 g ec24948_3334_1_115 (ec24948_3334_1_535 g) (ec24948_3334_1_795 g) (ec24948_3334_1_1127 g)) (ec24948_3334_1_1384 g)))

theorem ec24948_3334_1_2226 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_686 g) ec24948_3334_1_236 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_237 (ec24948_3334_1_1072 g) (Nat.add ec24948_3334_1_575 ec24948_3334_1_587) (ec24948_3334_1_686 g) ec24948_3334_1_236 ec24948_3334_1_381 ec24948_3334_1_328 (ec24948_3334_1_1134 g (ec24948_3334_1_661 g) ec24948_3334_1_310 (nat_lit 6400) (ec24948_3334_1_1132 g ec24948_3334_1_54 (ec24948_3334_1_661 g) ec24948_3334_1_338 (ec24948_3334_1_1614 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_3334_1_1119 g) ec24948_3334_1_221 ec24948_3334_1_328 (ec24948_3334_1_1134 g ec24948_3334_1_138 ec24948_3334_1_243 (nat_lit 155457) (ec24948_3334_1_1132 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028)) (ec24948_3334_1_1693 g)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_3334_1_2210 g)

theorem ec24948_3334_1_2246 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1404 g) (Nat.add ec24948_3334_1_477 ec24948_3334_1_409) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1412 g (ec24948_3334_1_686 g) ec24948_3334_1_236 ec24948_3334_1_477 ec24948_3334_1_409 (ec24948_3334_1_1409 g (ec24948_3334_1_661 g) ec24948_3334_1_430 (nat_lit 6400) (ec24948_3334_1_1405 g ec24948_3334_1_111 (ec24948_3334_1_661 g) (ec24948_3334_1_1060 g) (ec24948_3334_1_1703 g))) (ec24948_3334_1_1474 g (nat_lit 155457) (ec24948_3334_1_1815 g)) (ec24948_3334_1_2226 g)

theorem ec24948_3334_1_2252 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1404 g) (Nat.mul (Nat.succ (nat_lit 99)) ec24948_3334_1_623) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1408 g ec24948_3334_1_623 Bool.true (nat_lit 99) (ec24948_3334_1_2246 g)

theorem ec24948_3334_1_2254 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1404 g) ec24948_3334_1_1106 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1404 g) (Nat.add ec24948_3334_1_656 ec24948_3334_1_1106) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1411 g ec24948_3334_1_656 ec24948_3334_1_1106 Bool.true Bool.true (ec24948_3334_1_2252 g)

theorem ec24948_3334_1_2342 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1229 ec24948_3334_1_1582) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2326 g a A (ec24948_3334_1_1894 g)

theorem ec24948_3334_1_2360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1677) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1677 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2342 g a A)

theorem ec24948_3334_1_2369 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1404 g) (Nat.add ec24948_3334_1_656 ec24948_3334_1_1106) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_2254 g (ec24948_3334_1_1966 g)

theorem ec24948_3334_1_2381 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1608 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1679 ec24948_3334_1_1608) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1679 ec24948_3334_1_1608 Bool.false Bool.true (ec24948_3334_1_2360 g a A)

theorem ec24948_3334_1_2387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_951 g) ec24948_3334_1_265 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 71629200) ec24948_3334_1_231 (ec24948_3334_1_1332 g) (Nat.add ec24948_3334_1_656 ec24948_3334_1_1106) (ec24948_3334_1_951 g) ec24948_3334_1_265 (Nat.mul (nat_lit 6400) ec24948_3334_1_404) ec24948_3334_1_402 (ec24948_3334_1_1406 g (ec24948_3334_1_924 g) ec24948_3334_1_404 (nat_lit 6400) (ec24948_3334_1_1402 g ec24948_3334_1_1 (ec24948_3334_1_924 g) ec24948_3334_1_341 (ec24948_3334_1_1768 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_3334_1_1404 g) ec24948_3334_1_193 ec24948_3334_1_402 (ec24948_3334_1_1406 g ec24948_3334_1_138 ec24948_3334_1_339 (nat_lit 159873) (ec24948_3334_1_1402 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71629200)) (ec24948_3334_1_1800 g)))) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (ec24948_3334_1_2369 g)

theorem ec24948_3334_1_2391 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1517 ec24948_3334_1_1065) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2379 g a A (ec24948_3334_1_1928 g)

theorem ec24948_3334_1_2392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1340 g) (Nat.add ec24948_3334_1_503 ec24948_3334_1_384) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1344 g (ec24948_3334_1_951 g) ec24948_3334_1_265 ec24948_3334_1_503 ec24948_3334_1_384 (ec24948_3334_1_1347 g (ec24948_3334_1_924 g) ec24948_3334_1_471 (nat_lit 6400) (ec24948_3334_1_1336 g ec24948_3334_1_177 (ec24948_3334_1_924 g) ec24948_3334_1_809 (ec24948_3334_1_1335 g))) (ec24948_3334_1_1347 g ec24948_3334_1_138 ec24948_3334_1_343 (nat_lit 159873) (ec24948_3334_1_1336 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15866920)) (ec24948_3334_1_1777 g))) (ec24948_3334_1_2387 g)

theorem ec24948_3334_1_2395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1340 g) (Nat.mul (Nat.succ (nat_lit 9)) ec24948_3334_1_635) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1351 g ec24948_3334_1_635 Bool.true (nat_lit 9) (ec24948_3334_1_2392 g)

theorem ec24948_3334_1_2401 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1340 g) ec24948_3334_1_651 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1340 g) (Nat.add ec24948_3334_1_676 ec24948_3334_1_651) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1350 g ec24948_3334_1_676 ec24948_3334_1_651 Bool.true Bool.true (ec24948_3334_1_2395 g)

theorem ec24948_3334_1_2404 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1611) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1611 Bool.false (nat_lit 1638399) (ec24948_3334_1_2391 g a A)

theorem ec24948_3334_1_2415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1340 g) (Nat.add ec24948_3334_1_676 ec24948_3334_1_651) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_2401 g (ec24948_3334_1_1351 g ec24948_3334_1_625 Bool.true (nat_lit 223999) (ec24948_3334_1_1344 g ec24948_3334_1_537 ec24948_3334_1_203 ec24948_3334_1_462 ec24948_3334_1_410 (ec24948_3334_1_1347 g ec24948_3334_1_527 ec24948_3334_1_422 (nat_lit 10) (ec24948_3334_1_1336 g ec24948_3334_1_133 ec24948_3334_1_527 ec24948_3334_1_546 (ec24948_3334_1_1692 g))) (ec24948_3334_1_1346 g ec24948_3334_1_138 ec24948_3334_1_334 (nat_lit 7) (ec24948_3334_1_1796 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec24948_3334_1_125 ec24948_3334_1_685 (Nat.add ec24948_3334_1_304 ec24948_3334_1_241) ec24948_3334_1_537 ec24948_3334_1_203 (Nat.mul (nat_lit 10) ec24948_3334_1_267) (Nat.mul (nat_lit 7) ec24948_3334_1_179) (ec24948_3334_1_760 ec24948_3334_1_527 ec24948_3334_1_267 (nat_lit 10) (ec24948_3334_1_747 ec24948_3334_1_74 ec24948_3334_1_527 ec24948_3334_1_357 ec24948_3334_1_749)) (ec24948_3334_1_757 ec24948_3334_1_138 ec24948_3334_1_179 (nat_lit 7) (ec24948_3334_1_746 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec24948_3334_1_1291)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_3334_1_751 ec24948_3334_1_538 ec24948_3334_1_217 ec24948_3334_1_304 ec24948_3334_1_241 (ec24948_3334_1_757 ec24948_3334_1_527 ec24948_3334_1_227 (nat_lit 100) (ec24948_3334_1_746 ec24948_3334_1_74 ec24948_3334_1_527 ec24948_3334_1_357 ec24948_3334_1_749)) (ec24948_3334_1_760 ec24948_3334_1_138 ec24948_3334_1_183 (nat_lit 70) (ec24948_3334_1_747 (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec24948_3334_1_1291)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))

theorem ec24948_3334_1_2418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1340 g) ec24948_3334_1_659 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1340 g) (Nat.add ec24948_3334_1_1008 ec24948_3334_1_659) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1350 g ec24948_3334_1_1008 ec24948_3334_1_659 Bool.true Bool.true (ec24948_3334_1_2415 g)

theorem ec24948_3334_1_2432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1340 g) (Nat.add ec24948_3334_1_1008 ec24948_3334_1_659) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_2418 g (ec24948_3334_1_1350 g ec24948_3334_1_486 ec24948_3334_1_457 Bool.false Bool.true (ec24948_3334_1_1351 g ec24948_3334_1_424 Bool.false (nat_lit 63999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_3334_1_1340 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_3334_1_207 (nat_lit 0) ec24948_3334_1_407 (ec24948_3334_1_1348 g) (ec24948_3334_1_1337 g ec24948_3334_1_14 ec24948_3334_1_207 ec24948_3334_1_348 (ec24948_3334_1_1744 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec24948_3334_1_207 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec24948_3334_1_1351 g ec24948_3334_1_387 Bool.true (nat_lit 30729) (ec24948_3334_1_1344 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_3334_1_138 (nat_lit 0) ec24948_3334_1_334 (ec24948_3334_1_1348 g) (ec24948_3334_1_1796 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

theorem ec24948_3334_1_2450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_1112 g) ec24948_3334_1_207 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 15866920) ec24948_3334_1_235 (ec24948_3334_1_1300 g) (Nat.add ec24948_3334_1_1008 ec24948_3334_1_659) (ec24948_3334_1_1112 g) ec24948_3334_1_207 (Nat.add ec24948_3334_1_479 ec24948_3334_1_461) (ec24948_3334_1_296 ec24948_3334_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_3334_1_1340 g) (ec24948_3334_1_924 g) ec24948_3334_1_541 ec24948_3334_1_479 ec24948_3334_1_461 (ec24948_3334_1_1337 g ec24948_3334_1_177 (ec24948_3334_1_924 g) ec24948_3334_1_809 (ec24948_3334_1_1335 g)) (ec24948_3334_1_1346 g ec24948_3334_1_527 ec24948_3334_1_431 (nat_lit 35) (ec24948_3334_1_1337 g ec24948_3334_1_133 ec24948_3334_1_527 ec24948_3334_1_546 (ec24948_3334_1_1692 g)))) (ec24948_3334_1_1336 g ec24948_3334_1_14 ec24948_3334_1_207 ec24948_3334_1_348 (ec24948_3334_1_1744 g)) (nat_lit 63999) (@Eq.refl.{1} Bool Bool.true) (ec24948_3334_1_2432 g)

theorem ec24948_3334_1_2451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec24948_3334_1_138 (ec24948_3334_1_926 g) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec24948_3334_1_138 (ec24948_3334_1_926 g)) ec24948_3334_1_207 (ec24948_3334_1_1112 g) (ec24948_3334_1_131 (nat_lit 35) ec24948_3334_1_138 (ec24948_3334_1_920 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec24948_3334_1_2450 g)

theorem ec24948_3334_1_2452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_926 g) ec24948_3334_1_138 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec24948_3334_1_138 (ec24948_3334_1_926 g) (ec24948_3334_1_2451 g)

theorem ec24948_3334_1_2473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_894 ec24948_3334_1_844) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2182 g a A (ec24948_3334_1_2223 g a A)

theorem ec24948_3334_1_2474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_894 ec24948_3334_1_844) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2473 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_3334_1_2483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 163839999924)) ec24948_3334_1_1261) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1261 Bool.false (nat_lit 163839999924) (ec24948_3334_1_2474 g a A)

theorem ec24948_3334_1_2493 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1277 ec24948_3334_1_1606) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1277 ec24948_3334_1_1606 Bool.false Bool.false (ec24948_3334_1_2483 g a A)

theorem ec24948_3334_1_2522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45035996268736293342359322624000)) (ec24948_3334_1_2509 g a A)

theorem ec24948_3334_1_2530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198) (Nat.add ec24948_3334_1_844 ec24948_3334_1_790) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2234 g a A (ec24948_3334_1_2285 g a A)

theorem ec24948_3334_1_2535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec24948_3334_1_138) (Nat.mul (nat_lit 70) ec24948_3334_1_919) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1920 g a A (nat_lit 70) (ec24948_3334_1_2521 g a A)

theorem ec24948_3334_1_2536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_3334_1_138)) (Nat.mul (nat_lit 10000000000) ec24948_3334_1_916) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1917 g a A ec24948_3334_1_138 ec24948_3334_1_916 (nat_lit 10000000000) (ec24948_3334_1_2522 g a A)

theorem ec24948_3334_1_2545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_3334_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add (nat_lit 0) ec24948_3334_1_919) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1908 g a A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_3334_1_138 (nat_lit 0) ec24948_3334_1_919 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_3334_1_1905 g a A)) (ec24948_3334_1_2521 g a A)

theorem ec24948_3334_1_2546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add (nat_lit 0) ec24948_3334_1_919) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2545 g a A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_3334_1_2547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_668 ec24948_3334_1_998 → @Eq.{1} Real ec24948_3334_1_668 ec24948_3334_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_922 ec24948_3334_1_998) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1918 g a A ec24948_3334_1_219 ec24948_3334_1_668 ec24948_3334_1_922 ec24948_3334_1_998 (ec24948_3334_1_2536 g a A)

theorem ec24948_3334_1_2554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999061553712487947976048634)) ec24948_3334_1_933) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_933 Bool.true (nat_lit 11258999061553712487947976048634) (ec24948_3334_1_2546 g a A)

theorem ec24948_3334_1_2561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1326 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_955 ec24948_3334_1_1326) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_955 ec24948_3334_1_1326 Bool.true Bool.true (ec24948_3334_1_2554 g a A)

theorem ec24948_3334_1_2601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_831 ec24948_3334_1_1213) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2260 g a A (ec24948_3334_1_2530 g a A)

theorem ec24948_3334_1_2604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_831 ec24948_3334_1_1213) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2601 g a A (ec24948_3334_1_1891 g)

theorem ec24948_3334_1_2608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 24)) ec24948_3334_1_1472) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1472 Bool.true (nat_lit 24) (ec24948_3334_1_2604 g a A)

theorem ec24948_3334_1_2611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1599 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1476 ec24948_3334_1_1599) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1476 ec24948_3334_1_1599 Bool.true Bool.false (ec24948_3334_1_2608 g a A)

theorem ec24948_3334_1_2628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_800 ec24948_3334_1_1266) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2623 g a A (ec24948_3334_1_1894 g)

theorem ec24948_3334_1_2631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1494) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1494 Bool.false (nat_lit 1638399) (ec24948_3334_1_2628 g a A)

theorem ec24948_3334_1_2637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1710 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1508 ec24948_3334_1_1710) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1508 ec24948_3334_1_1710 Bool.false Bool.true (ec24948_3334_1_2631 g a A)

theorem ec24948_3334_1_2639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_926 g) ec24948_3334_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1099 ec24948_3334_1_919) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2419 g a A (ec24948_3334_1_2521 g a A)

theorem ec24948_3334_1_2641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_881 ec24948_3334_1_1224) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2638 g a A (ec24948_3334_1_1891 g)

theorem ec24948_3334_1_2646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 24)) ec24948_3334_1_1490) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1490 Bool.true (nat_lit 24) (ec24948_3334_1_2641 g a A)

theorem ec24948_3334_1_2650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1612 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1509 ec24948_3334_1_1612) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1509 ec24948_3334_1_1612 Bool.true Bool.false (ec24948_3334_1_2646 g a A)

theorem ec24948_3334_1_2658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1529 ec24948_3334_1_1108) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2654 g a A (ec24948_3334_1_1928 g)

theorem ec24948_3334_1_2659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_198) (Nat.add ec24948_3334_1_1023 ec24948_3334_1_931) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2468 g a A (ec24948_3334_1_2534 g a A)

theorem ec24948_3334_1_2663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1631) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1631 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2658 g a A)

theorem ec24948_3334_1_2664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_668 ec24948_3334_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_922 ec24948_3334_1_998) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2547 g a A (ec24948_3334_1_2467 g a A)

theorem ec24948_3334_1_2665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_922 ec24948_3334_1_998) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2664 g a A ec24948_3334_1_1043

theorem ec24948_3334_1_2668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 1125899906155429232639)) ec24948_3334_1_1339) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1339 Bool.false (nat_lit 1125899906155429232639) (ec24948_3334_1_2665 g a A)

theorem ec24948_3334_1_2672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198) (Nat.add ec24948_3334_1_965 ec24948_3334_1_931) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2499 g a A (ec24948_3334_1_2534 g a A)

theorem ec24948_3334_1_2673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1477 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1357 ec24948_3334_1_1477) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1357 ec24948_3334_1_1477 Bool.false Bool.false (ec24948_3334_1_2668 g a A)

theorem ec24948_3334_1_2676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT ec24948_3334_1_538 ec24948_3334_1_217 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_947 ec24948_3334_1_928) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2537 g a A (ec24948_3334_1_2535 g a A)

theorem ec24948_3334_1_2677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_947 ec24948_3334_1_928) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2676 g a A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec24948_3334_1_2679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 562949953421311)) ec24948_3334_1_1323) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1323 Bool.true (nat_lit 562949953421311) (ec24948_3334_1_2677 g a A)

theorem ec24948_3334_1_2687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1262 ec24948_3334_1_1324) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2013 g a A (ec24948_3334_1_2672 g a A)

theorem ec24948_3334_1_2688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1262 ec24948_3334_1_1324) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2687 g a A (ec24948_3334_1_1891 g)

theorem ec24948_3334_1_2689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1476 ec24948_3334_1_1599) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2611 g a A (ec24948_3334_1_2376 g a A)

theorem ec24948_3334_1_2690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 171798691839)) ec24948_3334_1_1604) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1604 Bool.true (nat_lit 171798691839) (ec24948_3334_1_2688 g a A)

theorem ec24948_3334_1_2692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_85 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_198) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1194 ec24948_3334_1_1353) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2255 g a A (ec24948_3334_1_2659 g a A)

theorem ec24948_3334_1_2693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1194 ec24948_3334_1_1353) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2692 g a A ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)).2.1 (ec24948_3334_1_1893 g))

theorem ec24948_3334_1_2694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 171798691839)) ec24948_3334_1_1591) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1591 Bool.true (nat_lit 171798691839) (ec24948_3334_1_2693 g a A)

theorem ec24948_3334_1_2696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1595 ec24948_3334_1_1633) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1595 ec24948_3334_1_1633 Bool.true Bool.false (ec24948_3334_1_2694 g a A)

theorem ec24948_3334_1_2698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1509 ec24948_3334_1_1612) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2650 g a A (ec24948_3334_1_2404 g a A)

theorem ec24948_3334_1_2699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1099 ec24948_3334_1_919) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2639 g a A (ec24948_3334_1_2452 g)

theorem ec24948_3334_1_2700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 4)) ec24948_3334_1_1416) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1416 Bool.true (nat_lit 4) (ec24948_3334_1_2699 g a A)

theorem ec24948_3334_1_2701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1549 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1427 ec24948_3334_1_1549) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1427 ec24948_3334_1_1549 Bool.true Bool.true (ec24948_3334_1_2700 g a A)

theorem ec24948_3334_1_2702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1277 ec24948_3334_1_1606) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2493 g a A (ec24948_3334_1_2629 g a A)

theorem ec24948_3334_1_2709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1679 ec24948_3334_1_1608) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2381 g a A (ec24948_3334_1_2690 g a A)

theorem ec24948_3334_1_2711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_955 ec24948_3334_1_1326) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2561 g a A (ec24948_3334_1_2679 g a A)

theorem ec24948_3334_1_2716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1357 ec24948_3334_1_1477) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2673 g a A (ec24948_3334_1_2610 g a A)

theorem ec24948_3334_1_2718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1479 ec24948_3334_1_1696) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2600 g a A (ec24948_3334_1_2689 g a A)

theorem ec24948_3334_1_2719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1756 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1743 ec24948_3334_1_1756) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1743 ec24948_3334_1_1756 Bool.true Bool.true (ec24948_3334_1_2718 g a A)

theorem ec24948_3334_1_2725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1508 ec24948_3334_1_1710) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2637 g a A (ec24948_3334_1_2698 g a A)

theorem ec24948_3334_1_2730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1762 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1754 ec24948_3334_1_1762) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1754 ec24948_3334_1_1762 Bool.true Bool.true (ec24948_3334_1_2725 g a A)

theorem ec24948_3334_1_2731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1463 ec24948_3334_1_1686) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2626 g a A (ec24948_3334_1_2702 g a A)

theorem ec24948_3334_1_2732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1802 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1733 ec24948_3334_1_1802) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1733 ec24948_3334_1_1802 Bool.true Bool.false (ec24948_3334_1_2731 g a A)

theorem ec24948_3334_1_2733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1595 ec24948_3334_1_1633) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2696 g a A (ec24948_3334_1_2663 g a A)

theorem ec24948_3334_1_2734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1718 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1730 ec24948_3334_1_1718) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1730 ec24948_3334_1_1718 Bool.true Bool.true (ec24948_3334_1_2733 g a A)

theorem ec24948_3334_1_2739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1694 ec24948_3334_1_1751) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2680 g a A (ec24948_3334_1_2709 g a A)

theorem ec24948_3334_1_2743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1427 ec24948_3334_1_1549) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2701 g a A (ec24948_3334_1_2711 g a A)

theorem ec24948_3334_1_2744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1741 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1682 ec24948_3334_1_1741) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1682 ec24948_3334_1_1741 Bool.true Bool.false (ec24948_3334_1_2743 g a A)

theorem ec24948_3334_1_2745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1654 ec24948_3334_1_1648) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2713 g a A (ec24948_3334_1_2716 g a A)

theorem ec24948_3334_1_2746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1786 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1758 ec24948_3334_1_1786) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1758 ec24948_3334_1_1786 Bool.false Bool.false (ec24948_3334_1_2745 g a A)

theorem ec24948_3334_1_2748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1733 ec24948_3334_1_1802) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2732 g a A (ec24948_3334_1_2736 g a A)

theorem ec24948_3334_1_2749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1919 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1864 ec24948_3334_1_1919) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1864 ec24948_3334_1_1919 Bool.true Bool.true (ec24948_3334_1_2748 g a A)

theorem ec24948_3334_1_2750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1773 ec24948_3334_1_1808) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2738 g a A (ec24948_3334_1_2739 g a A)

theorem ec24948_3334_1_2751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1922 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1897 ec24948_3334_1_1922) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1897 ec24948_3334_1_1922 Bool.true Bool.true (ec24948_3334_1_2750 g a A)

theorem ec24948_3334_1_2754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1758 ec24948_3334_1_1786) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2746 g a A (ec24948_3334_1_2735 g a A)

theorem ec24948_3334_1_2755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1682 ec24948_3334_1_1741) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_2744 g a A (ec24948_3334_1_2747 g a A hAC)

theorem ec24948_3334_1_2756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1801 ec24948_3334_1_1861) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1801 ec24948_3334_1_1861 Bool.true Bool.false (ec24948_3334_1_2755 g a A hAC)

theorem ec24948_3334_1_2757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1801 ec24948_3334_1_1861) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_2756 g a A hAC (ec24948_3334_1_2754 g a A)

theorem ec24948_3334_1_2758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1929 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1924 ec24948_3334_1_1929) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1924 ec24948_3334_1_1929 Bool.true Bool.true (ec24948_3334_1_2757 g a A hAC)

theorem ec24948_3334_1_2771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_1114 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g))) ↦ ec24948_3334_1_2300 g a A (ec24948_3334_1_2753 g a A (ec24948_3334_1_2723 g a A (ec24948_3334_1_2730 g a A (ec24948_3334_1_1873 g a A ec24948_3334_1_1514 ec24948_3334_1_1716 Bool.true Bool.true (ec24948_3334_1_2766 g a A ec24948_3334_1_1507 Bool.true (nat_lit 1638399) (ec24948_3334_1_2169 g a A (ec24948_3334_1_2768 g a A h))) (ec24948_3334_1_2523 g a A (ec24948_3334_1_2766 g a A ec24948_3334_1_1571 Bool.true (nat_lit 24) (ec24948_3334_1_2568 g a A (ec24948_3334_1_2770 g a A h))))))))

theorem ec24948_3334_1_2772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A) (Nat.add ec24948_3334_1_1924 ec24948_3334_1_1929) (ec24948_3334_1_2758 g a A hAC (ec24948_3334_1_2751 g a A (ec24948_3334_1_2762 g a A ec24948_3334_1_1809 ec24948_3334_1_1826 Bool.true Bool.true (ec24948_3334_1_2734 g a A (ec24948_3334_1_2762 g a A ec24948_3334_1_1556 ec24948_3334_1_1622 Bool.true Bool.false (ec24948_3334_1_2765 g a A ec24948_3334_1_1554 Bool.true (nat_lit 11258999068426239) (ec24948_3334_1_2429 g a A (ec24948_3334_1_2768 g a A h))) (ec24948_3334_1_2685 g a A))) (ec24948_3334_1_2762 g a A ec24948_3334_1_1745 ec24948_3334_1_1753 Bool.false Bool.true (ec24948_3334_1_2614 g a A (ec24948_3334_1_2765 g a A ec24948_3334_1_1635 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2619 g a A (ec24948_3334_1_131 (nat_lit 1) (ec24948_3334_1_2761 g a A) (ec24948_3334_1_1256 g a A) (ec24948_3334_1_2769 g a A h) (ec24948_3334_1_2350 g a A (ec24948_3334_1_2749 g a A (ec24948_3334_1_2706 g a A (ec24948_3334_1_2719 g a A (ec24948_3334_1_1853 g a A ec24948_3334_1_1475 ec24948_3334_1_1714 Bool.true Bool.true (ec24948_3334_1_2760 g a A ec24948_3334_1_1467 Bool.true (nat_lit 1638399) (ec24948_3334_1_2132 g a A (ec24948_3334_1_2768 g a A h))) (ec24948_3334_1_2484 g a A (ec24948_3334_1_2760 g a A ec24948_3334_1_1557 Bool.true (nat_lit 24) (ec24948_3334_1_2533 g a A (ec24948_3334_1_2770 g a A h))))))))))))) (ec24948_3334_1_2762 g a A ec24948_3334_1_1658 ec24948_3334_1_1637 Bool.false Bool.true (ec24948_3334_1_2765 g a A ec24948_3334_1_1653 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2574 g a A ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec24948_3334_1_1209 g a A) (ec24948_3334_1_2764 g a A) Bool.false (nat_lit 2) (nat_lit 1) (ec24948_3334_1_1203 g a A) (@Eq.refl.{1} Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24948_3334_1_2764 g a A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_3334_1_2764 g a A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_3334_1_2759 g a A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec24948_3334_1_2763 g a A).2.2.2.2.1 (ec24948_3334_1_1893 g)) (ec24948_3334_1_2771 g a A h)))))) (ec24948_3334_1_2765 g a A ec24948_3334_1_1636 Bool.true (nat_lit 171798691839) (ec24948_3334_1_2632 g a A ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec24948_3334_1_2764 g a A)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt (ec24948_3334_1_2764 g a A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec24948_3334_1_2764 g a A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_3334_1_2759 g a A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec24948_3334_1_2763 g a A).1 (ec24948_3334_1_1890 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_2759 g a A) (ec24948_3334_1_2771 g a A h)))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_3334_1_2773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g)) (ec24948_3334_1_2772 g a A hAC)

theorem ec24948_3334_1_2774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → ∀ {a_1 : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) a_1 → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a_1 (ec24948_3334_1_1141 g a A)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a_1 (ec24948_3334_1_693 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ @Mathlib.Tactic.LinearCombination.mul_const_le.{0} Real (ec24948_3334_1_1141 g a A) (ec24948_3334_1_693 g) Real.semiring Real.partialOrder Real.instIsOrderedRing (ec24948_3334_1_2773 g a A hAC)

theorem ec24948_3334_1_2775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (ec24948_3334_1_288 T) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_3334_1_288 T) (ec24948_3334_1_1141 g a A)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_3334_1_288 T) (ec24948_3334_1_693 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ @ec24948_3334_1_2774 g a A hAC (ec24948_3334_1_288 T)

theorem ec24948_3334_1_2776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_3334_1_288 T) (ec24948_3334_1_1141 g a A)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_3334_1_288 T) (ec24948_3334_1_693 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_2775 g T a A hAC (@ec24948_3334_1_0 ec24948_3334_1_484 (ec24948_3334_1_288 T) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec24948_3334_1_28) ec24948_3334_1_484 (ec24948_3334_1_288 T)) (@LT.lt.{0} Nat instLTNat ec24948_3334_1_103 T) (@Nat.cast_pos'.{0} Real ec24948_3334_1_123 Real.partialOrder ec24948_3334_1_128 Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec24948_3334_1_123 (@FloorSemiring.instCharZero.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) Real.partialOrder ec24948_3334_1_101)) T) hT))

theorem ec24948_3334_1_2777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @Eq.{1} Real (ec24948_3334_1_1233 g T a A) (ec24948_3334_1_974 g T a A) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_3334_1_1253 g T a A) (ec24948_3334_1_1233 g T a A)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_3334_1_907 g T) (ec24948_3334_1_974 g T a A)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ @Mathlib.Tactic.LinearCombination.add_le_eq.{0} Real (ec24948_3334_1_1253 g T a A) (ec24948_3334_1_1233 g T a A) (ec24948_3334_1_907 g T) (ec24948_3334_1_974 g T a A) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedAddMonoid (ec24948_3334_1_2776 g T hT a A hAC)

theorem ec24948_3334_1_2778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_3334_1_1253 g T a A) (ec24948_3334_1_1233 g T a A)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_3334_1_907 g T) (ec24948_3334_1_974 g T a A)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_2777 g T hT a A hAC (@Mathlib.Tactic.LinearCombination.mul_const_eq.{0} Real (ec24948_3334_1_745 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) Real.instMul (@div_mul_cancel₀.{0} Real ec24948_3334_1_189 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@LT.lt.ne'.{0} Real Real.instPreorder (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_143 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_pos g))) (ec24948_3334_1_898 g T a A))

theorem ec24948_3334_1_2779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_3334_1_1331 g T a A) (ec24948_3334_1_1376 g T a A)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_3334_1_719 g T a A) (ec24948_3334_1_1589 g T a A)) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec24948_3334_1_1331 g T a A) (ec24948_3334_1_719 g T a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ @Mathlib.Tactic.LinearCombination.le_of_le.{0} Real (ec24948_3334_1_1589 g T a A) (ec24948_3334_1_1331 g T a A) (ec24948_3334_1_1376 g T a A) (ec24948_3334_1_719 g T a A) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedCancelAddMonoid (ec24948_3334_1_2778 g T hT a A hAC)

theorem ec24948_3334_1_2780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec24948_3334_1_1331 g T a A) (ec24948_3334_1_719 g T a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_2779 g T hT a A hAC (ec24948_3334_1_2729 g T a A)

theorem ec24948_3334_1_2781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (ec24948_3334_1_1334 g T a A) (ec24948_3334_1_725 g T a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ @Iff.mpr (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1334 g T a A) (ec24948_3334_1_725 g T a A)) (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1331 g T a A) (ec24948_3334_1_719 g T a A)) (@Real.exp_le_exp (ec24948_3334_1_1331 g T a A) (ec24948_3334_1_719 g T a A)) (ec24948_3334_1_2780 g T hT a A hAC)

theorem ec24948_3334_1_2782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → ∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec24948_3334_1_691 g T a b) (ec24948_3334_1_725 g T a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (A : Real) (hA : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) ↦ ec24948_3334_1_2212 g T hT a A hA b (ec24948_3334_1_2781 g T hT a A hAC)

theorem ec24948_3334_1_2783 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → ∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec24948_3334_1_169 (ec24948_3334_1_212 g T a b c)) (ec24948_3334_1_725 g T a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (A : Real) (hA : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @ec24948_3334_1_2 (ec24948_3334_1_169 (ec24948_3334_1_212 g T a b c)) (ec24948_3334_1_691 g T a b) (ec24948_3334_1_725 g T a A) (@Finset.single_le_sum.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Real Real.instAddCommMonoid Real.instPreorder (ec24948_3334_1_487 g T a b) (ec24948_3334_1_434 g T) ec24948_3334_1_128 (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (a_1 : @Membership.mem.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T)) (@SetLike.instMembership.{0, 0} (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (@Finset.instSetLike.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T))) (ec24948_3334_1_434 g T) i) ↦ @norm_nonneg.{0} Int (@SeminormedAddCommGroup.toSeminormedAddGroup.{0} Int (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Int (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Int (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Int (@NormedCommRing.toSeminormedCommRing.{0} Int Int.instNormedCommRing))))) (ec24948_3334_1_186 g T a b i)) c (@Finset.mem_univ.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) (ec24948_3334_1_345 g T) c)) (ec24948_3334_1_2782 g T hT a A hA hAC b)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma target_bound (hT : 0 < T)
    (a : Bool) {A : ℝ} (hA : ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K) (hAC : A ≤ g.C)
    (b : g.Row T) (c : g.Deep T) :
    |(g.full T g.z₀ a b c : ℝ)| ≤ exp ((A + g.rate a + g.margin) * T * g.H) := by
  exact (@Eq.mpr (@LE.le Real Real.instLE (ec24948_3334_1_429 g T a b c) (ec24948_3334_1_725 g T a A)) (@LE.le Real Real.instLE (ec24948_3334_1_395 g T a b c) (ec24948_3334_1_725 g T a A)) (@id (@Eq Prop (@LE.le Real Real.instLE (ec24948_3334_1_429 g T a b c) (ec24948_3334_1_725 g T a A)) (@LE.le Real Real.instLE (ec24948_3334_1_395 g T a b c) (ec24948_3334_1_725 g T a A))) (@ec24948_3334_1_11 (ec24948_3334_1_429 g T a b c) (ec24948_3334_1_395 g T a b c) (fun (_a : Real) ↦ @LE.le Real Real.instLE _a (ec24948_3334_1_725 g T a A)) (@Eq.symm Real (ec24948_3334_1_395 g T a b c) (ec24948_3334_1_429 g T a b c) (Int.norm_eq_abs (ec24948_3334_1_212 g T a b c))))) (ec24948_3334_1_2783 g T hT a A hA hAC b c))

theorem ec24948_4418_1_1586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_596 g) (ec24948_4418_1_116 T))) (Nat.add ec24948_4418_1_970 ec24948_4418_1_979) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1475 g T a (ec24948_4418_1_596 g) (ec24948_4418_1_116 T) ec24948_4418_1_970 ec24948_4418_1_979 (ec24948_4418_1_1468 g T a ec24948_4418_1_628 (ec24948_4418_1_596 g) (ec24948_4418_1_1459 g T a) (ec24948_4418_1_1524 g T a)) (ec24948_4418_1_1468 g T a ec24948_4418_1_644 (ec24948_4418_1_116 T) (ec24948_4418_1_1463 g T a) (ec24948_4418_1_1470 g T a))

theorem ec24948_4418_1_1602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_339 g T))) (Nat.mul (nat_lit 2) ec24948_4418_1_959) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1479 g T a (ec24948_4418_1_339 g T) ec24948_4418_1_959 (nat_lit 2) (ec24948_4418_1_1568 g T a)

theorem ec24948_4418_1_1604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_1207 g T a) ec24948_4418_1_963 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_339 g T) (ec24948_4418_1_1207 g T a)) (Nat.add ec24948_4418_1_954 ec24948_4418_1_963) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1476 g T a (ec24948_4418_1_339 g T) (ec24948_4418_1_1207 g T a) ec24948_4418_1_954 ec24948_4418_1_963 (ec24948_4418_1_1569 g T a)

theorem ec24948_4418_1_1625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_718 g T) ec24948_4418_1_912 → @Eq.{1} Real (ec24948_4418_1_718 g T) (ec24948_4418_1_674 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1210 ec24948_4418_1_912) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1482 g T a (ec24948_4418_1_674 g T) (ec24948_4418_1_718 g T) ec24948_4418_1_1210 ec24948_4418_1_912 (ec24948_4418_1_1586 g T a)

theorem ec24948_4418_1_1632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_773 g T) ec24948_4418_1_858 → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_387 g T) (ec24948_4418_1_773 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_966 ec24948_4418_1_858) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1481 g T a (ec24948_4418_1_387 g T) (ec24948_4418_1_773 g T) ec24948_4418_1_966 ec24948_4418_1_858 (ec24948_4418_1_1602 g T a)

theorem ec24948_4418_1_1717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1106 ec24948_4418_1_1256) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1106 ec24948_4418_1_1256 Bool.false Bool.false (ec24948_4418_1_1706 g T)

theorem ec24948_4418_1_1725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_747 g) ec24948_4418_1_879 → @Eq.{1} Real (ec24948_4418_1_747 g) (ec24948_4418_1_723 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_891 ec24948_4418_1_879) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1482 g T a (ec24948_4418_1_723 g) (ec24948_4418_1_747 g) ec24948_4418_1_891 ec24948_4418_1_879 (ec24948_4418_1_1711 g T a)

theorem ec24948_4418_1_1727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_339 g T) (ec24948_4418_1_1207 g T a)) (Nat.add ec24948_4418_1_954 ec24948_4418_1_963) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1604 g T a (ec24948_4418_1_1469 g T a ec24948_4418_1_607 (ec24948_4418_1_1207 g T a) (ec24948_4418_1_1454 g T a) (ec24948_4418_1_1533 g T a))

theorem ec24948_4418_1_1746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_72 g) ec24948_4418_1_936 → @LE.le.{0} Real Real.instLE (ec24948_4418_1_747 g) (ec24948_4418_1_72 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_881 ec24948_4418_1_936) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1474 g T a (ec24948_4418_1_747 g) (ec24948_4418_1_72 g) ec24948_4418_1_881 ec24948_4418_1_936 (ec24948_4418_1_1731 g T a)

theorem ec24948_4418_1_1769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_1237 g T a) ec24948_4418_1_1201 → @Eq.{1} Real (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1237 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_875 ec24948_4418_1_1201) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_4418_1_1472 g T a) (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1237 g T a) ec24948_4418_1_875 ec24948_4418_1_1201 (ec24948_4418_1_1752 g T a)

theorem ec24948_4418_1_1791 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 300) ec24948_4418_1_844) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1477 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_844 (nat_lit 300) (ec24948_4418_1_1785 g T a)

theorem ec24948_4418_1_1792 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 100000) ec24948_4418_1_842) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1479 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_842 (nat_lit 100000) (ec24948_4418_1_1784 g T a)

theorem ec24948_4418_1_1802 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_718 g T) (ec24948_4418_1_674 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1210 ec24948_4418_1_912) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1625 g T a (ec24948_4418_1_1658 g T a)

theorem ec24948_4418_1_1803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1210 ec24948_4418_1_912) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1802 g T a (ec24948_4418_1_1232 g T hT)

theorem ec24948_4418_1_1812 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_65 g))) ec24948_4418_1_857 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_4418_1_1472 g T a) (ec24948_4418_1_65 g) ec24948_4418_1_857 (ec24948_4418_1_1791 g T a)

theorem ec24948_4418_1_1814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_723 g) ec24948_4418_1_892 → @Eq.{1} Real (ec24948_4418_1_723 g) (ec24948_4418_1_71 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_864 ec24948_4418_1_892) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1482 g T a (ec24948_4418_1_71 g) (ec24948_4418_1_723 g) ec24948_4418_1_864 ec24948_4418_1_892 (ec24948_4418_1_1792 g T a)

theorem ec24948_4418_1_1825 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1289) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1289 Bool.false (nat_lit 65535) (ec24948_4418_1_1803 g T hT a)

theorem ec24948_4418_1_1830 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_553 g) ec24948_4418_1_730 → @Eq.{1} Real (ec24948_4418_1_553 g) (ec24948_4418_1_107 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_857 ec24948_4418_1_730) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1482 g T a (ec24948_4418_1_107 g) (ec24948_4418_1_553 g) ec24948_4418_1_857 ec24948_4418_1_730 (ec24948_4418_1_1812 g T a)

theorem ec24948_4418_1_1831 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_844 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_788 ec24948_4418_1_844) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1474 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_788 ec24948_4418_1_844 (ec24948_4418_1_1816 g T a)

theorem ec24948_4418_1_1849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_792 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_779 ec24948_4418_1_792) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1474 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_779 ec24948_4418_1_792 (ec24948_4418_1_1833 g T a)

theorem ec24948_4418_1_1860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_759 → @LE.le.{0} Real Real.instLE ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_770 ec24948_4418_1_759) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1474 g T a ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_770 ec24948_4418_1_759 (ec24948_4418_1_1850 g T a)

theorem ec24948_4418_1_1875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_782 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_756 ec24948_4418_1_782) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1474 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_756 ec24948_4418_1_782 (ec24948_4418_1_1858 g T a)

theorem ec24948_4418_1_1902 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_917 ec24948_4418_1_1007) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1862 g T ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1491 g)))

theorem ec24948_4418_1_1907 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_747 g) (ec24948_4418_1_72 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_881 ec24948_4418_1_936) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1746 g T a (ec24948_4418_1_1623 g T a)

theorem ec24948_4418_1_1909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_881 ec24948_4418_1_936) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1907 g T a (ec24948_4418_1_1044 g)

theorem ec24948_4418_1_1910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 24)) ec24948_4418_1_1211) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1211 Bool.true (nat_lit 24) (ec24948_4418_1_1902 g T)

theorem ec24948_4418_1_1914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (ec24948_4418_1_596 g) ec24948_4418_1_969 → @Eq.{1} Real (ec24948_4418_1_596 g) (ec24948_4418_1_553 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_734 ec24948_4418_1_969) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1482 g T a (ec24948_4418_1_553 g) (ec24948_4418_1_596 g) ec24948_4418_1_734 ec24948_4418_1_969 (ec24948_4418_1_1872 g T a)

theorem ec24948_4418_1_1916 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_689 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1214 ec24948_4418_1_689) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1214 ec24948_4418_1_689 Bool.true Bool.true (ec24948_4418_1_1910 g T)

theorem ec24948_4418_1_1917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1170) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1170 Bool.false (nat_lit 65535) (ec24948_4418_1_1909 g T a)

theorem ec24948_4418_1_1924 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_387 g T) (ec24948_4418_1_773 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_966 ec24948_4418_1_858) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1632 g T a (ec24948_4418_1_1767 g T a)

theorem ec24948_4418_1_1928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_4418_1_121)) (Nat.mul (nat_lit 10000000000) ec24948_4418_1_698) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1479 g T a ec24948_4418_1_121 ec24948_4418_1_698 (nat_lit 10000000000) (ec24948_4418_1_1919 g T a)

theorem ec24948_4418_1_1930 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1175 ec24948_4418_1_1293) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1175 ec24948_4418_1_1293 Bool.false Bool.false (ec24948_4418_1_1917 g T a)

theorem ec24948_4418_1_1938 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) ec24948_4418_1_610 ec24948_4418_1_767 → @Eq.{1} Real ec24948_4418_1_610 ec24948_4418_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_708 ec24948_4418_1_767) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1482 g T a ec24948_4418_1_192 ec24948_4418_1_610 ec24948_4418_1_708 ec24948_4418_1_767 (ec24948_4418_1_1928 g T a)

theorem ec24948_4418_1_1939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1106 ec24948_4418_1_1256) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1717 g T (ec24948_4418_1_1721 g T hT)

theorem ec24948_4418_1_1947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1350 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1329 ec24948_4418_1_1350) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1329 ec24948_4418_1_1350 Bool.false Bool.false (ec24948_4418_1_1939 g T hT)

theorem ec24948_4418_1_1949 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_747 g) (ec24948_4418_1_723 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_891 ec24948_4418_1_879) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1725 g T a (ec24948_4418_1_1729 g T a)

theorem ec24948_4418_1_1950 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_891 ec24948_4418_1_879) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1949 g T a (ec24948_4418_1_728 g)

theorem ec24948_4418_1_1953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_596 g) (ec24948_4418_1_553 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_734 ec24948_4418_1_969) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1914 g T a (ec24948_4418_1_1469 g T a ec24948_4418_1_628 (ec24948_4418_1_596 g) (ec24948_4418_1_1459 g T a) (ec24948_4418_1_1524 g T a))

theorem ec24948_4418_1_1954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_734 ec24948_4418_1_969) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1953 g T a (ec24948_4418_1_573 g)

theorem ec24948_4418_1_1959 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1149) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1149 Bool.false (nat_lit 65535) (ec24948_4418_1_1950 g T a)

theorem ec24948_4418_1_1960 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1133) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1133 Bool.false (nat_lit 65535) (ec24948_4418_1_1954 g T a)

theorem ec24948_4418_1_1962 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1279 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1166 ec24948_4418_1_1279) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1166 ec24948_4418_1_1279 Bool.false Bool.false (ec24948_4418_1_1959 g T a)

theorem ec24948_4418_1_1967 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1237 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_875 ec24948_4418_1_1201) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1769 g T a (ec24948_4418_1_1727 g T a)

theorem ec24948_4418_1_1968 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_875 ec24948_4418_1_1201) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1967 g T a (ec24948_4418_1_1238 g T a)

theorem ec24948_4418_1_1976 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 1)) ec24948_4418_1_1277) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1277 Bool.false (nat_lit 1) (ec24948_4418_1_1968 g T a)

theorem ec24948_4418_1_1977 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_723 g) (ec24948_4418_1_71 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_864 ec24948_4418_1_892) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1814 g T a (ec24948_4418_1_1713 g T a)

theorem ec24948_4418_1_1978 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_864 ec24948_4418_1_892) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1977 g T a (ec24948_4418_1_1114 g)

theorem ec24948_4418_1_1988 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1140) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1140 Bool.false (nat_lit 65535) (ec24948_4418_1_1978 g T a)

theorem ec24948_4418_1_1992 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1143 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1148 ec24948_4418_1_1143) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1148 ec24948_4418_1_1143 Bool.false Bool.false (ec24948_4418_1_1988 g T a)

theorem ec24948_4418_1_2009 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1214 ec24948_4418_1_689) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1916 g T (ec24948_4418_1_1704 g T)

theorem ec24948_4418_1_2011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1266 ec24948_4418_1_1243) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1266 ec24948_4418_1_1243 Bool.true Bool.true (ec24948_4418_1_2009 g T)

theorem ec24948_4418_1_2017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_788 ec24948_4418_1_844) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1831 g T a (ec24948_4418_1_1785 g T a)

theorem ec24948_4418_1_2018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_788 ec24948_4418_1_844) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2017 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec24948_4418_1_2022 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 6533939199)) ec24948_4418_1_1103) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1103 Bool.false (nat_lit 6533939199) (ec24948_4418_1_2018 g T a)

theorem ec24948_4418_1_2037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_779 ec24948_4418_1_792) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1849 g T a (ec24948_4418_1_1817 g T a)

theorem ec24948_4418_1_2038 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_779 ec24948_4418_1_792) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2037 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.KR_order g)

theorem ec24948_4418_1_2044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 6533939199)) ec24948_4418_1_1091) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1091 Bool.false (nat_lit 6533939199) (ec24948_4418_1_2038 g T a)

theorem ec24948_4418_1_2046 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1104 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1100 ec24948_4418_1_1104) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1100 ec24948_4418_1_1104 Bool.false Bool.false (ec24948_4418_1_2044 g T a)

theorem ec24948_4418_1_2053 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_553 g) (ec24948_4418_1_107 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_857 ec24948_4418_1_730) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1830 g T a (ec24948_4418_1_1873 g T a)

theorem ec24948_4418_1_2055 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_857 ec24948_4418_1_730) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2053 g T a (ec24948_4418_1_1015 g)

theorem ec24948_4418_1_2056 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_756 ec24948_4418_1_782) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1875 g T a (ec24948_4418_1_1834 g T a)

theorem ec24948_4418_1_2057 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_756 ec24948_4418_1_782) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2056 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

theorem ec24948_4418_1_2062 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1083) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1083 Bool.false (nat_lit 65535) (ec24948_4418_1_2055 g T a)

theorem ec24948_4418_1_2063 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 6533939199)) ec24948_4418_1_1067) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1067 Bool.false (nat_lit 6533939199) (ec24948_4418_1_2057 g T a)

theorem ec24948_4418_1_2064 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_770 ec24948_4418_1_759) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1860 g T a (ec24948_4418_1_1857 g T a)

theorem ec24948_4418_1_2065 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_770 ec24948_4418_1_759) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2064 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_4418_1_2075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1098 ec24948_4418_1_1347) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1098 ec24948_4418_1_1347 Bool.false Bool.false (ec24948_4418_1_2062 g T a)

theorem ec24948_4418_1_2076 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1175 ec24948_4418_1_1293) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1930 g T a (ec24948_4418_1_1825 g T hT a)

theorem ec24948_4418_1_2089 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec24948_4418_1_610 ec24948_4418_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_708 ec24948_4418_1_767) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1938 g T a (ec24948_4418_1_1851 g T a)

theorem ec24948_4418_1_2090 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_708 ec24948_4418_1_767) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2089 g T a ec24948_4418_1_956

theorem ec24948_4418_1_2092 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ (nat_lit 6533939199)) ec24948_4418_1_1041) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1473 g T a ec24948_4418_1_1041 Bool.false (nat_lit 6533939199) (ec24948_4418_1_2090 g T a)

theorem ec24948_4418_1_2097 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1052 ec24948_4418_1_1341) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1052 ec24948_4418_1_1341 Bool.false Bool.false (ec24948_4418_1_2092 g T a)

theorem ec24948_4418_1_2106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1329 ec24948_4418_1_1350) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1947 g T hT (ec24948_4418_1_1943 g T hT)

theorem ec24948_4418_1_2120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1166 ec24948_4418_1_1279) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1962 g T a (ec24948_4418_1_1976 g T a)

theorem ec24948_4418_1_2126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1148 ec24948_4418_1_1143) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1992 g T a (ec24948_4418_1_1960 g T a)

theorem ec24948_4418_1_2146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1266 ec24948_4418_1_1243) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_2011 g T (ec24948_4418_1_2054 g T)

theorem ec24948_4418_1_2147 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1100 ec24948_4418_1_1104) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2046 g T a (ec24948_4418_1_2022 g T a)

theorem ec24948_4418_1_2148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1351 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1349 ec24948_4418_1_1351) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1349 ec24948_4418_1_1351 Bool.true Bool.false (ec24948_4418_1_2146 g T)

theorem ec24948_4418_1_2151 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) ec24948_4418_1_1374 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1286 ec24948_4418_1_1374) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a ec24948_4418_1_1286 ec24948_4418_1_1374 Bool.false Bool.false (ec24948_4418_1_2147 g T a)

theorem ec24948_4418_1_2174 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1098 ec24948_4418_1_1347) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2075 g T a (ec24948_4418_1_2076 g T hT a)

theorem ec24948_4418_1_2202 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1052 ec24948_4418_1_1341) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2097 g T a (ec24948_4418_1_2120 g T a)

theorem ec24948_4418_1_2206 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1359 ec24948_4418_1_1417) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_2134 g T (ec24948_4418_1_2106 g T hT)

theorem ec24948_4418_1_2214 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1349 ec24948_4418_1_1351) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_2148 g T (ec24948_4418_1_2140 g T)

theorem ec24948_4418_1_2215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1438 ec24948_4418_1_1458 Bool.true Bool.false (ec24948_4418_1_2214 g T)

theorem ec24948_4418_1_2223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_1286 ec24948_4418_1_1374) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2151 g T a (ec24948_4418_1_2202 g T a)

theorem ec24948_4418_1_2233 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1438 ec24948_4418_1_1458) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_2215 g T (ec24948_4418_1_2206 g T hT)

theorem ec24948_4418_1_2235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_642 g T) (ec24948_4418_1_787 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1843 g T (ec24948_4418_1_2233 g T hT)

theorem ec24948_4418_1_2236 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_4418_1_773 g T) (ec24948_4418_1_387 g T) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_4418_1_773 g T) (ec24948_4418_1_387 g T)) (ec24948_4418_1_787 g T) (ec24948_4418_1_642 g T) (ec24948_4418_1_122 (ec24948_4418_1_773 g T) (ec24948_4418_1_339 g T) (ec24948_4418_1_1316 g T hT)) (ec24948_4418_1_2235 g T hT)

theorem ec24948_4418_1_2237 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_387 g T) (ec24948_4418_1_773 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24948_4418_1_773 g T) (ec24948_4418_1_387 g T) (ec24948_4418_1_2236 g T hT)

theorem ec24948_4418_1_2238 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1366 g T a) (Nat.add ec24948_4418_1_367 ec24948_4418_1_405) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1372 g T a (ec24948_4418_1_387 g T) (ec24948_4418_1_773 g T) ec24948_4418_1_367 ec24948_4418_1_405 (ec24948_4418_1_1371 g T a (ec24948_4418_1_339 g T) ec24948_4418_1_312 (nat_lit 2) (ec24948_4418_1_1368 g T a (nat_lit 1) (ec24948_4418_1_339 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec24948_4418_1_1519 g T a))) (ec24948_4418_1_1369 g T a ec24948_4418_1_88 (ec24948_4418_1_773 g T) (ec24948_4418_1_1251 g T a) (ec24948_4418_1_1465 g T a)) (ec24948_4418_1_2237 g T hT)

theorem ec24948_4418_1_2239 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1366 g T a) (Nat.add ec24948_4418_1_724 ec24948_4418_1_542) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1370 g T a ec24948_4418_1_724 ec24948_4418_1_542 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_1366 g T a) ec24948_4418_1_693 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_4418_1_1366 g T a) (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1237 g T a) ec24948_4418_1_411 ec24948_4418_1_511 (ec24948_4418_1_1368 g T a ec24948_4418_1_150 (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1295 g T a) (ec24948_4418_1_1367 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_4418_1_1366 g T a) (ec24948_4418_1_339 g T) (ec24948_4418_1_1207 g T a) ec24948_4418_1_290 ec24948_4418_1_351 (ec24948_4418_1_1369 g T a (nat_lit 1) (ec24948_4418_1_339 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec24948_4418_1_1519 g T a)) (ec24948_4418_1_1369 g T a ec24948_4418_1_42 (ec24948_4418_1_1207 g T a) (ec24948_4418_1_433 g T) (ec24948_4418_1_1498 g T a))) (ec24948_4418_1_1238 g T a))) (ec24948_4418_1_2238 g T hT a)

theorem ec24948_4418_1_2240 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add ec24948_4418_1_966 ec24948_4418_1_858) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1924 g T a (ec24948_4418_1_2237 g T hT)

@[reducible] noncomputable def ec24948_5067_1_173 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_5067_1_108

@[reducible] noncomputable def ec24948_5067_1_242 :
    Nat :=
  ec24948_5067_1_25 ec24948_5067_1_160

@[reducible] noncomputable def ec24948_5067_1_334 :
    Nat :=
  Nat.add ec24948_5067_1_173 ec24948_5067_1_169

theorem ec24948_5067_1_781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec24948_5067_1_405 g) (ec24948_5067_1_381 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_5067_1_405 g) (ec24948_5067_1_381 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2415872) ec24948_5067_1_100 (ec24948_5067_1_577 g) (Nat.add ec24948_5067_1_530 ec24948_5067_1_455) (ec24948_5067_1_611 g ec24948_5067_1_530 ec24948_5067_1_455 Bool.true Bool.true (ec24948_5067_1_768 g (ec24948_5067_1_609 g ec24948_5067_1_360 Bool.true (nat_lit 63) (ec24948_5067_1_612 g ec24948_5067_1_123 (ec24948_5067_1_427 g) ec24948_5067_1_196 ec24948_5067_1_274 (ec24948_5067_1_633 g (nat_lit 4675) (ec24948_5067_1_725 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5067_1_604 g) (ec24948_5067_1_416 g) ec24948_5067_1_215 (nat_lit 128) (ec24948_5067_1_608 g ec24948_5067_1_2 (ec24948_5067_1_416 g) ec24948_5067_1_204 (ec24948_5067_1_697 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 19724) ec24948_5067_1_105 (ec24948_5067_1_603 g) (Nat.add ec24948_5067_1_355 ec24948_5067_1_375) ec24948_5067_1_123 (ec24948_5067_1_427 g) (Nat.mul (nat_lit 4675) ec24948_5067_1_146) (Nat.mul (nat_lit 128) ec24948_5067_1_271) (ec24948_5067_1_619 g ec24948_5067_1_88 ec24948_5067_1_146 (nat_lit 4675) (ec24948_5067_1_617 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19724)) (ec24948_5067_1_720 g))) (ec24948_5067_1_620 g (ec24948_5067_1_416 g) ec24948_5067_1_271 (nat_lit 128) (ec24948_5067_1_613 g ec24948_5067_1_65 (ec24948_5067_1_416 g) (ec24948_5067_1_465 g) (ec24948_5067_1_614 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_5067_1_771 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5067_1_615 g) ec24948_5067_1_356 Bool.true (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5067_1_615 g) (ec24948_5067_1_390 g) (ec24948_5067_1_416 g) ec24948_5067_1_188 ec24948_5067_1_265 (ec24948_5067_1_613 g ec24948_5067_1_0 (ec24948_5067_1_390 g) ec24948_5067_1_222 (ec24948_5067_1_698 g)) (ec24948_5067_1_617 g ec24948_5067_1_65 (ec24948_5067_1_416 g) (ec24948_5067_1_465 g) (ec24948_5067_1_614 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec24948_5067_1_381 g) (ec24948_5067_1_408 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec24948_5067_1_405 g) (ec24948_5067_1_381 g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec24948_5067_1_71 (ec24948_5067_1_443 g) (Nat.add ec24948_5067_1_242 ec24948_5067_1_334) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5067_1_381 g) (nat_lit 0) (ec24948_5067_1_95 ec24948_5067_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_5067_1_468 g)) (ec24948_5067_1_469 g ec24948_5067_1_36 (ec24948_5067_1_381 g) (ec24948_5067_1_114 g) (ec24948_5067_1_467 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5067_1_468 g) ec24948_5067_1_242 ec24948_5067_1_334 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5067_1_468 g) ec24948_5067_1_160 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5067_1_468 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (nat_lit 0) ec24948_5067_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5067_1_468 g)) (ec24948_5067_1_471 g (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec24948_5067_1_651 g)) (ec24948_5067_1_735 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5067_1_468 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (ec24948_5067_1_381 g) ec24948_5067_1_173 ec24948_5067_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5067_1_468 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5067_1_108 (nat_lit 10) (ec24948_5067_1_469 g (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec24948_5067_1_651 g))) (ec24948_5067_1_471 g ec24948_5067_1_36 (ec24948_5067_1_381 g) (ec24948_5067_1_114 g) (ec24948_5067_1_467 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5067_1_381 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 10) (nat_lit 0) (ec24948_5067_1_368 g))))))))))))) (ec24948_5067_1_611 g ec24948_5067_1_282 ec24948_5067_1_377 Bool.true Bool.false (ec24948_5067_1_609 g ec24948_5067_1_190 Bool.true (nat_lit 587583) (ec24948_5067_1_612 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5067_1_88 (nat_lit 0) ec24948_5067_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5067_1_604 g)) (ec24948_5067_1_608 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2415872)) (ec24948_5067_1_718 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec24948_5067_1_609 g ec24948_5067_1_354 Bool.false (nat_lit 8191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_5067_1_604 g) (ec24948_5067_1_416 g) (ec24948_5067_1_349 g) ec24948_5067_1_210 ec24948_5067_1_255 (ec24948_5067_1_606 g ec24948_5067_1_2 (ec24948_5067_1_416 g) ec24948_5067_1_204 (ec24948_5067_1_697 g)) (ec24948_5067_1_608 g ec24948_5067_1_84 (ec24948_5067_1_349 g) (ec24948_5067_1_477 g) (ec24948_5067_1_607 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24948_5067_1_408 g) (ec24948_5067_1_341 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5067_1_408 g) (ec24948_5067_1_341 g) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_5067_1_88 (ec24948_5067_1_341 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_5067_1_782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec24948_5067_1_405 g) (ec24948_5067_1_381 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec24948_5067_1_405 g) (ec24948_5067_1_381 g)) (ec24948_5067_1_781 g)

theorem ec24948_5067_1_783 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec24948_5067_1_38 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5067_1_381 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @add_le_add.{0} Real Real.instAdd Real.instPreorder ec24948_5067_1_67 (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec24948_5067_1_38 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec24948_5067_1_381 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate_le g a) (ec24948_5067_1_782 g)

theorem ec24948_5067_1_784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) {a_1 : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) a_1 → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a_1 (ec24948_5067_1_237 g a)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a_1 (ec24948_5067_1_426 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @Mathlib.Tactic.LinearCombination.mul_const_le.{0} Real (ec24948_5067_1_237 g a) (ec24948_5067_1_426 g) Real.semiring Real.partialOrder Real.instIsOrderedRing (ec24948_5067_1_783 g a)

theorem ec24948_5067_1_785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (ec24948_5067_1_318 g T) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_5067_1_318 g T) (ec24948_5067_1_237 g a)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_5067_1_318 g T) (ec24948_5067_1_426 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec24948_5067_1_784 g a (ec24948_5067_1_318 g T)

theorem ec24948_5067_1_786 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_5067_1_318 g T) (ec24948_5067_1_237 g a)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec24948_5067_1_318 g T) (ec24948_5067_1_426 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_5067_1_785 g T a (@le_of_lt.{0} Real Real.instPreorder (ec24948_5067_1_12 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec24948_5067_1_45))) (ec24948_5067_1_318 g T) (@mul_pos.{0} Real ec24948_5067_1_45 (ec24948_5067_1_63 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5067_1_43 (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec24948_5067_1_43) (ec24948_5067_1_12 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec24948_5067_1_75)))))) (@Nat.cast.{0} Real ec24948_5067_1_111 T)) (@LT.lt.{0} Nat instLTNat ec24948_5067_1_74 T) (@Nat.cast_pos'.{0} Real ec24948_5067_1_75 Real.partialOrder ec24948_5067_1_67 Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec24948_5067_1_75 (@FloorSemiring.instCharZero.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing))) T) hT) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_pos g)))

theorem ec24948_5067_1_787 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_5067_1_452 g T a) (ec24948_5067_1_534 g T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_5067_1_532 g T) (ec24948_5067_1_442 g T a)) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec24948_5067_1_452 g T a) (ec24948_5067_1_532 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Mathlib.Tactic.LinearCombination.le_of_le.{0} Real (ec24948_5067_1_442 g T a) (ec24948_5067_1_452 g T a) (ec24948_5067_1_534 g T) (ec24948_5067_1_532 g T) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedCancelAddMonoid (ec24948_5067_1_786 g T hT a)

theorem ec24948_5067_1_788 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec24948_5067_1_452 g T a) (ec24948_5067_1_532 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_5067_1_787 g T hT a (ec24948_5067_1_780 g T a)

theorem ec24948_5067_1_789 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_5067_1_452 g T a) (ec24948_5067_1_432 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ (by (try delta OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height); exact (ec24948_5067_1_788 g T hT a))

theorem ec24948_5067_1_790 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_5067_1_453 g T a) (ec24948_5067_1_440 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Iff.mpr (@LE.le.{0} Real Real.instLE (ec24948_5067_1_453 g T a) (ec24948_5067_1_440 g T)) (@LE.le.{0} Real Real.instLE (ec24948_5067_1_452 g T a) (ec24948_5067_1_432 g T)) (@Real.exp_le_exp (ec24948_5067_1_452 g T a) (ec24948_5067_1_432 g T)) (ec24948_5067_1_789 g T hT a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma small_target (hT : 0 < T) (a : Bool) (b : g.Row T) (c : g.Deep T) :
    |(g.full T g.z₀ a b c : ℝ)| ≤ exp (3 * T * g.height) := by
  exact (@LE.le.trans Real Real.instPreorder (@abs Real Real.lattice Real.instAddGroup (@Int.cast Real Real.instIntCast (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) a b c))) (ec24948_5067_1_453 g T a) (ec24948_5067_1_440 g T) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.target_bound g T hT a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.q_deg g a) (@le_rfl Real Real.instPreorder (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) b c) (ec24948_5067_1_790 g T hT a))

@[reducible] noncomputable def ec24948_5651_1_596 :
    Nat :=
  ec24948_5651_1_590 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_607 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_18

@[reducible] noncomputable def ec24948_5651_1_610 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_596

@[reducible] noncomputable def ec24948_5651_1_619 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_120

@[reducible] noncomputable def ec24948_5651_1_620 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5651_1_607

@[reducible] noncomputable def ec24948_5651_1_624 :
    Nat :=
  ec24948_5651_1_62 ec24948_5651_1_610

@[reducible] noncomputable def ec24948_5651_1_628 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_144

@[reducible] noncomputable def ec24948_5651_1_639 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_180

@[reducible] noncomputable def ec24948_5651_1_656 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_252

@[reducible] noncomputable def ec24948_5651_1_662 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_284

@[reducible] noncomputable def ec24948_5651_1_671 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_298

@[reducible] noncomputable def ec24948_5651_1_678 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_315

@[reducible] noncomputable def ec24948_5651_1_684 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_351

@[reducible] noncomputable def ec24948_5651_1_698 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_380

@[reducible] noncomputable def ec24948_5651_1_704 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_389

@[reducible] noncomputable def ec24948_5651_1_716 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_411

@[reducible] noncomputable def ec24948_5651_1_719 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_421

@[reducible] noncomputable def ec24948_5651_1_727 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_437

@[reducible] noncomputable def ec24948_5651_1_734 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_445

@[reducible] noncomputable def ec24948_5651_1_743 :
    Nat :=
  Nat.mul (nat_lit 256) ec24948_5651_1_734

@[reducible] noncomputable def ec24948_5651_1_745 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_453

@[reducible] noncomputable def ec24948_5651_1_747 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_463

@[reducible] noncomputable def ec24948_5651_1_755 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_476

@[reducible] noncomputable def ec24948_5651_1_762 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_489

@[reducible] noncomputable def ec24948_5651_1_773 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_496

@[reducible] noncomputable def ec24948_5651_1_775 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_507

@[reducible] noncomputable def ec24948_5651_1_782 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_522

@[reducible] noncomputable def ec24948_5651_1_783 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_529

@[reducible] noncomputable def ec24948_5651_1_788 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_538

@[reducible] noncomputable def ec24948_5651_1_793 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_545

@[reducible] noncomputable def ec24948_5651_1_800 :
    Nat :=
  ec24948_5651_1_590 ec24948_5651_1_555

@[reducible] noncomputable def ec24948_5651_1_810 :
    Nat :=
  Nat.add ec24948_5651_1_594 ec24948_5651_1_607

@[reducible] noncomputable def ec24948_5651_1_813 :
    Nat :=
  ec24948_5651_1_62 ec24948_5651_1_810

@[reducible] noncomputable def ec24948_5651_1_819 :
    Nat :=
  Nat.add ec24948_5651_1_619 ec24948_5651_1_620

@[reducible] noncomputable def ec24948_5651_1_859 :
    Nat :=
  Nat.add ec24948_5651_1_656 ec24948_5651_1_662

@[reducible] noncomputable def ec24948_5651_1_866 :
    Nat :=
  Nat.add ec24948_5651_1_612 ec24948_5651_1_727

@[reducible] noncomputable def ec24948_5651_1_872 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1295)) ec24948_5651_1_866

@[reducible] noncomputable def ec24948_5651_1_874 :
    Nat :=
  Nat.add ec24948_5651_1_685 ec24948_5651_1_671

@[reducible] noncomputable def ec24948_5651_1_883 :
    Nat :=
  Nat.add ec24948_5651_1_682 ec24948_5651_1_678

@[reducible] noncomputable def ec24948_5651_1_884 :
    Nat :=
  Nat.add ec24948_5651_1_616 ec24948_5651_1_743

@[reducible] noncomputable def ec24948_5651_1_885 :
    Nat :=
  ec24948_5651_1_69 ec24948_5651_1_874

@[reducible] noncomputable def ec24948_5651_1_887 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_883

@[reducible] noncomputable def ec24948_5651_1_888 :
    Nat :=
  ec24948_5651_1_38 ec24948_5651_1_884

@[reducible] noncomputable def ec24948_5651_1_891 :
    Nat :=
  Nat.add ec24948_5651_1_706 ec24948_5651_1_684

@[reducible] noncomputable def ec24948_5651_1_893 :
    Nat :=
  Nat.add ec24948_5651_1_634 ec24948_5651_1_747

@[reducible] noncomputable def ec24948_5651_1_897 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_893

@[reducible] noncomputable def ec24948_5651_1_898 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_891

@[reducible] noncomputable def ec24948_5651_1_912 :
    Nat :=
  Nat.add ec24948_5651_1_628 ec24948_5651_1_783

@[reducible] noncomputable def ec24948_5651_1_916 :
    Nat :=
  Nat.add ec24948_5651_1_716 ec24948_5651_1_727

@[reducible] noncomputable def ec24948_5651_1_923 :
    Nat :=
  Nat.add ec24948_5651_1_771 ec24948_5651_1_678

@[reducible] noncomputable def ec24948_5651_1_926 :
    Nat :=
  Nat.add ec24948_5651_1_744 ec24948_5651_1_719

@[reducible] noncomputable def ec24948_5651_1_928 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_923

@[reducible] noncomputable def ec24948_5651_1_929 :
    Nat :=
  Nat.add ec24948_5651_1_773 ec24948_5651_1_698

@[reducible] noncomputable def ec24948_5651_1_931 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_926

@[reducible] noncomputable def ec24948_5651_1_933 :
    Nat :=
  Nat.add ec24948_5651_1_717 ec24948_5651_1_762

@[reducible] noncomputable def ec24948_5651_1_936 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_933

@[reducible] noncomputable def ec24948_5651_1_938 :
    Nat :=
  Nat.add ec24948_5651_1_670 ec24948_5651_1_800

@[reducible] noncomputable def ec24948_5651_1_940 :
    Nat :=
  ec24948_5651_1_69 ec24948_5651_1_938

@[reducible] noncomputable def ec24948_5651_1_955 :
    Nat :=
  Nat.add ec24948_5651_1_735 ec24948_5651_1_793

@[reducible] noncomputable def ec24948_5651_1_957 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_955

@[reducible] noncomputable def ec24948_5651_1_960 :
    Nat :=
  Nat.add ec24948_5651_1_643 ec24948_5651_1_859

@[reducible] noncomputable def ec24948_5651_1_964 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_960

@[reducible] noncomputable def ec24948_5651_1_965 :
    Nat :=
  Nat.add ec24948_5651_1_742 ec24948_5651_1_819

@[reducible] noncomputable def ec24948_5651_1_966 :
    Nat :=
  Nat.add ec24948_5651_1_806 ec24948_5651_1_782

@[reducible] noncomputable def ec24948_5651_1_967 :
    Nat :=
  Nat.add ec24948_5651_1_800 ec24948_5651_1_788

@[reducible] noncomputable def ec24948_5651_1_968 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_966

@[reducible] noncomputable def ec24948_5651_1_969 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_965

@[reducible] noncomputable def ec24948_5651_1_970 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_967

@[reducible] noncomputable def ec24948_5651_1_971 :
    Nat :=
  Nat.add ec24948_5651_1_614 ec24948_5651_1_912

@[reducible] noncomputable def ec24948_5651_1_973 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_971

@[reducible] noncomputable def ec24948_5651_1_975 :
    Nat :=
  Nat.add ec24948_5651_1_655 ec24948_5651_1_916

@[reducible] noncomputable def ec24948_5651_1_976 :
    Nat :=
  Nat.add ec24948_5651_1_627 ec24948_5651_1_929

@[reducible] noncomputable def ec24948_5651_1_978 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_975

@[reducible] noncomputable def ec24948_5651_1_979 :
    Nat :=
  Nat.add ec24948_5651_1_930 ec24948_5651_1_639

@[reducible] noncomputable def ec24948_5651_1_980 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_976

@[reducible] noncomputable def ec24948_5651_1_981 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_979

@[reducible] noncomputable def ec24948_5651_1_984 :
    Nat :=
  Nat.add ec24948_5651_1_624 ec24948_5651_1_940

@[reducible] noncomputable def ec24948_5651_1_987 :
    Nat :=
  Nat.add ec24948_5651_1_924 ec24948_5651_1_704

@[reducible] noncomputable def ec24948_5651_1_988 :
    Nat :=
  ec24948_5651_1_36 ec24948_5651_1_987

@[reducible] noncomputable def ec24948_5651_1_990 :
    Nat :=
  Nat.add ec24948_5651_1_932 ec24948_5651_1_755

@[reducible] noncomputable def ec24948_5651_1_992 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_990

@[reducible] noncomputable def ec24948_5651_1_993 :
    Nat :=
  Nat.add ec24948_5651_1_941 ec24948_5651_1_745

@[reducible] noncomputable def ec24948_5651_1_995 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_993

@[reducible] noncomputable def ec24948_5651_1_999 :
    Nat :=
  Nat.add ec24948_5651_1_937 ec24948_5651_1_775

@[reducible] noncomputable def ec24948_5651_1_1000 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_999

@[reducible] noncomputable def ec24948_5651_1_1013 :
    Nat :=
  Nat.add ec24948_5651_1_897 ec24948_5651_1_898

@[reducible] noncomputable def ec24948_5651_1_1018 :
    Nat :=
  Nat.add ec24948_5651_1_931 ec24948_5651_1_888

@[reducible] noncomputable def ec24948_5651_1_1019 :
    Nat :=
  Nat.add ec24948_5651_1_885 ec24948_5651_1_936

@[reducible] noncomputable def ec24948_5651_1_1032 :
    Nat :=
  Nat.add ec24948_5651_1_958 ec24948_5651_1_968

@[reducible] noncomputable def ec24948_5651_1_1033 :
    Nat :=
  Nat.add ec24948_5651_1_970 ec24948_5651_1_957

@[reducible] noncomputable def ec24948_5651_1_1035 :
    Nat :=
  Nat.add ec24948_5651_1_928 ec24948_5651_1_984

@[reducible] noncomputable def ec24948_5651_1_1038 :
    Nat :=
  Nat.add ec24948_5651_1_887 ec24948_5651_1_1000

@[reducible] noncomputable def ec24948_5651_1_1050 :
    Nat :=
  Nat.add ec24948_5651_1_813 ec24948_5651_1_1019

@[reducible] noncomputable def ec24948_5651_1_1057 :
    Nat :=
  Nat.add ec24948_5651_1_973 ec24948_5651_1_980

@[reducible] noncomputable def ec24948_5651_1_1069 :
    Nat :=
  Nat.add ec24948_5651_1_995 ec24948_5651_1_964

@[reducible] noncomputable def ec24948_5651_1_1083 :
    Nat :=
  Nat.add ec24948_5651_1_992 ec24948_5651_1_981

@[reducible] noncomputable def ec24948_5651_1_1087 :
    Nat :=
  Nat.add ec24948_5651_1_872 ec24948_5651_1_1032

@[reducible] noncomputable def ec24948_5651_1_1091 :
    Nat :=
  Nat.add ec24948_5651_1_988 ec24948_5651_1_1018

@[reducible] noncomputable def ec24948_5651_1_1101 :
    Nat :=
  Nat.add ec24948_5651_1_978 ec24948_5651_1_1069

@[reducible] noncomputable def ec24948_5651_1_1107 :
    Nat :=
  Nat.add ec24948_5651_1_1033 ec24948_5651_1_1013

@[reducible] noncomputable def ec24948_5651_1_1117 :
    Nat :=
  Nat.add ec24948_5651_1_1035 ec24948_5651_1_1050

@[reducible] noncomputable def ec24948_5651_1_1136 :
    Nat :=
  Nat.add ec24948_5651_1_1038 ec24948_5651_1_1083

@[reducible] noncomputable def ec24948_5651_1_1145 :
    Nat :=
  Nat.add ec24948_5651_1_1087 ec24948_5651_1_1107

@[reducible] noncomputable def ec24948_5651_1_1167 :
    Nat :=
  Nat.add ec24948_5651_1_1091 ec24948_5651_1_1136

@[reducible] noncomputable def ec24948_5651_1_1180 :
    Nat :=
  Nat.add ec24948_5651_1_1117 ec24948_5651_1_1145

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GaloisAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite Galois action

See also `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct`. For a family of Galois
extensions N of ℚ, the internal Galois group acts on `M.ty N`
with invariants the internal rationals; also a relative
fixed-point property holds for intermediate fields. In case
of bounded degree, the group is externally finite.

`Symmetry` packages this abstractly, with conjugates of an
embedding of a given subfield F. `symmetry` gives it as a
model event.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

namespace Galois

variable {N} {M : ManySortedModel C}

variable (N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_561 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C), And (∀ (g h i : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) i) (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x h i))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) g) g) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (@Inv.inv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@InvOneClass.toInv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_548.{u} C N ec_h2 ec_h3 x)) g) g) (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x)) (And (∀ (g h : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x h x_1))) (And (∀ (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) x_1) x_1) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_533.{u} C N ec_h2 x)) (ec23990_3402_1_533.{u} C N ec_h2 x)) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_536.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_536.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_534.{u} C N ec_h2 x)) (ec23990_3402_1_534.{u} C N ec_h2 x)) (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_538.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_538.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y)))))))))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ ec23990_3402_1_556.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_560.{u} C N ec_h2 ec_h3 x)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_563 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{u} C (ec23990_3402_1_225.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_227.{u} C N ec_h2 ec_h3 (ec23990_3402_1_561.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_564 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_230.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) ↦ ec23990_3402_1_235.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 ec_h5 (ec23990_3402_1_562.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_565 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_226.{u} C N ec_h2 ec_h3 M → ec23990_3402_1_223.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_223.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_231.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_563.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_566 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_223.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) ↦ ec23990_3402_1_565.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_564.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 ec_h5)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_567 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_220.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) ↦ ec23990_3402_1_509.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 ec_h5 (ec23990_3402_1_566.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 ec_h5)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_568 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_569 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_570 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → EquivLike.{1, 1, 1} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @AlgEquiv.instEquivLike.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_571 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_219.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{u} C (ec23990_3402_1_215.{u} C N ec_h2 ec_h3) (ec23990_3402_1_219.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{u} C (ec23990_3402_1_214.{u} C N ec_h2 ec_h3) fun (c : C) (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c)) (@DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)) (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c))) (x : ec23990_3402_1_4.{u} C N c) ↦ @OAI.NumberTheory.Transcendence.Arith.height_map.{0, 0, 0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec_h2 c) (@NumberField.to_charZero.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec_h3 c)) (ec23990_3402_1_22.{u} C N ec_h2 ec_h3 c) (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c)) (@AlgEquiv.instFunLike.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c)) (@AlgHomClass.toRingHomClass.{0, 0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c)) Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (@EquivLike.toFunLike.{1, 1, 1} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_570.{u} C N ec_h2 ec_h3 c)) (@AlgEquivClass.toAlgHomClass.{0, 0, 0, 0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c)) Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_570.{u} C N ec_h2 ec_h3 c) (@AlgEquiv.instAlgEquivClass.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_568.{u} C N ec_h2 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_569.{u} C N ec_h2 ec_h3 c)))) g x) (ec23990_3402_1_567.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 ec_h5)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_572 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N x) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N x) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_573 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (x : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N x) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N x) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x)))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N x) (@Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x)) (@NumberField.to_charZero.{0} (ec23990_3402_1_4.{u} C N x) (ec_h2 x) (ec_h3 x))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_574 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (x : C) → NonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N x) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (x : C) ↦ @Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_572.{u} C N ec_h2 x)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def symmetry [∀ c, IsGalois ℚ (N c)] :
    Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory N],
      (∃ n : ℕ, M.degree N ≤ n) → Nonempty (Symmetry F N M) := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (ec23990_3402_1_218 C N ec_h2 ec_h3) (ec23990_3402_1_177 C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (ec23990_3402_1_217 C N ec_h2 ec_h3) fun (x : C) (x_1 : ec23990_3402_1_4 C N x) ↦ @Iff.symm (@Membership.mem (ec23990_3402_1_4 C N x) (Set (ec23990_3402_1_4 C N x)) (@Set.instMembership (ec23990_3402_1_4 C N x)) (@Set.range (ec23990_3402_1_4 C N x) Rat (@DFunLike.coe (@RingHom Rat (ec23990_3402_1_4 C N x) ec23990_3402_1_42 (ec23990_3402_1_574 C N ec_h2 x)) Rat (fun (x_2 : Rat) ↦ ec23990_3402_1_4 C N x) (@RingHom.instFunLike Rat (ec23990_3402_1_4 C N x) ec23990_3402_1_42 (ec23990_3402_1_574 C N ec_h2 x)) (@Algebra.algebraMap Rat (ec23990_3402_1_4 C N x) ec23990_3402_1_18 (ec23990_3402_1_572 C N ec_h2 x) (ec23990_3402_1_573 C N ec_h2 ec_h3 x)))) x_1) (∀ (f : @AlgEquiv Rat (ec23990_3402_1_4 C N x) (ec23990_3402_1_4 C N x) ec23990_3402_1_18 (ec23990_3402_1_572 C N ec_h2 x) (ec23990_3402_1_572 C N ec_h2 x) (ec23990_3402_1_573 C N ec_h2 ec_h3 x) (ec23990_3402_1_573 C N ec_h2 ec_h3 x)), @Eq (ec23990_3402_1_4 C N x) (@DFunLike.coe (@AlgEquiv Rat (ec23990_3402_1_4 C N x) (ec23990_3402_1_4 C N x) ec23990_3402_1_18 (ec23990_3402_1_572 C N ec_h2 x) (ec23990_3402_1_572 C N ec_h2 x) (ec23990_3402_1_573 C N ec_h2 ec_h3 x) (ec23990_3402_1_573 C N ec_h2 ec_h3 x)) (ec23990_3402_1_4 C N x) (fun (x_2 : ec23990_3402_1_4 C N x) ↦ ec23990_3402_1_4 C N x) (@AlgEquiv.instFunLike Rat (ec23990_3402_1_4 C N x) (ec23990_3402_1_4 C N x) ec23990_3402_1_18 (ec23990_3402_1_572 C N ec_h2 x) (ec23990_3402_1_572 C N ec_h2 x) (ec23990_3402_1_573 C N ec_h2 ec_h3 x) (ec23990_3402_1_573 C N ec_h2 ec_h3 x)) f x_1) x_1) (@IsGalois.mem_range_algebraMap_iff_fixed Rat Rat.instField (ec23990_3402_1_4 C N x) (ec_h2 x) (ec23990_3402_1_573 C N ec_h2 ec_h3 x) (ec_h5 x) (@NumberField.to_finiteDimensional (ec23990_3402_1_4 C N x) (ec_h2 x) (ec_h3 x)) x_1)) (ec23990_3402_1_571 C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 ec_h5)))

end Galois

/-- A family of Galois extensions to which we'll apply the transfer. -/
structure Extension where
  N : Fam C
  [field : ∀ c, Field (N c)]
  [nf : ∀ c, NumberField (N c)]
  [galois : ∀ c, IsGalois ℚ (N c)]
  [embeds : Embeds F N]
  bound (c) : Module.finrank ℚ (N c) ≤ Module.finrank ℚ (F c) ^ Module.finrank ℚ (F c)

namespace Extension
attribute [instance] field nf galois embeds

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Choose an extension via `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_closure`. -/
def chosen : Extension F :=
  let L (c : C) := Classical.choice (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_closure (F c))
  { N :=
      { tag := .join ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 42205070589675876029664826) (instOfNatNat (nat_lit 42205070589675876029664826))))) F.tag
        ty c := (L c).N
        nonempty c := ⟨(0 : (L c).N)⟩ }
    field c := (L c).field
    nf c := (L c).nf
    galois c := (L c).galois
    embeds := ⟨fun c => ⟨(L c).emb⟩⟩
    bound c := (L c).bound }

end Extension
end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_Northcott
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded heights

If N is Galois of bounded degree (with a `Symmetry`), the subfield of
bounded height elements in `M.ty N` has G-invariants of bounded height
in the internal rationals, hence genuinely rational by an explicit bound.
So all bounded height elements are algebraic.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}

namespace Northcott

def Rational (M : ManySortedModel C) [M.Basic] : Prop :=
  ∀ q : M.Q, Limited (M.height q) → ∃ r : ℚ, q = r

variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]
variable {F N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory F] [M.NumberFieldTheory N] [M.NumberFieldTheory .rat]
variable [M.NFHom F N] [M.NFHom .rat N]

lemma algebraic (h : Rational M) (S : Symmetry F N M)
    (x : M.ty F) (hx : Limited (M.height x)) : IsAlgebraic ℚ x := by
  let B := M.limitedField N
  have : IsInvariantSubfield S.G B := by
    constructor
    intro g y hy
    change Limited (M.height _)
    rw [S.height_smul]
    exact hy
  let L := FixedPoints.subfield S.G B
  have : Module.Finite ℚ L := by
    refine Module.Finite.of_surjective (Algebra.linearMap ℚ L) ?_
    intro y
    obtain ⟨q, eq⟩ := (S.fixed y.val.val).mp (fun g => congrArg Subtype.val (y.property g))
    obtain ⟨r, rfl⟩ := h q (by rw [← (M.ratHom N).height_map, eq]; exact y.val.property)
    refine ⟨r, (B.subtype.comp L.subtype).injective ?_⟩
    change (B.subtype.comp L.subtype) (r : L) = y.val.val
    change (M.ratHom N).map r = _ at eq
    rw [← eq, map_ratCast, map_ratCast]
  have : Module.Finite ℚ B := Module.Finite.trans L _

  have y : S.e 1 x ∈ B := by
    change Limited (M.height _)
    rwa [(S.e 1).height_map]
  refine (isAlgebraic_algHom_iff (S.e 1).map.toRatAlgHom (S.e 1).injective).mp ?_
  exact (isAlgebraic_algHom_iff B.subtype.toRatAlgHom B.subtype.injective).mpr
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, y⟩ : B))

end Northcott
end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_NumberFieldJacobianBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From globally valued fields to the number-field Jacobian inequality

The local valuation estimate on conjugate fields and the arithmetic
limit bound the mean gain by the root discriminant term.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
open OAI.NumberTheory.Vojta.Geometry _root_.MeasureTheory
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (tests)

variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

variable {F N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory F] [M.NumberFieldTheory N]
variable (S : Symmetry F N M)

section
variable {K I A : Type} [Field K] {H : M.R} (ev : K →+* M.ty F)
variable (W : Packet S.G K) (φ : W.E →+* M.ty N)
variable (hact : ∀ (g : S.G) x, φ (g • x) = g • φ x)
variable (heval : ∀ g x, φ (W.θ g x) = S.e g (ev x))

include hact heval in
/-- If z in E is fixed by the pointwise stabilizer of one of the copies
of K, then its image lands in the corresponding copy of `*F`. -/
lemma lift (g : S.G) (z : W.E)
    (h : ∀ j : S.G, (∀ x, j • W.θ g x = W.θ g x) → j • z = z) :
    ∃ b, φ z = S.e g b := by
  refine (S.lift g (φ z) ?_).imp (fun _ => Eq.symm)
  intro j hj
  rw [← hact, h j]
  intro x
  apply φ.injective
  rw [hact, heval, hj]

variable (ℓ : Limit H φ)

include heval in
/-- In a valuation where some test has nonzero log in the limit,
some test also has nonzero log in N. -/
lemma dirty (f : I → K) (v : ℓ.V)
    (h : ¬ ∀ a, Real.log (ℓ.G.abs v (tests (fun g i => W.θ g (f i)) a)) = 0) :
    ∃ a, M.logAbs (tests (fun g i => S.e g (ev (f i))) a) (ℓ.spot v) ≠ 0 := by
  obtain ⟨a, ha⟩ := not_forall.mp h
  have e : φ (tests (fun g i => W.θ g (f i)) a) =
      tests (fun g i => S.e g (ev (f i))) a := by
    rcases a with ⟨g, i⟩ | ⟨g, j, i⟩ <;> simp only [tests, map_sub, heval]
  exact ⟨a, fun hz => ha (by rw [← (ℓ.val v _).eq, e, hz, zero_div, st_zero])⟩

variable (F) in
/-- Clip ramification, to ensure density control, without clipping at marked places. -/
def clipped (r : M.Q) : M.Cost F :=
  M.ram F ⊓ |M.logAbs (M.ratHom F r)|

lemma clipped_nonneg (r : M.Q) : 0 ≤ clipped F r :=
  le_inf M.ram_nonneg (abs_nonneg _)

variable [M.NFHom F N] (r : M.Q) (t : W.L)
variable (ht : φ (algebraMap W.L W.E t) = M.ratHom N r)
variable [Fintype I]

include hact heval ht in
lemma covers (g : S.G) (v : ℓ.V) (f : I → K) {p : ℝ}
    (marks : ∀ (w : M.Place N), 0 < w.logP →
      ∀ a, M.logAbs (tests (fun j i => S.e j (ev (f i))) a) w ≠ 0 →
        M.logAbs (M.ratHom N r) w = -w.logP)
    (price : ReadAt (ℓ.scale v)
      ((clipped F r) ((S.e g).comap (ℓ.spot v)) +
        penalty (ev ∘ f) ((S.e g).comap (ℓ.spot v))) p) :
    W.Covers (ℓ.G.abs v) (ℓ.τ v) g f p := by
  let w := ℓ.spot v
  let u := (S.e g).comap w
  change ReadAt _ ((clipped F r) u + penalty (ev ∘ f) u) p at price
  have hpen := Cost.nonneg_iff.mp (penalty_nonneg (ev ∘ f)) u
  have hzero := ReadAt.zero price.scale_pos
  refine ⟨hzero.mono price (add_nonneg (Cost.nonneg_iff.mp (clipped_nonneg r) u) hpen), ?_⟩

  intro pos dirtyChart
  obtain ⟨a, ha⟩ := dirty S ev W φ heval ℓ f v dirtyChart
  have step : ReadAt _ w.logP _ := ℓ.step v pos
  have marked := marks w (hzero.lt step pos) a ha

  -- No clipping.
  have P : u.logP = w.logP := (S.e g).logP_comap w
  have marked' : M.logAbs (M.ratHom F r) u = -u.logP := by
    rw [P, (S.e g).logAbs_comap w, S.e_rat, marked]
  have clip : clipped F r u = M.ram F u := by
    rw [clipped, Cost.inf_apply, Cost.abs_apply, marked', abs_neg, abs_of_nonneg u.logP_nonneg]
    apply inf_eq_left.mpr
    rw [← M.ram_add_step]
    exact le_add_of_nonneg_right u.step_nonneg
  rw [clip] at price

  refine ⟨⟨t, ?_⟩, ?_, ?_⟩
  · -- Marker gives a uniformizer.
    rw [← (ℓ.val v _).eq, ht, marked]
    exact step.neg.eq
  · -- Nonunit coordinate: total payment is a full logP.
    intro i hi
    apply step.mono price
    have hn : M.logAbs (ev (f i)) u ≠ 0 := by
      rw [(S.e g).logAbs_comap w, ← heval]
      exact fun hz => hi (by rw [← (ℓ.val v _).eq, hz, zero_div, st_zero])
    rw [penalty_apply, ite_eq_right (fun hu => hn (hu i)), M.ram_add_step, P]
  · -- Round in F's value group.
    intro z hz hlt
    obtain ⟨b, hb⟩ := lift S ev W φ hact heval g z hz
    have read : ReadAt (ℓ.scale v) (M.logAbs b u) (Real.log (ℓ.G.abs v z)) := by
      rw [(S.e g).logAbs_comap w, ← hb]
      exact ℓ.val v z
    exact read.mono price ((u.logAbs_lt_round b ((read.lt step hlt).trans_eq P.symm)).trans
      (le_add_of_nonneg_right hpen))

variable [CharZero K] [DecidableEq I] [Fintype A] [Nonempty A]

include hact heval ht in
lemma bound
    (hs : (ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)).Steps ℓ.τ)
    (hj : (ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)).LogJac ℚ ℓ.τ)
    (b : Module.Basis I K Ω[K⁄ℚ]) (f : A → I → K) (J : A → K)
    (hf : ∀ a i, f a i ≠ 0)
    (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i)))
    (hn : ∀ a, J a ≠ 0)
    (hm : ∀ a (w : M.Place N), 0 < w.logP →
      ∀ k, M.logAbs (tests (fun j i => S.e j (ev (f a i))) k) w ≠ 0 →
        M.logAbs (M.ratHom N r) w = -w.logP) :
    Minor H (M.mean (gain (ev ∘ J) (fun a => ev ∘ f a)) - M.disc F) := by
  -- Cost on F, pulled over to N in one copy for each group element.
  let c := clipped F r - gain (ev ∘ J) (fun a => ev ∘ f a)
  have ctrl g : Controlled ℓ.scl ((S.e g).pull c) := by
    rw [show c = _ - _ from rfl, Hom.pull_sub]
    have hl := (ℓ.ctrl_pull_logAbs (S.e g) ⟨_, ht.trans (S.e_rat g r).symm⟩).abs
    rw [← Hom.pull_abs] at hl
    refine (hl.of_le (y := (S.e g).pull (clipped F r)) ?_ ((S.e g).pull_mono inf_le_right)).sub
      (ℓ.ctrl_pull_gain _ (fun a => ⟨_, heval g _⟩) (fun a i => ⟨_, heval g _⟩))
    rw [← (S.e g).pull_zero]
    exact (S.e g).pull_mono (clipped_nonneg r)
  choose d hd using fun g => ℓ.exists_read (ctrl g)
  have hint g := ℓ.integral (ctrl g) (hd g)

  -- These costs suffice: choose a maximizing chart in each copy.
  have cover g v : ∃ a, W.Covers (ℓ.G.abs v) (ℓ.τ v) g (f a)
      (d g v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
    obtain ⟨a, ha⟩ := exists_chart (ev ∘ J) (fun a => ev ∘ f a) ((S.e g).comap (ℓ.spot v))
    refine ⟨a, covers S ev W φ hact heval ℓ r t ht g v _ (hm a) ?_⟩
    have hp := (hd g v).add (ℓ.val v (W.θ g (J a)))
    unfold c at hp
    rw [heval, ← Hom.logAbs_comap, Hom.pull_apply, Cost.sub_apply, ha,
      Function.comp_apply, sub_sub_eq_add_sub, sub_add_cancel] at hp
    exact hp
  obtain ⟨g, hg⟩ := W.pay ℓ.G ℓ.τ ℓ.trivial_rat hs hj b f J hf hJ hn d
    (fun g => (hint g).1) cover

  -- Nonnegative integral hence nonnegative mean up to little-o.
  have hm := (hint g).2.neg
  rw [Hom.mean_pull] at hm
  have hminor := (hm.modest.st_div_nonpos_iff ℓ.unlimited.pos).mp
    (hm.eq.trans_le (neg_nonpos.mpr hg))
  apply hminor.of_le
  unfold c
  rw [mean_sub, neg_sub]
  exact sub_le_sub_left ((M.mean_mono inf_le_left).trans M.mean_ram_le) _

end

variable [M.NumberFieldTheory .rat] [M.NFHom F N] [M.NFHom .rat N]

/-- Jacobian inequality assuming Symmetry, Markers and Limits.
The first two need only be supplied in case of bounded degree. -/
theorem numberFieldJacobianBound_of_limits
    (h : (∃ n : ℕ, M.degree F ≤ n) → Nonempty (Symmetry F N M) ∧ Markers N M)
    (hl : HasLimits M N) : NumberFieldJacobianBound M F := by
  intro hdeg H hH K _ _ _ ev hht I _ _ b A _ _ f hf J hJ hn
  obtain ⟨⟨S⟩, marks⟩ := h hdeg
  let B := M.modestField N hH
  let k := M.smallField .rat hH
  let θ (g) := (S.e g).map.comp ev
  have hb g x : θ g x ∈ B := by
    change Modest H (M.height (S.e g (ev x)))
    rw [Hom.height_map]
    exact hht x
  have hk (q) (hq : q ∈ k) : M.ratHom N q ∈ B := by
    change Modest H (M.height _)
    rw [Hom.height_map]
    exact Little.modest hq

  -- Mark places where any chart test fails.
  let y := fun z : A × _ => tests (fun g i => θ g (f z.1 i)) z.2
  have hy : ∀ z, y z ∈ B := by
    rintro ⟨a, k⟩
    rcases k with ⟨g, i⟩ | ⟨g, j, i⟩
    · exact hb g _
    · exact B.sub_mem (hb g _) (hb j _)
  obtain ⟨r, hr, marked⟩ := marks H y hy

  -- Take limit on a finitely generated, G-stable field containing
  -- marker and conjugates, with good algebraic independence.
  obtain ⟨W, φ, ψ, hφ, hact, heval, hψ, ⟨t, ht⟩, hai⟩ :=
    exists_packet (M.ratHom N).map S.fixed θ (fun g j x => S.smul_e g j (ev x)) B hb k hk r hr
  obtain ⟨ℓ, jac⟩ := hl H φ hH hφ
  obtain ⟨hs, hj⟩ := jac (algebraMap W.L W.E) ψ (fun x => (hψ x).symm)
    (k := k.comap ψ) (fun x => x.property) hai

  exact bound S ev W φ hact heval ℓ r t (ht ▸ (hψ t).symm) hs hj b f J hf hJ hn
    (fun a w hw z => marked w hw (a, z))

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end


