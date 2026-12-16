-- Prove2me | Definitions.hex_c2.hex_19.Def_OAIQ844VE363
-- name    : OAIQ844VE363
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:06:34.030612+00:00
-- url     : https://prove2.me/theorems/c219f8ff-14bd-5df0-866f-5537321d7c2e
-- title:
--   Definitions bundle OAIQ844VE363 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 88 declarations of OpenAI's Lean: 10 definitions and 78 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_294`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_320`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_350`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_378`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_387`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_412`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_428`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_431`, `OAI.NumberTheory.EffectiveVojta.Transfer.transfer_of_integerJacobianBound`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_EquationsOnAffinePatches`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/EquationsOnAffinePatches.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Transfer_JacobianTransfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/JacobianTransfer.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE165`, `OAIQ844VE183`, `OAIQ844VE347`, `OAIQ844VE349`, `OAIQ844VE351`, `OAIQ844VE352`, `OAIQ844VE353` and `OAIQ844VE354` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE371` and `OAIQ844VE372`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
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
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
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
import Mathlib.FieldTheory.PrimitiveElement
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
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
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
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_c8.hex_d2.Def_OAIQ844VE165
import Definitions.hex_50.hex_5b.Def_OAIQ844VE183
import Definitions.hex_a7.hex_ea.Def_OAIQ844VE347
import Definitions.hex_0f.hex_0a.Def_OAIQ844VE349
import Definitions.hex_b6.hex_b1.Def_OAIQ844VE351
import Definitions.hex_36.hex_63.Def_OAIQ844VE352
import Definitions.hex_08.hex_8d.Def_OAIQ844VE353
import Definitions.hex_fb.hex_33.Def_OAIQ844VE354

section
-- module Solutions.OAIQ844VE.EffectiveVojta_EquationsOnAffinePatches
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equations on other affine patches

The cut includes the complement of its chosen patch. Given equations on
another patch and a recipe describing the transition, `Equations.run`
searches for a list of polynomials defining the same closed set there.
The criterion `Fits` uses only field operations. The geometry guarantees
existence and identifies the zero locus. See `Equations.run_partrec`
and `Equations.correct`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Equations
open AlgebraicGeometry CategoryTheory ManySortedModel

@[reducible] noncomputable def ec25260_2186_1_349 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_337 k n ps r p

end OAI.NumberTheory.EffectiveVojta.Equations
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec27162_8072_1_3741 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_336 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3520 H K

omit g in
theorem ec27162_8072_1_3743 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3562 H K

omit g in
theorem ec27162_8072_1_3745 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3564 H K

omit g in
theorem ec27162_8072_1_3746 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3470 H K

omit g in
theorem ec27162_8072_1_3751 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3530 H K

omit g in
theorem ec27162_8072_1_3770 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3605 H K

omit g in
theorem ec27162_8072_1_3774 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3479 H K

omit g in
theorem ec27162_8072_1_3784 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3539 H K

omit g in
theorem ec27162_8072_1_3799 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_3565 H K

omit g in
theorem ec27162_8072_1_3802 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3585 H K

omit g in
theorem ec27162_8072_1_3804 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3500 H K

omit g in
theorem ec27162_8072_1_3806 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_3568 H B

omit g in
theorem ec27162_8072_1_3810 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_3609 H B

omit g in
theorem ec27162_8072_1_3811 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3527 H K

omit g in
theorem ec27162_8072_1_3813 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_3478 H B

omit g in
theorem ec27162_8072_1_3818 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_3537 H K

omit g in
theorem ec27162_8072_1_3823 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3529 H K

omit g in
theorem ec27162_8072_1_3833 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3556 H K

omit g in
theorem ec27162_8072_1_3840 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_3483 H K

omit g in
theorem ec27162_8072_1_3841 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_3592 H B

omit g in
theorem ec27162_8072_1_3845 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273704972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273704972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_219 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3594 H K

omit g in
theorem ec27162_8072_1_3846 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3489 H K

omit g in
theorem ec27162_8072_1_3853 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3542 H K

omit g in
theorem ec27162_8072_1_3858 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_3616 H B

omit g in
theorem ec27162_8072_1_3861 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3629 H K

omit g in
theorem ec27162_8072_1_3878 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_336 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3509 H K

omit g in
theorem ec27162_8072_1_3959 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3853 H K

omit g in
theorem ec27162_8072_1_3964 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3861 H K

omit g in
theorem ec27162_8072_1_3965 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3811 H K

omit g in
theorem ec27162_8072_1_3973 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_3841 H B

omit g in
theorem ec27162_8072_1_3980 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3846 H K

omit g in
theorem ec27162_8072_1_3981 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_3813 H B

omit g in
theorem ec27162_8072_1_3989 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_3858 H B

omit g in
theorem ec27162_8072_1_3993 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3823 H K

omit g in
theorem ec27162_8072_1_3994 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3774 H K

omit g in
theorem ec27162_8072_1_4008 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3770 H K

omit g in
theorem ec27162_8072_1_4014 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_3806 H B

omit g in
theorem ec27162_8072_1_4025 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3746 H K

omit g in
theorem ec27162_8072_1_4033 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_336 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3878 H K

omit g in
theorem ec27162_8072_1_4039 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3751 H K

omit g in
theorem ec27162_8072_1_4040 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3804 H K

omit g in
theorem ec27162_8072_1_4046 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3784 H K

omit g in
theorem ec27162_8072_1_4061 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_3810 H B

omit g in
theorem ec27162_8072_1_4062 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_3799 H K

omit g in
theorem ec27162_8072_1_4064 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_3818 H K

omit g in
theorem ec27162_8072_1_4075 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_3840 H K

omit g in
theorem ec27162_8072_1_4080 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3743 H K

omit g in
theorem ec27162_8072_1_4093 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273704972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273704972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_219 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3845 H K

omit g in
theorem ec27162_8072_1_4104 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3802 H K

omit g in
theorem ec27162_8072_1_4120 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_336 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3741 H K

omit g in
theorem ec27162_8072_1_4128 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3833 H K

omit g in
theorem ec27162_8072_1_4285 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_8072_1_4274 H c B T)

omit g in
theorem ec27162_8072_1_4602 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4285 H c B T

omit g in
theorem ec27162_8072_1_4904 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4602 H c B T

omit g in
theorem ec27162_8072_1_5216 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4904 H c B T

omit g in
theorem ec27162_8072_1_5534 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5216 H c B T

omit g in
theorem ec27162_8072_1_5806 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5534 H c B T

omit g in
theorem ec27162_8072_1_5956 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5806 H c B T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec24948_5651_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_268

@[reducible] noncomputable def ec24948_5651_1_320 :
    Nat :=
  ec24948_5651_1_294 ec24948_5651_1_37

@[reducible] noncomputable def ec24948_5651_1_350 :
    Nat :=
  ec24948_5651_1_294 ec24948_5651_1_92

@[reducible] noncomputable def ec24948_5651_1_378 :
    Nat :=
  ec24948_5651_1_294 ec24948_5651_1_148

@[reducible] noncomputable def ec24948_5651_1_387 :
    Nat :=
  ec24948_5651_1_294 ec24948_5651_1_183

@[reducible] noncomputable def ec24948_5651_1_412 :
    Nat :=
  ec24948_5651_1_294 ec24948_5651_1_214

@[reducible] noncomputable def ec24948_5651_1_428 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5651_1_412

@[reducible] noncomputable def ec24948_5651_1_431 :
    Nat :=
  ec24948_5651_1_294 ec24948_5651_1_251

theorem ec24948_5651_1_1060 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)

theorem ec24948_5651_1_1062 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_268 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)

theorem ec24948_5651_1_1065 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_268 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)

theorem ec24948_5651_1_1067 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)

theorem ec24948_5651_1_1071 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1068 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1068 g T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5651_1_1068 g T)

theorem ec24948_5651_1_1073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1068 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1068 g T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_5651_1_1068 g T)

theorem ec24948_5651_1_1078 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1068 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1068 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5651_1_1068 g T)

theorem ec24948_5651_1_1079 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5651_1_1068 g T)

theorem ec24948_5651_1_1080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5651_1_1068 g T)

theorem ec24948_5651_1_1119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_508 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)

theorem ec24948_5651_1_1121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) ec24948_5651_1_508 (ec24948_5651_1_1116 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)

theorem ec24948_5651_1_1124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5651_1_1123 g T)

theorem ec24948_5651_1_1125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_5651_1_1123 g T)

theorem ec24948_5651_1_1126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5651_1_1123 g T)

theorem ec24948_5651_1_1127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_5651_1_1123 g T)

theorem ec24948_5651_1_1128 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5651_1_1123 g T)

theorem ec24948_5651_1_1129 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5651_1_1123 g T)

theorem ec24948_5651_1_1130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5651_1_1123 g T)

theorem ec24948_5651_1_1131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5651_1_1123 g T)

theorem ec24948_5651_1_1132 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1123 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_5651_1_1123 g T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JacobianTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring the Jacobian and bounded height estimates

Starting with the integer Jacobian bound, form the rational estimate and
its limit in a Galois extension. Descent gives the Jacobian estimate
over the internal number field. Galois invariance also reduces the
bounded height assertion to the rational case.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- From the integer Jacobian estimate to transfer. -/
def transfer_of_integerJacobianBound (h : Jacobian.IntegerJacobianBound) : ArithmeticEvent := by
  exact (fun (C : Type _) (F : OAI.NumberTheory.EffectiveVojta.Fam C) [inst : (c : C) → Field (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)] [inst_1 : ∀ (c : C), @NumberField (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (inst c)] ↦
  let X := @OAI.NumberTheory.EffectiveVojta.Transfer.Extension.chosen C F inst inst_1;
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.Transfer.hasLimits C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.Transfer.rationalLogJacobianBound C fun {I A : Type} [inst : Fintype I] [inst_2 : DecidableEq I] [inst_3 : Nonempty I] [inst_4 : Fintype A] [inst_5 : Nonempty A] ↦ @h I A inst inst_2 inst_3 inst_4 inst_5)
      (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.rational C)
        (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.Transfer.markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))
          (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Galois.symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.galois C F inst inst_1 X))
            (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.nfHom C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)))
              (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.nfHom C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X))
                (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.nf C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))
                  (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.nf C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField)
                    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F inst inst_1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.bounded C F inst inst_1 X)
                      (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F inst inst_1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3)) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) → (∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) → ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1], And (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (hb : ∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F inst inst_1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField) (a_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (a_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X)) (a_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))) (sym : ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3)) (marker : ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) (rat : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.Rational C M inst) (jac : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_2) (limits : ∀ [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X)] [inst_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X))], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits C M inst_2 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) inst_3 inst_4) [inst_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F inst inst_1] ↦
                        have symm := fun (hd : @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F inst inst_1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) ↦ @sym inst_2 a_1 (@hb inst_2 hd);
                        @And.intro (@OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott C M F inst inst_1 inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.Transfer.numberFieldJacobianBound_of_limits C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3 a_1 a a_2 a_3 (fun (hd : @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F inst inst_1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) ↦ @And.intro (Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 a_1)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Markers C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) M inst_2) (symm hd) (@marker inst_2 a_1 (@hb inst_2 hd))) fun {E : Type} [inst : Field E] [inst_4 : Countable E] ↦ @limits inst_2 a_1 a a_3 (@jac inst_2 a) E inst inst_4) fun (hd : @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F inst inst_1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) ↦ @Nonempty.casesOn (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 a_1) (fun (x : Nonempty (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 a_1)) ↦ ∀ (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F), @OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst_2) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst_2) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst_2) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.height C M F inst inst_1 x) → @IsAlgebraic Rat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) Rat.commRing (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst_2 inst (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F inst inst_1 inst_3)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst_2 inst (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws C M F inst inst_1 inst_3))) (@OAI.NumberTheory.EffectiveVojta.Transfer.Northcott._proof_2 C M F inst inst_1 inst_2 inst_3)) x) (symm hd) fun (S : @OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 a_1) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Northcott.algebraic C F inst inst_1 (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F inst inst_1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.embeds C F inst inst_1 X) M inst_2 inst_3 a_1 a a_2 a_3 (@rat inst_2) S)))))))))))

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


