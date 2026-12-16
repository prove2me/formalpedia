-- Prove2me | Definitions.hex_1a.hex_5b.Def_OAIQ844VE372
-- name    : OAIQ844VE372
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:24:11.719896+00:00
-- url     : https://prove2.me/theorems/1a5be99c-c11f-5715-b78b-2af64091f542
-- title:
--   Definitions bundle OAIQ844VE372 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 108 declarations of OpenAI's Lean: 63 definitions and 45 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_350`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_361`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_362`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_374`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_375`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_388`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_391`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_402`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_403`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_302`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_321`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_329`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_335`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_338`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_357`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_358`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_368`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_369`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_385`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_388`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_391`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_400`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_401`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_413`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_415`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_416`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_424`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_426`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_429`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_432`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_486`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_488`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_492`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_502`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_506`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_511`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_515`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_516` and 23 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_EquationsOnAffinePatches`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/EquationsOnAffinePatches.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE359`, `OAIQ844VE361`, `OAIQ844VE362`, `OAIQ844VE363`, `OAIQ844VE364` and `OAIQ844VE365` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE378`, `OAIQ844VE379`, `OAIQ844VE380` and `OAIQ844VE381`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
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
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_a4.hex_15.Def_OAIQ844VE359
import Definitions.hex_42.hex_9b.Def_OAIQ844VE361
import Definitions.hex_7d.hex_64.Def_OAIQ844VE362
import Definitions.hex_c2.hex_19.Def_OAIQ844VE363
import Definitions.hex_14.hex_3e.Def_OAIQ844VE364
import Definitions.hex_a0.hex_1d.Def_OAIQ844VE365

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

@[reducible] noncomputable def ec25260_2186_1_350 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.EqPatch :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_338 k n ps r p

@[reducible] noncomputable def ec25260_2186_1_361 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_349 k n ps r p

@[reducible] noncomputable def ec25260_2186_1_362 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.EqPatch :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_350 k n ps r p

@[reducible] noncomputable def ec25260_2186_1_374 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.EqPatch :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_362 k n ps r p

@[reducible] noncomputable def ec25260_2186_1_375 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_361 k n ps r p

@[reducible] noncomputable def ec25260_2186_1_388 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_375 k n ps r p

@[reducible] noncomputable def ec25260_2186_1_391 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.EqPatch :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_374 k n ps r p

@[reducible] noncomputable def ec25260_2186_1_402 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.EqPatch :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_391 k n ps r p

@[reducible] noncomputable def ec25260_2186_1_403 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_388 k n ps r p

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
theorem ec27162_8072_1_3908 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3702 H B K θ

omit g in
theorem ec27162_8072_1_4069 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3745 H K

omit g in
theorem ec27162_8072_1_4182 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3908 H B K θ

omit g in
theorem ec27162_8072_1_4437 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_548 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4104 H K

omit g in
theorem ec27162_8072_1_4449 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_536 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_3959 H K

omit g in
theorem ec27162_8072_1_4453 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_516 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4069 H K

omit g in
theorem ec27162_8072_1_4454 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_4064 H K

omit g in
theorem ec27162_8072_1_4457 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_368 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4046 H K

omit g in
theorem ec27162_8072_1_4489 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_8072_1_4044 H K

omit g in
theorem ec27162_8072_1_4501 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_4040 H K

omit g in
theorem ec27162_8072_1_4579 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4182 H B K θ

omit g in
theorem ec27162_8072_1_4587 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_519 (ec27162_8072_1_3685 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4171 H B K θ

omit g in
theorem ec27162_8072_1_4591 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4165 H B K θ

omit g in
theorem ec27162_8072_1_4596 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_320 (ec27162_8072_1_3682 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4169 H B K θ

omit g in
theorem ec27162_8072_1_4597 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (ec27162_8072_1_3543 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 (nat_lit 1)) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4177 H B K θ

omit g in
theorem ec27162_8072_1_4603 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_681 (ec27162_8072_1_3686 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4166 H B K θ

omit g in
theorem ec27162_8072_1_4614 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_817 (ec27162_8072_1_3687 H B θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4163 H B K θ

omit g in
theorem ec27162_8072_1_4616 :
    ∀ (H B K : Real) (θ : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1228 d) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4159 H B K θ

omit g in
theorem ec27162_8072_1_4617 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_968 (ec27162_8072_1_3688 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4174 H B K θ

omit g in
theorem ec27162_8072_1_4618 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1089 (ec27162_8072_1_3689 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4183 H B K θ

omit g in
theorem ec27162_8072_1_4619 :
    ∀ (H B K : Real) (θ : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228 ec27162_8072_1_52) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4172 H B K θ

omit g in
theorem ec27162_8072_1_4624 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {motive : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Prop} (t : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)), (∀ (fst snd : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S), motive (@Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) fst snd)) → motive t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @ec27162_8072_1_4197 A D κ H c S

omit g in
theorem ec27162_8072_1_4772 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K) ec27162_8072_1_201 (ec27162_8072_1_1350 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4494 H K

omit g in
theorem ec27162_8072_1_4893 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_1127 (ec27162_8072_1_3690 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4609 H B K θ

omit g in
theorem ec27162_8072_1_4905 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4579 H B K θ

omit g in
theorem ec27162_8072_1_4923 :
    ∀ (H B K : Real) (θ : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 562949953421314000000003600) ec27162_8072_1_1228 (ec27162_8072_1_3692 H B K θ) ec27162_8072_1_968 (ec27162_8072_1_3688 H B K θ) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4617 H B K θ

omit g in
theorem ec27162_8072_1_4931 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) {motive : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) → Prop} (t : Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)), (∀ (fst snd : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S), motive (@Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) fst snd)) → motive t :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @ec27162_8072_1_4624 A D κ H c S

omit g in
theorem ec27162_8072_1_5229 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_4905 H B K θ

omit g in
theorem ec27162_8072_1_5518 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5229 H B K θ

omit g in
theorem ec27162_8072_1_5837 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5518 H B K θ

omit g in
theorem ec27162_8072_1_6157 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5837 H B K θ

omit g in
theorem ec27162_8072_1_6363 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6157 H B K θ

omit g in
theorem ec27162_8072_1_6555 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6363 H B K θ

omit g in
theorem ec27162_8072_1_6750 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6555 H B K θ

omit g in
theorem ec27162_8072_1_6943 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6750 H B K θ

omit g in
theorem ec27162_8072_1_7115 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6943 H B K θ

omit g in
theorem ec27162_8072_1_7306 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7115 H B K θ

omit g in
theorem ec27162_8072_1_7508 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7306 H B K θ

omit g in
theorem ec27162_8072_1_7691 :
    ∀ (H B K : Real) (θ : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_3695 H B K θ) (Nat.add k l) (Bool.or s t) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7508 H B K θ

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec73979_3284_1_1586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1473 g p

theorem ec73979_3284_1_1594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1468 g p

theorem ec73979_3284_1_1595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1495 g p

theorem ec73979_3284_1_1597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1457 g p

theorem ec73979_3284_1_1604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1456 g p

theorem ec73979_3284_1_1617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1496 g p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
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

@[reducible] noncomputable def ec24948_5651_1_302 :
    Nat :=
  ec24948_5651_1_287 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_321 :
    Nat :=
  ec24948_5651_1_289 ec24948_5651_1_37

@[reducible] noncomputable def ec24948_5651_1_325 :
    Nat :=
  ec24948_5651_1_287 ec24948_5651_1_1

@[reducible] noncomputable def ec24948_5651_1_329 :
    Nat :=
  ec24948_5651_1_295 ec24948_5651_1_1

@[reducible] noncomputable def ec24948_5651_1_335 :
    Nat :=
  Nat.mul (nat_lit 3) ec24948_5651_1_305

@[reducible] noncomputable def ec24948_5651_1_338 :
    Nat :=
  Nat.mul (nat_lit 3) ec24948_5651_1_302

@[reducible] noncomputable def ec24948_5651_1_357 :
    Nat :=
  ec24948_5651_1_295 ec24948_5651_1_95

@[reducible] noncomputable def ec24948_5651_1_358 :
    Nat :=
  ec24948_5651_1_287 ec24948_5651_1_95

@[reducible] noncomputable def ec24948_5651_1_368 :
    Nat :=
  ec24948_5651_1_295 ec24948_5651_1_146

@[reducible] noncomputable def ec24948_5651_1_369 :
    Nat :=
  ec24948_5651_1_289 ec24948_5651_1_148

@[reducible] noncomputable def ec24948_5651_1_385 :
    Nat :=
  ec24948_5651_1_295 ec24948_5651_1_196

@[reducible] noncomputable def ec24948_5651_1_388 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_369

@[reducible] noncomputable def ec24948_5651_1_391 :
    Nat :=
  ec24948_5651_1_289 ec24948_5651_1_183

@[reducible] noncomputable def ec24948_5651_1_400 :
    Nat :=
  ec24948_5651_1_287 ec24948_5651_1_196

@[reducible] noncomputable def ec24948_5651_1_401 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_371

@[reducible] noncomputable def ec24948_5651_1_413 :
    Nat :=
  ec24948_5651_1_287 ec24948_5651_1_208

@[reducible] noncomputable def ec24948_5651_1_415 :
    Nat :=
  ec24948_5651_1_289 ec24948_5651_1_214

@[reducible] noncomputable def ec24948_5651_1_416 :
    Nat :=
  ec24948_5651_1_295 ec24948_5651_1_208

@[reducible] noncomputable def ec24948_5651_1_424 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5651_1_416

@[reducible] noncomputable def ec24948_5651_1_426 :
    Nat :=
  ec24948_5651_1_295 ec24948_5651_1_247

@[reducible] noncomputable def ec24948_5651_1_429 :
    Nat :=
  ec24948_5651_1_289 ec24948_5651_1_251

@[reducible] noncomputable def ec24948_5651_1_432 :
    Nat :=
  ec24948_5651_1_287 ec24948_5651_1_247

@[reducible] noncomputable def ec24948_5651_1_486 :
    Nat :=
  Nat.add ec24948_5651_1_350 ec24948_5651_1_335

@[reducible] noncomputable def ec24948_5651_1_488 :
    Nat :=
  Nat.add ec24948_5651_1_357 ec24948_5651_1_338

@[reducible] noncomputable def ec24948_5651_1_492 :
    Nat :=
  Nat.add ec24948_5651_1_368 ec24948_5651_1_325

@[reducible] noncomputable def ec24948_5651_1_493 :
    Nat :=
  Nat.add ec24948_5651_1_378 ec24948_5651_1_321

@[reducible] noncomputable def ec24948_5651_1_502 :
    Nat :=
  ec24948_5651_1_57 ec24948_5651_1_488

@[reducible] noncomputable def ec24948_5651_1_506 :
    Nat :=
  Nat.add ec24948_5651_1_358 ec24948_5651_1_371

@[reducible] noncomputable def ec24948_5651_1_511 :
    Nat :=
  Nat.add ec24948_5651_1_348 ec24948_5651_1_369

@[reducible] noncomputable def ec24948_5651_1_515 :
    Nat :=
  ec24948_5651_1_4 ec24948_5651_1_492

@[reducible] noncomputable def ec24948_5651_1_516 :
    Nat :=
  ec24948_5651_1_44 ec24948_5651_1_493

@[reducible] noncomputable def ec24948_5651_1_519 :
    Nat :=
  Nat.add ec24948_5651_1_320 ec24948_5651_1_415

@[reducible] noncomputable def ec24948_5651_1_521 :
    Nat :=
  Nat.add ec24948_5651_1_329 ec24948_5651_1_413

@[reducible] noncomputable def ec24948_5651_1_533 :
    Nat :=
  ec24948_5651_1_44 ec24948_5651_1_519

@[reducible] noncomputable def ec24948_5651_1_534 :
    Nat :=
  ec24948_5651_1_4 ec24948_5651_1_521

@[reducible] noncomputable def ec24948_5651_1_562 :
    Nat :=
  Nat.add ec24948_5651_1_424 ec24948_5651_1_400

@[reducible] noncomputable def ec24948_5651_1_566 :
    Nat :=
  Nat.add ec24948_5651_1_428 ec24948_5651_1_391

@[reducible] noncomputable def ec24948_5651_1_570 :
    Nat :=
  Nat.add ec24948_5651_1_387 ec24948_5651_1_429

@[reducible] noncomputable def ec24948_5651_1_571 :
    Nat :=
  Nat.add ec24948_5651_1_385 ec24948_5651_1_432

@[reducible] noncomputable def ec24948_5651_1_585 :
    Nat :=
  ec24948_5651_1_57 ec24948_5651_1_562

@[reducible] noncomputable def ec24948_5651_1_589 :
    Nat :=
  ec24948_5651_1_57 ec24948_5651_1_571

@[reducible] noncomputable def ec24948_5651_1_658 :
    Nat :=
  Nat.add ec24948_5651_1_401 ec24948_5651_1_515

@[reducible] noncomputable def ec24948_5651_1_660 :
    Nat :=
  Nat.add ec24948_5651_1_388 ec24948_5651_1_516

@[reducible] noncomputable def ec24948_5651_1_672 :
    Nat :=
  Nat.add ec24948_5651_1_426 ec24948_5651_1_506

@[reducible] noncomputable def ec24948_5651_1_673 :
    Nat :=
  Nat.add ec24948_5651_1_431 ec24948_5651_1_511

@[reducible] noncomputable def ec24948_5651_1_680 :
    Nat :=
  ec24948_5651_1_57 ec24948_5651_1_672

@[reducible] noncomputable def ec24948_5651_1_739 :
    Nat :=
  Nat.add ec24948_5651_1_486 ec24948_5651_1_533

@[reducible] noncomputable def ec24948_5651_1_746 :
    Nat :=
  Nat.add ec24948_5651_1_502 ec24948_5651_1_534

@[reducible] noncomputable def ec24948_5651_1_824 :
    Nat :=
  Nat.add ec24948_5651_1_673 ec24948_5651_1_566

@[reducible] noncomputable def ec24948_5651_1_831 :
    Nat :=
  Nat.add ec24948_5651_1_680 ec24948_5651_1_585

@[reducible] noncomputable def ec24948_5651_1_895 :
    Nat :=
  Nat.add ec24948_5651_1_739 ec24948_5651_1_660

@[reducible] noncomputable def ec24948_5651_1_905 :
    Nat :=
  Nat.add ec24948_5651_1_746 ec24948_5651_1_658

@[reducible] noncomputable def ec24948_5651_1_934 :
    Nat :=
  Nat.add ec24948_5651_1_570 ec24948_5651_1_824

@[reducible] noncomputable def ec24948_5651_1_944 :
    Nat :=
  Nat.add ec24948_5651_1_589 ec24948_5651_1_831

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


