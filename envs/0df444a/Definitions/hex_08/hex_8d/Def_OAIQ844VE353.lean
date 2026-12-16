-- Prove2me | Definitions.hex_08.hex_8d.Def_OAIQ844VE353
-- name    : OAIQ844VE353
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:59:04.420712+00:00
-- url     : https://prove2.me/theorems/088dccfe-9ac4-5456-9825-1aa072637a78
-- title:
--   Definitions bundle OAIQ844VE353 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 108 declarations of OpenAI's Lean: 84 definitions and 24 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_0`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_10`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_104`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_106`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_107`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_11`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_112`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_114`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_118`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_13`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_14`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_2`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_21`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_24`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_26`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_28`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_281`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_29`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_292`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_296`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_3`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_30`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_306`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_307`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_31`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_312`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_314`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_319`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_33`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_335`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_337`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_338`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_36`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_38`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_4`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_40`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_41`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_44`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_51`, `OAI.NumberTheory.EffectiveVojta.Equations.ec25260_2186_1_55` and 44 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_EquationsOnAffinePatches`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/EquationsOnAffinePatches.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Transfer_GaloisAction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GaloisAction.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE331`, `OAIQ844VE337` and `OAIQ844VE342` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE363`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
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
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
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
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_bc.hex_10.Def_OAIQ844VE331
import Definitions.hex_a7.hex_8f.Def_OAIQ844VE337
import Definitions.hex_a3.hex_8d.Def_OAIQ844VE342

section
-- module Solutions.OAIQ844VE.EffectiveVojta_EquationsOnAffinePatches
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

@[reducible] noncomputable def ec25260_2186_1_0 :
    Nat → Nat :=
  @Nat.cast.{0} Nat instNatCastNat

@[reducible] noncomputable def ec25260_2186_1_2 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch → OAI.NumberTheory.EffectiveVojta.EqPatch :=
  @Prod.snd.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch

@[reducible] noncomputable def ec25260_2186_1_3 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec25260_2186_1_4 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe :=
  @Prod.fst.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly

@[reducible] noncomputable def ec25260_2186_1_6 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

@[reducible] noncomputable def ec25260_2186_1_10 :
    OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.EqPatch → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch :=
  @Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch

@[reducible] noncomputable def ec25260_2186_1_11 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec25260_2186_1_13 :
    OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  @Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly

@[reducible] noncomputable def ec25260_2186_1_14 :
    {β : Type} → Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Primcodable.{0} β → Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec25260_2186_1_21 :
    Primcodable.{0} Int :=
  @Primcodable.ofDenumerable.{0} Int Denumerable.int

@[reducible] noncomputable def ec25260_2186_1_24 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Prod.mk.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec25260_2186_1_26 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Int Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec25260_2186_1_28 :
    Primcodable.{0} (List.{0} Nat) :=
  @Primcodable.list.{0} Nat ec25260_2186_1_6

@[reducible] noncomputable def ec25260_2186_1_29 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 47447483829904575266484193) (instOfNatNat (nat_lit 47447483829904575266484193)))

@[reducible] noncomputable def ec25260_2186_1_30 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))

@[reducible] noncomputable def ec25260_2186_1_31 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))

@[reducible] noncomputable def ec25260_2186_1_33 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))

@[reducible] noncomputable def ec25260_2186_1_36 :
    Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  @Prod.snd.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec25260_2186_1_38 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Prod.mk.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec25260_2186_1_40 :
    Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch :=
  @Prod.fst.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec25260_2186_1_41 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec25260_2186_1_26

@[reducible] noncomputable def ec25260_2186_1_44 :
    Primcodable.{0} (Prod.{0, 0} Int Nat) :=
  @Primcodable.prod.{0, 0} Int Nat ec25260_2186_1_21 ec25260_2186_1_6

@[reducible] noncomputable def ec25260_2186_1_51 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec25260_2186_1_44

@[reducible] noncomputable def ec25260_2186_1_55 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec25260_2186_1_3 ec25260_2186_1_41

@[reducible] noncomputable def ec25260_2186_1_57 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec25260_2186_1_55

@[reducible] noncomputable def ec25260_2186_1_58 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec25260_2186_1_28 ec25260_2186_1_51

@[reducible] noncomputable def ec25260_2186_1_59 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec25260_2186_1_57

@[reducible] noncomputable def ec25260_2186_1_63 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec25260_2186_1_58

@[reducible] noncomputable def ec25260_2186_1_64 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) OAI.NumberTheory.EffectiveVojta.instNamedNat ec25260_2186_1_59

@[reducible] noncomputable def ec25260_2186_1_66 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec25260_2186_1_63

@[reducible] noncomputable def ec25260_2186_1_72 :
    Primcodable.{0} (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @Primcodable.prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec25260_2186_1_6 ec25260_2186_1_66

@[reducible] noncomputable def ec25260_2186_1_75 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch ec25260_2186_1_41 ec25260_2186_1_64

@[reducible] noncomputable def ec25260_2186_1_78 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec25260_2186_1_11 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec25260_2186_1_59 ec25260_2186_1_59

@[reducible] noncomputable def ec25260_2186_1_80 :
    Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) :=
  @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch ec25260_2186_1_51 ec25260_2186_1_72

@[reducible] noncomputable def ec25260_2186_1_83 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec25260_2186_1_14 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec25260_2186_1_66 ec25260_2186_1_66

@[reducible] noncomputable def ec25260_2186_1_92 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec25260_2186_1_11 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec25260_2186_1_59 ec25260_2186_1_78

@[reducible] noncomputable def ec25260_2186_1_95 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedNat ec25260_2186_1_92

@[reducible] noncomputable def ec25260_2186_1_96 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause ec25260_2186_1_95

@[reducible] noncomputable def ec25260_2186_1_98 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec25260_2186_1_14 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec25260_2186_1_66 ec25260_2186_1_83

@[reducible] noncomputable def ec25260_2186_1_104 :
    Primcodable.{0} (Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @Primcodable.prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec25260_2186_1_6 ec25260_2186_1_98

@[reducible] noncomputable def ec25260_2186_1_106 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Clause ec25260_2186_1_104

@[reducible] noncomputable def ec25260_2186_1_107 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly ec25260_2186_1_96 ec25260_2186_1_57

@[reducible] noncomputable def ec25260_2186_1_112 :
    Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly ec25260_2186_1_106 ec25260_2186_1_63

@[reducible] noncomputable def ec25260_2186_1_114 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) ec25260_2186_1_75 ec25260_2186_1_107

@[reducible] noncomputable def ec25260_2186_1_118 :
    Primcodable.{0} (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @Primcodable.prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) ec25260_2186_1_80 ec25260_2186_1_112

@[reducible] noncomputable def ec25260_2186_1_281 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch → Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (snd : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) (x : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) ↦ ec25260_2186_1_38 x snd

@[reducible] noncomputable def ec25260_2186_1_292 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.EqPatch → Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (snd : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) (k : OAI.NumberTheory.EffectiveVojta.Coeff) (x : OAI.NumberTheory.EffectiveVojta.EqPatch) ↦ ec25260_2186_1_38 (ec25260_2186_1_10 k x) snd

@[reducible] noncomputable def ec25260_2186_1_296 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_24 n ps

@[reducible] noncomputable def ec25260_2186_1_306 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_10 k (ec25260_2186_1_296 n ps)

@[reducible] noncomputable def ec25260_2186_1_307 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_38 (ec25260_2186_1_306 k n ps)

@[reducible] noncomputable def ec25260_2186_1_312 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (x : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_307 k n ps x

@[reducible] noncomputable def ec25260_2186_1_314 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_296 n ps

@[reducible] noncomputable def ec25260_2186_1_319 :
    OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_13 r p

@[reducible] noncomputable def ec25260_2186_1_335 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff OAI.NumberTheory.EffectiveVojta.EqPatch) (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_307 k n ps (ec25260_2186_1_319 r p)

@[reducible] noncomputable def ec25260_2186_1_337 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_36 (ec25260_2186_1_335 k n ps r p)

@[reducible] noncomputable def ec25260_2186_1_338 :
    OAI.NumberTheory.EffectiveVojta.Coeff → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.EqPatch :=
  fun (k : OAI.NumberTheory.EffectiveVojta.Coeff) (n : Nat) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (r : OAI.NumberTheory.EffectiveVojta.Recipe) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec25260_2186_1_2 (ec25260_2186_1_40 (ec25260_2186_1_335 k n ps r p))

end OAI.NumberTheory.EffectiveVojta.Equations
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec27162_7006_1_3211 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec27162_7006_1_2983 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2983 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S) (Nat.add ec27162_7006_1_708 ec27162_7006_1_783) (ec27162_7006_1_3062 A D κ H c B K S ec27162_7006_1_708 ec27162_7006_1_783 Bool.true Bool.true (ec27162_7006_1_3072 A D κ H c B K S ec27162_7006_1_275 (ec27162_7006_1_3070 A D κ H c B K S) ec27162_7006_1_331 ec27162_7006_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_3071 A D κ H c B K S) ec27162_7006_1_157 ec27162_7006_1_245 (nat_lit 4294967296) (ec27162_7006_1_3060 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17179869188)) (ec27162_7006_1_3077 A D κ H c B K S))) (ec27162_7006_1_3056 A D κ H c B K S ec27162_7006_1_35 (ec27162_7006_1_3070 A D κ H c B K S) ec27162_7006_1_438 (ec27162_7006_1_3076 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec27162_7006_1_275 (ec27162_7006_1_3058 A D κ H c B K S) (ec27162_7006_1_3070 A D κ H c B K S) (ec27162_7006_1_1535 A D κ H c B K S ec27162_7006_1_275 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3058 A D κ H c B K S) ec27162_7006_1_275) (ec27162_7006_1_3066 A D κ H c B K S) ec27162_7006_1_894 (ec27162_7006_1_144 (nat_lit 32) (ec27162_7006_1_3058 A D κ H c B K S) ec27162_7006_1_157 (ec27162_7006_1_3043 A D κ H c B K S g h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) (Nat.add ec27162_7006_1_1180 ec27162_7006_1_1184) ec27162_7006_1_894 (ec27162_7006_1_3066 A D κ H c B K S) (Nat.add ec27162_7006_1_556 ec27162_7006_1_667) (ec27162_7006_1_390 ec27162_7006_1_207) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_3067 A D κ H c B K S) ec27162_7006_1_287 ec27162_7006_1_765 ec27162_7006_1_556 ec27162_7006_1_667 (ec27162_7006_1_3057 A D κ H c B K S ec27162_7006_1_11 ec27162_7006_1_287 ec27162_7006_1_406 (ec27162_7006_1_3064 A D κ H c B K S)) (ec27162_7006_1_3068 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_627 (nat_lit 32) (ec27162_7006_1_3057 A D κ H c B K S ec27162_7006_1_120 ec27162_7006_1_740 ec27162_7006_1_781 (ec27162_7006_1_3063 A D κ H c B K S)))) (ec27162_7006_1_3059 A D κ H c B K S ec27162_7006_1_207 (ec27162_7006_1_3066 A D κ H c B K S) ec27162_7006_1_1170 (ec27162_7006_1_3069 A D κ H c B K S)) (nat_lit 2559) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_3075 A D κ H c B K S ec27162_7006_1_1180 ec27162_7006_1_1184 Bool.true Bool.true (ec27162_7006_1_3075 A D κ H c B K S ec27162_7006_1_684 ec27162_7006_1_928 Bool.false Bool.true (ec27162_7006_1_3073 A D κ H c B K S ec27162_7006_1_625 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_3067 A D κ H c B K S) ec27162_7006_1_287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_535 (nat_lit 0) (ec27162_7006_1_3059 A D κ H c B K S ec27162_7006_1_11 ec27162_7006_1_287 ec27162_7006_1_406 (ec27162_7006_1_3064 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_3067 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec27162_7006_1_287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec27162_7006_1_3073 A D κ H c B K S ec27162_7006_1_889 Bool.true (nat_lit 8191) (ec27162_7006_1_3061 A D κ H c B K S ec27162_7006_1_774 ec27162_7006_1_260 ec27162_7006_1_649 ec27162_7006_1_580 (ec27162_7006_1_3074 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_635 (nat_lit 10) (ec27162_7006_1_3059 A D κ H c B K S ec27162_7006_1_120 ec27162_7006_1_740 ec27162_7006_1_781 (ec27162_7006_1_3063 A D κ H c B K S))) (ec27162_7006_1_3068 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_466 (nat_lit 7) (ec27162_7006_1_3065 A D κ H c B K S)) ec27162_7006_1_2120))) (ec27162_7006_1_3075 A D κ H c B K S ec27162_7006_1_952 ec27162_7006_1_647 Bool.true Bool.true (ec27162_7006_1_3073 A D κ H c B K S ec27162_7006_1_921 Bool.true (nat_lit 9) (ec27162_7006_1_3061 A D κ H c B K S ec27162_7006_1_295 (ec27162_7006_1_2992 A D κ H c B K S) ec27162_7006_1_585 ec27162_7006_1_712 (ec27162_7006_1_3074 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_491 (nat_lit 5865) (ec27162_7006_1_3059 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 582760)) (ec27162_7006_1_2082 A D κ H c B K S))) (ec27162_7006_1_3068 A D κ H c B K S (ec27162_7006_1_3066 A D κ H c B K S) ec27162_7006_1_652 (nat_lit 256) (ec27162_7006_1_3057 A D κ H c B K S ec27162_7006_1_207 (ec27162_7006_1_3066 A D κ H c B K S) ec27162_7006_1_1170 (ec27162_7006_1_3069 A D κ H c B K S))) (ec27162_7006_1_3044 A D κ H c B K S g h))) (ec27162_7006_1_3073 A D κ H c B K S ec27162_7006_1_560 Bool.true (nat_lit 1305) (ec27162_7006_1_3061 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_3067 A D κ H c B K S)) (ec27162_7006_1_3065 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec27162_7006_1_3058 A D κ H c B K S) (ec27162_7006_1_3070 A D κ H c B K S) (ec27162_7006_1_1892 A D κ H c B K S)))) (ec27162_7006_1_3062 A D κ H c B K S ec27162_7006_1_500 ec27162_7006_1_417 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_3071 A D κ H c B K S) ec27162_7006_1_329 Bool.true (nat_lit 4294967295) (ec27162_7006_1_3072 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_3071 A D κ H c B K S)) (ec27162_7006_1_3056 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17179869188)) (ec27162_7006_1_3077 A D κ H c B K S)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_3071 A D κ H c B K S) (ec27162_7006_1_3070 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_308 (nat_lit 0) (ec27162_7006_1_3060 A D κ H c B K S ec27162_7006_1_35 (ec27162_7006_1_3070 A D κ H c B K S) ec27162_7006_1_438 (ec27162_7006_1_3076 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_3071 A D κ H c B K S)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_7006_1_1533 A D κ H c B K S)).1 ((ec27162_7006_1_1519 A D κ H c B K S).1 (ec27162_7006_1_3045 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec27162_7006_1_3055 A D κ H c S) (ec27162_7006_1_3050 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_720 A D κ H c S).1 h_1)) ((ec27162_7006_1_1516 A D κ H c B K S).1 (ec27162_7006_1_3045 H B K) (ec27162_7006_1_250 (ec27162_7006_1_1124 A D κ H c S) (Nat.add ec27162_7006_1_481 ec27162_7006_1_664) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_3055 A D κ H c S) (nat_lit 0) ec27162_7006_1_187 (ec27162_7006_1_3049 A D κ H c S) (ec27162_7006_1_3052 A D κ H c S (nat_lit 1) (ec27162_7006_1_3055 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec27162_7006_1_3048 A D κ H c S)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_3047 A D κ H c S) ec27162_7006_1_481 ec27162_7006_1_664 Bool.false Bool.false (ec27162_7006_1_3053 A D κ H c S (ec27162_7006_1_3050 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_378 (nat_lit 0) (ec27162_7006_1_3052 A D κ H c S ec27162_7006_1_8 (ec27162_7006_1_3050 A D κ H c S) (ec27162_7006_1_3054 A D κ H c S) (ec27162_7006_1_3046 A D κ H c S)) (ec27162_7006_1_3049 A D κ H c S) h_1) (ec27162_7006_1_3053 A D κ H c S (ec27162_7006_1_683 A D κ H c S) (ec27162_7006_1_3050 A D κ H c S) ec27162_7006_1_219 ec27162_7006_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_7006_1_3047 A D κ H c S) (ec27162_7006_1_3055 A D κ H c S) ec27162_7006_1_219 (ec27162_7006_1_3051 A D κ H c S (nat_lit 1) (ec27162_7006_1_3055 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec27162_7006_1_3048 A D κ H c S))) (ec27162_7006_1_3051 A D κ H c S ec27162_7006_1_8 (ec27162_7006_1_3050 A D κ H c S) (ec27162_7006_1_3054 A D κ H c S) (ec27162_7006_1_3046 A D κ H c S)) (ec27162_7006_1_729 A D κ H c S).1)))))))) (@Eq.refl.{1} Bool Bool.true)) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_2983 A D κ H c S)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec27162_7006_1_3116 A D κ H c B K S) (ec27162_7006_1_3098 A H) (fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3116 A D κ H c B K S) (ec27162_7006_1_3098 A H)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) (Nat.add ec27162_7006_1_2042 ec27162_7006_1_2081) (ec27162_7006_1_2853 A D κ H c B K S (ec27162_7006_1_3153 A D κ H c B K S ec27162_7006_1_1917 ec27162_7006_1_1992 Bool.true Bool.false (ec27162_7006_1_2598 A D κ H c B K S (ec27162_7006_1_3153 A D κ H c B K S ec27162_7006_1_1484 ec27162_7006_1_1721 Bool.true Bool.false (ec27162_7006_1_3149 A D κ H c B K S ec27162_7006_1_1475 Bool.true (nat_lit 6399) (ec27162_7006_1_2511 A D κ H c B K S (ec27162_7006_1_3141 A D κ H c B K S g h))) (ec27162_7006_1_2594 A D κ H c B K S g))) (ec27162_7006_1_3153 A D κ H c B K S ec27162_7006_1_1915 ec27162_7006_1_1871 Bool.false Bool.false (ec27162_7006_1_3153 A D κ H c B K S ec27162_7006_1_1714 ec27162_7006_1_1766 Bool.false Bool.false (ec27162_7006_1_3149 A D κ H c B K S ec27162_7006_1_1703 Bool.false (nat_lit 6399) (ec27162_7006_1_2603 A D κ H c B K S (ec27162_7006_1_3143 A D κ H c B K S g h))) (ec27162_7006_1_3149 A D κ H c B K S ec27162_7006_1_1751 Bool.false (nat_lit 6399) (ec27162_7006_1_2295 A D κ H c B K S ((ec27162_7006_1_3145 A H).2.2.2.2.1 (ec27162_7006_1_3156 A D κ H c B K S g h h_2))))) (ec27162_7006_1_3153 A D κ H c B K S ec27162_7006_1_1716 ec27162_7006_1_1568 Bool.false Bool.false (ec27162_7006_1_3149 A D κ H c B K S ec27162_7006_1_1702 Bool.false (nat_lit 6399) (ec27162_7006_1_2611 A D κ H c B K S (ec27162_7006_1_3120 A D κ H c B K S (ec27162_7006_1_3144 A H) (ec27162_7006_1_3155 A D κ H c B K S g h) h_2))) (ec27162_7006_1_3149 A D κ H c B K S ec27162_7006_1_1554 Bool.false (nat_lit 6399) (ec27162_7006_1_2335 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false A (ec27162_7006_1_874 B) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.gap' A D κ H c B K g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_7006_1_3144 A H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3144 A H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_7006_1_3145 A H).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H (ec27162_7006_1_1020 A D κ H c B K g))) (ec27162_7006_1_3156 A D κ H c B K S g h h_2)))))))))) (@Eq.refl.{1} Bool Bool.true)) fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec27162_7006_1_3098 A H) (ec27162_7006_1_3116 A D κ H c B K S)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) (Nat.add ec27162_7006_1_2126 ec27162_7006_1_2143) (ec27162_7006_1_2860 A D κ H c B K S g (ec27162_7006_1_3197 A D κ H c B K S ec27162_7006_1_2053 ec27162_7006_1_2086 Bool.true Bool.true (ec27162_7006_1_3197 A D κ H c B K S ec27162_7006_1_1907 ec27162_7006_1_1938 Bool.true Bool.false (ec27162_7006_1_3197 A D κ H c B K S ec27162_7006_1_1681 ec27162_7006_1_1771 Bool.true Bool.false (ec27162_7006_1_3188 A D κ H c B K S ec27162_7006_1_1675 Bool.true (nat_lit 12799) (ec27162_7006_1_2681 A D κ H c B K S (ec27162_7006_1_3207 A D κ H c B K S g h))) (ec27162_7006_1_2803 A D κ H c B K S g)) (ec27162_7006_1_2808 A D κ H c B K S g (ec27162_7006_1_3188 A D κ H c B K S ec27162_7006_1_1815 Bool.false (nat_lit 12799) (ec27162_7006_1_2728 A D κ H c B K S (ec27162_7006_1_3208 A D κ H c B K S g h))))) (ec27162_7006_1_2855 A D κ H c B K S g (ec27162_7006_1_2818 A D κ H c B K S g (ec27162_7006_1_3197 A D κ H c B K S ec27162_7006_1_1773 ec27162_7006_1_1734 Bool.false Bool.false (ec27162_7006_1_3188 A D κ H c B K S ec27162_7006_1_1768 Bool.false (nat_lit 12799) (ec27162_7006_1_2813 A D κ H c B K S (ec27162_7006_1_3209 A D κ H c B K S g h h_1 h_2))) (ec27162_7006_1_3188 A D κ H c B K S ec27162_7006_1_1727 Bool.false (nat_lit 12799) (ec27162_7006_1_2826 A D κ H c B K S (ec27162_7006_1_3170 H K (ec27162_7006_1_3173 H K) (ec27162_7006_1_3210 A D κ H c B K S g h h_1 h_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) (Nat.add ec27162_7006_1_1627 ec27162_7006_1_1828) (ec27162_7006_1_3163 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_7006_1_3173 H K)) ec27162_7006_1_804 (Nat.mul (nat_lit 2) ec27162_7006_1_862) (ec27162_7006_1_3164 H K) (ec27162_7006_1_3176 H K (ec27162_7006_1_3173 H K) ec27162_7006_1_862 (nat_lit 2) (ec27162_7006_1_3165 H K ec27162_7006_1_526 (ec27162_7006_1_3173 H K) (ec27162_7006_1_1725 H K) (ec27162_7006_1_1799 H K))) (nat_lit 49) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec27162_7006_1_2277 H K (ec27162_7006_1_3166 H K ec27162_7006_1_1525 ec27162_7006_1_1639 Bool.false Bool.true (ec27162_7006_1_3166 H K ec27162_7006_1_1146 ec27162_7006_1_1147 Bool.false Bool.false (ec27162_7006_1_3172 H K ec27162_7006_1_1103 Bool.false (nat_lit 99) (ec27162_7006_1_3174 H K ec27162_7006_1_89 ec27162_7006_1_740 ec27162_7006_1_826 ec27162_7006_1_699 (ec27162_7006_1_3165 H K ec27162_7006_1_471 ec27162_7006_1_89 (ec27162_7006_1_3157 H K) (ec27162_7006_1_3161 H K)) (ec27162_7006_1_3178 H K ec27162_7006_1_20 ec27162_7006_1_740 ec27162_7006_1_487 (ec27162_7006_1_2150 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec27162_7006_1_3172 H K ec27162_7006_1_1101 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_3158 H K) (ec27162_7006_1_3163 H K) (ec27162_7006_1_3162 H K) ec27162_7006_1_798 ec27162_7006_1_736 (ec27162_7006_1_3165 H K ec27162_7006_1_362 (ec27162_7006_1_3163 H K) (ec27162_7006_1_1562 H K) (ec27162_7006_1_2085 H K)) (ec27162_7006_1_3178 H K ec27162_7006_1_134 (ec27162_7006_1_3162 H K) ec27162_7006_1_960 (ec27162_7006_1_3160 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27162_7006_1_3175 H K) (ec27162_7006_1_3168 H K) (ec27162_7006_1_2059 A D κ H c B K g) (ec27162_7006_1_3177 H K))))) (ec27162_7006_1_3166 H K ec27162_7006_1_1427 ec27162_7006_1_1120 Bool.false Bool.true (ec27162_7006_1_3172 H K ec27162_7006_1_1391 Bool.false (nat_lit 99) (ec27162_7006_1_3174 H K (ec27162_7006_1_3162 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_3159 H K) ec27162_7006_1_89) ec27162_7006_1_745 ec27162_7006_1_1162 (ec27162_7006_1_3165 H K ec27162_7006_1_134 (ec27162_7006_1_3162 H K) ec27162_7006_1_960 (ec27162_7006_1_3160 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_3158 H K) (ec27162_7006_1_3159 H K) ec27162_7006_1_89 ec27162_7006_1_775 ec27162_7006_1_828 (ec27162_7006_1_3178 H K ec27162_7006_1_237 (ec27162_7006_1_3159 H K) (ec27162_7006_1_1461 H K) (ec27162_7006_1_2129 H K)) (ec27162_7006_1_3178 H K ec27162_7006_1_471 ec27162_7006_1_89 (ec27162_7006_1_3157 H K) (ec27162_7006_1_3161 H K))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec27162_7006_1_3168 H K) (ec27162_7006_1_3167 H K) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec27162_7006_1_695 (ec27162_7006_1_3167 H K) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec27162_7006_1_520 H K)))) (ec27162_7006_1_3172 H K ec27162_7006_1_1087 Bool.true (nat_lit 49) (ec27162_7006_1_1804 H K ec27162_7006_1_283 (ec27162_7006_1_3163 H K) ec27162_7006_1_692 ec27162_7006_1_804 (ec27162_7006_1_3176 H K ec27162_7006_1_157 ec27162_7006_1_682 (nat_lit 2) (ec27162_7006_1_3165 H K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2800)) (ec27162_7006_1_2154 H K))) (ec27162_7006_1_3164 H K) (ec27162_7006_1_3171 H K ec27162_7006_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3163 H K) ec27162_7006_1_283) (ec27162_7006_1_782 H K) ec27162_7006_1_900 (ec27162_7006_1_3170 H K ec27162_7006_1_157 (ec27162_7006_1_3210 A D κ H c B K S g h h_1 h_2)) (ec27162_7006_1_2824 A D κ H c B K S (ec27162_7006_1_2858 A D κ H c B K S g (ec27162_7006_1_3204 A D κ H c B K S ec27162_7006_1_1973 ec27162_7006_1_2083 Bool.true Bool.true (ec27162_7006_1_2829 A D κ H c B K S g (ec27162_7006_1_3204 A D κ H c B K S ec27162_7006_1_1661 ec27162_7006_1_1762 Bool.true Bool.false (ec27162_7006_1_3200 A D κ H c B K S ec27162_7006_1_1640 Bool.true (nat_lit 12799) (ec27162_7006_1_2666 A D κ H c B K S (ec27162_7006_1_3207 A D κ H c B K S g h))) (ec27162_7006_1_2785 A D κ H c B K S g))) (ec27162_7006_1_3204 A D κ H c B K S ec27162_7006_1_1941 ec27162_7006_1_1968 Bool.false Bool.true (ec27162_7006_1_3204 A D κ H c B K S ec27162_7006_1_1802 ec27162_7006_1_1813 Bool.false Bool.false (ec27162_7006_1_3200 A D κ H c B K S ec27162_7006_1_1794 Bool.false (nat_lit 12799) (ec27162_7006_1_2720 A D κ H c B K S (ec27162_7006_1_3208 A D κ H c B K S g h))) (ec27162_7006_1_2710 A D κ H c B K S g)) (ec27162_7006_1_2841 A D κ H c B K S g (ec27162_7006_1_2814 A D κ H c B K S g (ec27162_7006_1_3200 A D κ H c B K S ec27162_7006_1_1741 Bool.false (nat_lit 12799) (ec27162_7006_1_2794 A D κ H c B K S (ec27162_7006_1_3209 A D κ H c B K S g h h_1 h_2))))))))))))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_3212 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (ec27162_7006_1_3211 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_3213 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (by have ec_h := (ec27162_7006_1_3212 A D κ H c B K S g); (try unfold Int.cast Real.instIntCast HMul.hMul instHMul Int.instMul HPow.hPow instHPow NPow.toPow Monoid.toNPow Int.instMonoid Nat.ceil Real.semiring Real.partialOrder FloorRing.toFloorSemiring Real.instRing Real.linearOrder Real.instFloorRing OfNat.ofNat instOfNatAtLeastTwo Real.instNatCast instOfNatNat OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.d at ec_h); exact ec_h)

omit g in
theorem ec27162_7006_1_3214 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H)) → And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H))) (ec27162_7006_1_3213 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_3215 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_3214 A D κ H c B K S g (@Eq.mpr.{0} (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H))) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (ec27162_7006_1_1530 A D κ H c B K S)) ((by (try delta Real.instDivInvMonoid); exact (@ec27162_7006_1_14 (ec27162_7006_1_82 (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec27162_7006_1_218))))) (ec27162_7006_1_93 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec27162_7006_1_218))) (ec27162_7006_1_1522 A D κ H c B K S) H) H) (ec27162_7006_1_1522 A D κ H c B K S) (fun (_a : Real) ↦ @Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp _a)) (@div_mul_cancel₀.{0} Real ec27162_7006_1_218 H (ec27162_7006_1_1522 A D κ H c B K S) (@ec27162_7006_1_66 H ec27162_7006_1_165 (ec27162_7006_1_555 A D κ H c B K g)))))) (@Eq.mpr.{0} (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (ec27162_7006_1_1530 A D κ H c B K S)) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (ec27162_7006_1_1539 A D κ H c B K S)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (ec27162_7006_1_1530 A D κ H c B K S)) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (ec27162_7006_1_1539 A D κ H c B K S))) (@ec27162_7006_1_14 (ec27162_7006_1_1530 A D κ H c B K S) (ec27162_7006_1_1539 A D κ H c B K S) (fun (_a : Real) ↦ @Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) _a) (@Real.exp_log_eq_abs (ec27162_7006_1_1517 A D κ H c B K S) (@id.{0} (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_165) (@cast.{0} (@Ne.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_600) (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_165) (@ec27162_7006_1_1621 A D κ H c B K S (Not (@Eq.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_685)) (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_165) (@ec27162_7006_1_1621 A D κ H c B K S (@Ne.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_267) (Not (@Eq.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_685)) (@ec27162_7006_1_67 ec27162_7006_1_600 ec27162_7006_1_267 (@Ne.{1} Int (ec27162_7006_1_1521 A D κ H c B K S)) ec27162_7006_1_1037) (@ec27162_7006_1_64 (@Eq.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_267) (@Eq.{1} Int (ec27162_7006_1_1521 A D κ H c B K S) ec27162_7006_1_685) Not (ec27162_7006_1_848 (@Eq.{1} Int (ec27162_7006_1_1521 A D κ H c B K S)) ec27162_7006_1_225))) (@Eq.symm.{1} Prop (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_165) (Not (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_685)) (@ec27162_7006_1_1577 A D κ H c B K S (Not (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_267)) (Not (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_685)) (@ec27162_7006_1_1577 A D κ H c B K S (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_265) (Not (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_267)) (ec27162_7006_1_665 (@Ne.{1} Real (ec27162_7006_1_1517 A D κ H c B K S)) ec27162_7006_1_1031) (@ec27162_7006_1_64 (@Eq.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_265) (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_267) Not (@Eq.trans.{1} Prop (@Eq.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_599) (@Eq.{1} Real (ec27162_7006_1_1517 A D κ H c B K S) ec27162_7006_1_442) (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_267) (ec27162_7006_1_835 (@Eq.{1} Real (ec27162_7006_1_1517 A D κ H c B K S)) ec27162_7006_1_1767) (@propext (@Eq.{1} Real (ec27162_7006_1_190 (ec27162_7006_1_1496 A D κ H c B K S)) ec27162_7006_1_616) (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_267) (@ec27162_7006_1_645 (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_267))))) (@ec27162_7006_1_64 (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_267) (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S) ec27162_7006_1_685) Not (ec27162_7006_1_848 (@Eq.{1} Int (ec27162_7006_1_1496 A D κ H c B K S)) ec27162_7006_1_225))))) (@mul_ne_zero.{0} Int Int.instMul ec27162_7006_1_332 ec27162_7006_1_170 (ec27162_7006_1_1441 H B K) (ec27162_7006_1_592 A D κ H c S) (@pow_ne_zero.{0} Int ec27162_7006_1_38 (ec27162_7006_1_672 H K) (@isReduced_of_noZeroDivisors.{0} Int ec27162_7006_1_38 ec27162_7006_1_170) (ec27162_7006_1_1092 B K) (@cast.{0} (@Ne.{1} Real (ec27162_7006_1_723 H K) ec27162_7006_1_165) (@Ne.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_135) (@ec27162_7006_1_875 H K (Not (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_685)) (@Ne.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_135) (@ec27162_7006_1_875 H K (Not (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_267)) (Not (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_685)) (@ec27162_7006_1_875 H K (@Ne.{1} Real (ec27162_7006_1_723 H K) ec27162_7006_1_265) (Not (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_267)) (ec27162_7006_1_665 (@Ne.{1} Real (ec27162_7006_1_723 H K)) ec27162_7006_1_1031) (@ec27162_7006_1_64 (@Eq.{1} Real (ec27162_7006_1_723 H K) ec27162_7006_1_265) (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_267) Not (@Eq.trans.{1} Prop (@Eq.{1} Real (ec27162_7006_1_723 H K) ec27162_7006_1_599) (@Eq.{1} Real (ec27162_7006_1_723 H K) ec27162_7006_1_442) (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_267) (ec27162_7006_1_835 (@Eq.{1} Real (ec27162_7006_1_723 H K)) ec27162_7006_1_1767) (@propext (@Eq.{1} Real (ec27162_7006_1_780 H K) ec27162_7006_1_616) (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_267) (@ec27162_7006_1_645 (ec27162_7006_1_672 H K) ec27162_7006_1_267))))) (ec27162_7006_1_1636 H K)) (@Eq.symm.{1} Prop (@Ne.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_135) (Not (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_685)) (@Eq.trans.{1} Prop (@Ne.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_135) (@Ne.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_267) (Not (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_685)) (@ec27162_7006_1_67 ec27162_7006_1_135 ec27162_7006_1_267 (@Ne.{1} Int (ec27162_7006_1_672 H K)) ec27162_7006_1_1037) (ec27162_7006_1_1636 H K)))) (@ec27162_7006_1_66 (ec27162_7006_1_723 H K) ec27162_7006_1_165 (ec27162_7006_1_1377 H K)))) (ec27162_7006_1_251 A D κ H c S))))))) (@Eq.refl.{1} Real (ec27162_7006_1_1539 A D κ H c B K S))))

omit g in
theorem ec27162_7006_1_3216 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H)))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2943 A D κ H c B K S g (ec27162_7006_1_3215 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_3217 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H))))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2868 A D κ H c B K S g (ec27162_7006_1_3216 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_3218 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_7006_1_512 H K) (ec27162_7006_1_978 H K)) (ec27162_7006_1_723 H K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H)))))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @And.intro (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_7006_1_512 H K) (ec27162_7006_1_978 H K)) (ec27162_7006_1_723 H K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H)))))) ((by have ec_h := (@And.intro (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_7006_1_512 H K) (ec27162_7006_1_723 H K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_7006_1_723 H K) (ec27162_7006_1_978 H K)) (ec27162_7006_1_673 H K) (ec27162_7006_1_2059 A D κ H c B K g)); (try unfold LE.le Preorder.toLE at ec_h); exact ec_h)) (ec27162_7006_1_3217 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_3219 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_7006_1_512 H K) (ec27162_7006_1_978 H K)) (ec27162_7006_1_723 H K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 T H)))))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Exists.intro.{1} Real (fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_7006_1_512 H K) (ec27162_7006_1_978 H K)) (ec27162_7006_1_723 H K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 T H))))))) (ec27162_7006_1_1582 A D κ H c B K S) (ec27162_7006_1_3218 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_3220 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Exists.{1} Nat fun (L : Nat) ↦ @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_7006_1_512 H K) (ec27162_7006_1_978 H K)) (ec27162_7006_1_723 H K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_25 L) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_7006_1_100 (ec27162_7006_1_73 (ec27162_7006_1_191 (ec27162_7006_1_859 H K L) (ec27162_7006_1_592 A D κ H c S)))) (Real.exp (ec27162_7006_1_241 T H)))))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Exists.intro.{1} Nat (fun (L : Nat) ↦ @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_7006_1_512 H K) (ec27162_7006_1_978 H K)) (ec27162_7006_1_723 H K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_25 L) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_7006_1_100 (ec27162_7006_1_73 (ec27162_7006_1_191 (ec27162_7006_1_859 H K L) (ec27162_7006_1_592 A D κ H c S)))) (Real.exp (ec27162_7006_1_241 T H))))))) (ec27162_7006_1_1092 B K) (ec27162_7006_1_3219 A D κ H c B K S g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Pick the digit base and exponent so the modulus is much bigger than all
scaled monomial values. -/
lemma modulus :
    ∃ (θ : ℤ) (L : ℕ) (T : ℝ), (θ : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K)) ∧
      L ≤ K * B ∧ B / 10 ≤ T ∧ T ≤ B ∧
      |(↑(θ ^ L * S.z₀ S.d) : ℝ)| = exp (T * H) := by
  exact (@Exists.intro Int (fun (θ : Int) ↦ @Exists Nat fun (L : Nat) ↦ @Exists Real fun (T : Real) ↦ And (@Membership.mem Real (Set Real) (@Set.instMembership Real) (@Set.Icc Real Real.instPreorder (ec27162_7006_1_512 H K) (ec27162_7006_1_978 H K)) (ec27162_7006_1_73 θ)) (And (@LE.le Real Real.instLE (ec27162_7006_1_25 L) (ec27162_7006_1_313 B K)) (And (@LE.le Real Real.instLE (ec27162_7006_1_868 B) T) (And (@LE.le Real Real.instLE T B) (@Eq Real (ec27162_7006_1_100 (ec27162_7006_1_73 (ec27162_7006_1_191 (ec27162_7006_1_507 θ L) (ec27162_7006_1_592 A D κ H c S)))) (Real.exp (ec27162_7006_1_241 T H))))))) (ec27162_7006_1_672 H K) (ec27162_7006_1_3220 A D κ H c B K S g))

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec24948_5651_1_261 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_249

@[reducible] noncomputable def ec24948_5651_1_265 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_249

@[reducible] noncomputable def ec24948_5651_1_267 :
    Nat :=
  ec24948_5651_1_265 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_277 :
    Nat :=
  ec24948_5651_1_261 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_299 :
    Nat :=
  ec24948_5651_1_265 ec24948_5651_1_12

@[reducible] noncomputable def ec24948_5651_1_322 :
    Nat :=
  ec24948_5651_1_261 ec24948_5651_1_108

@[reducible] noncomputable def ec24948_5651_1_336 :
    Nat :=
  ec24948_5651_1_265 ec24948_5651_1_108

@[reducible] noncomputable def ec24948_5651_1_354 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_336

@[reducible] noncomputable def ec24948_5651_1_355 :
    Nat :=
  ec24948_5651_1_261 ec24948_5651_1_163

@[reducible] noncomputable def ec24948_5651_1_356 :
    Nat :=
  ec24948_5651_1_265 ec24948_5651_1_163

@[reducible] noncomputable def ec24948_5651_1_374 :
    Nat :=
  ec24948_5651_1_261 ec24948_5651_1_192

@[reducible] noncomputable def ec24948_5651_1_375 :
    Nat :=
  ec24948_5651_1_265 ec24948_5651_1_192

@[reducible] noncomputable def ec24948_5651_1_395 :
    Nat :=
  ec24948_5651_1_265 ec24948_5651_1_205

@[reducible] noncomputable def ec24948_5651_1_396 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5651_1_374

@[reducible] noncomputable def ec24948_5651_1_397 :
    Nat :=
  ec24948_5651_1_261 ec24948_5651_1_205

@[reducible] noncomputable def ec24948_5651_1_455 :
    Nat :=
  Nat.add ec24948_5651_1_322 ec24948_5651_1_267

@[reducible] noncomputable def ec24948_5651_1_466 :
    Nat :=
  Nat.add ec24948_5651_1_299 ec24948_5651_1_336

@[reducible] noncomputable def ec24948_5651_1_473 :
    Nat :=
  ec24948_5651_1_44 ec24948_5651_1_455

@[reducible] noncomputable def ec24948_5651_1_479 :
    Nat :=
  Nat.add ec24948_5651_1_277 ec24948_5651_1_375

@[reducible] noncomputable def ec24948_5651_1_491 :
    Nat :=
  ec24948_5651_1_44 ec24948_5651_1_479

@[reducible] noncomputable def ec24948_5651_1_523 :
    Nat :=
  Nat.add ec24948_5651_1_355 ec24948_5651_1_395

@[reducible] noncomputable def ec24948_5651_1_525 :
    Nat :=
  Nat.add ec24948_5651_1_396 ec24948_5651_1_356

@[reducible] noncomputable def ec24948_5651_1_603 :
    Nat :=
  Nat.add ec24948_5651_1_354 ec24948_5651_1_473

@[reducible] noncomputable def ec24948_5651_1_622 :
    Nat :=
  Nat.add ec24948_5651_1_397 ec24948_5651_1_466

@[reducible] noncomputable def ec24948_5651_1_780 :
    Nat :=
  Nat.add ec24948_5651_1_491 ec24948_5651_1_603

@[reducible] noncomputable def ec24948_5651_1_792 :
    Nat :=
  Nat.add ec24948_5651_1_622 ec24948_5651_1_525

@[reducible] noncomputable def ec24948_5651_1_886 :
    Nat :=
  Nat.add ec24948_5651_1_523 ec24948_5651_1_792

theorem ec24948_5651_1_1011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5651_1_89 T) ec24948_5651_1_226) ec24948_5651_1_241) (ec24948_5651_1_560 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5651_1_89 T) ec24948_5651_1_226) (ec24948_5651_1_560 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_274 (ec24948_5651_1_560 g) (ec24948_5651_1_560 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (ec24948_5651_1_478 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 ec24948_5651_1_836)

theorem ec24948_5651_1_1012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g) ec24948_5651_1_21 (ec24948_5651_1_632 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g) ec24948_5651_1_21 (ec24948_5651_1_457 g) (ec24948_5651_1_632 g) (ec24948_5651_1_801 g)

theorem ec24948_5651_1_1015 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1010 g T) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1010 g T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_13 (ec24948_5651_1_1010 g T)

theorem ec24948_5651_1_1016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1014 g T) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1014 g T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_13 (ec24948_5651_1_1014 g T)

theorem ec24948_5651_1_1017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_548 g T) (ec24948_5651_1_484 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_259 g T (ec24948_5651_1_446 g) (ec24948_5651_1_345 g) (ec24948_5651_1_548 g T) (ec24948_5651_1_484 g T) (ec24948_5651_1_550 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec24948_5651_1_484 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5651_1_446 g) (ec24948_5651_1_345 g) Bool.false (nat_lit 1) (nat_lit 0) (ec24948_5651_1_159 (ec24948_5651_1_345 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one))

theorem ec24948_5651_1_1041 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)

theorem ec24948_5651_1_1042 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_249 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)

theorem ec24948_5651_1_1043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)

theorem ec24948_5651_1_1044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_249 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)

theorem ec24948_5651_1_1046 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1045 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1045 g T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5651_1_1045 g T)

theorem ec24948_5651_1_1047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5651_1_1045 g T)

theorem ec24948_5651_1_1048 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1045 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1045 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5651_1_1045 g T)

theorem ec24948_5651_1_1049 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5651_1_1045 g T)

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

namespace Extension

variable {F}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def bounded (X : Extension F) : Event fun M : ManySortedModel C => ∀ [M.Basic],
    (∃ n : ℕ, M.degree F ≤ n) → ∃ n : ℕ, M.degree X.N ≤ n := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instLENat a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X))) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X) c))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487)))) fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (k : Nat) ↦ @HPow.hPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat (@NPow.toPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMonoid))) a k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C F)) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C F ec_h0 ec_h1 c))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C F)) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C F ec_h0 ec_h1 c)))))))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instLENat a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X))) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X) c))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487)))) fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (k : Nat) ↦ @HPow.hPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat (@NPow.toPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMonoid))) a k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C F)) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C F ec_h0 ec_h1 c))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C F)) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C F ec_h0 ec_h1 c))))))) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.bound C F ec_h0 ec_h1 X))
  (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (@OAI.NumberTheory.EffectiveVojta.Generic.cons C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instLENat a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X))) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X) c))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487)))) fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (k : Nat) ↦ @HPow.hPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat (@NPow.toPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMonoid))) a k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C F)) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C F ec_h0 ec_h1 c))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C F)) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C F ec_h0 ec_h1 c)))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], (@Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) → @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) instLENat a b) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X))) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) c) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X) c))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487)))) fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (k : Nat) ↦ @HPow.hPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@instHPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat (@NPow.toPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMonoid))) a k) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C F)) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C F ec_h0 ec_h1 c))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn C (@List.nil (OAI.NumberTheory.EffectiveVojta.Fam C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) (@OAI.NumberTheory.EffectiveVojta.Fam.tag C F)) fun (c : C) ↦ @Module.finrank Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.semiring (@Semiring.toAddCommMonoid (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c))))) (@Algebra.toModule Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Rat.commSemiring (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)))) (@DivisionRing.toRatAlgebra (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C F ec_h0 ec_h1 c))))))) M) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (a : @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) ↦
    @Exists.casesOn Nat (fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (fun (x : @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) ↦ @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) a fun (n : Nat) (hn : @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) ↦
      have h := ticket;
      @Exists.casesOn Nat (fun (k : Nat) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) k)) (fun (x : @Exists Nat fun (k : Nat) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) k)) ↦ @Exists Nat fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.exists_natCast_of_le C M inst (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) n hn) fun (k : Nat) (hk : @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) k)) ↦ @Exists.intro Nat (fun (n : Nat) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) n)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) k k) (@Eq.mpr (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) k k))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@HPow.hPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Nat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@instHPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Nat (@NPow.toPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Semiring.toMonoid (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN C M inst)))))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@AddMonoidWithOne.toNatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@AddCommMonoidWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@NonAssocSemiring.toAddCommMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Semiring.toNonAssocSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN C M inst)))))) k) k)) (@id (@Eq Prop (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) k k))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@HPow.hPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Nat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@instHPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Nat (@NPow.toPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Semiring.toMonoid (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN C M inst)))))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@AddMonoidWithOne.toNatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@AddCommMonoidWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@NonAssocSemiring.toAddCommMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Semiring.toNonAssocSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN C M inst)))))) k) k))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Prop (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@AddMonoidWithOne.toNatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@AddCommMonoidWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@NonAssocSemiring.toAddCommMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Semiring.toNonAssocSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN C M inst)))))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) k k)) (@HPow.hPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Nat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@instHPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Nat (@NPow.toPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Semiring.toMonoid (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN C M inst)))))) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@AddMonoidWithOne.toNatCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@AddCommMonoidWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@NonAssocSemiring.toAddCommMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@Semiring.toNonAssocSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN C M inst)))))) k) k) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) _a) (@Nat.cast_pow (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN C M inst)) k k))) (@Eq.mp (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pow C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (fun (c : C) ↦ @NPow.toPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMonoid)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1))) (@LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pow C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (fun (c : C) ↦ @NPow.toPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMonoid)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) k) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) k))) (@congrArg (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M F ec_h0 ec_h1) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) k) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) ↦ @LE.le (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.N C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.field C F ec_h0 ec_h1 X) (@OAI.NumberTheory.EffectiveVojta.Transfer.Extension.nf C F ec_h0 ec_h1 X)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pow C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (fun (c : C) ↦ @NPow.toPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) (@Monoid.toNPow (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) c) Nat.instMonoid)) _a _a)) hk) h)))))

end Extension
end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


