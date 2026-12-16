-- Prove2me | Definitions.hex_70.hex_e4.Def_OAIQ844VE185
-- name    : OAIQ844VE185
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:08:24.92359+00:00
-- url     : https://prove2.me/theorems/70e47301-b558-5de0-8fed-302d48b692e8
-- title:
--   Definitions bundle OAIQ844VE185 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 389 declarations of OpenAI's Lean: 363 definitions and 26 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Algorithm.Violations`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_100`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_101`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_102`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_103`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_104`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_105`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_106`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_107`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_108`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_109`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_110`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_111`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_112`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_113`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_114`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_115`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_116`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_117`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_118`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_119`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_120`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_121`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_122`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_123`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_124`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_125`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_126`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_127`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_128`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_129`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_130`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_131`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_132`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_133`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_134`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_135`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_136`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_137`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2426_1_138` and 323 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Algorithm_Violation`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Algorithm/Violation.lean), `NumberTheory_EffectiveVojta_Algorithm_Violation`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE166`, `OAIQ844VE167` and `OAIQ844VE168` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE202`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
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
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_03.hex_c6.Def_OAIQ844VE166
import Definitions.hex_85.hex_2a.Def_OAIQ844VE167
import Definitions.hex_61.hex_44.Def_OAIQ844VE168

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_Violation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of a violation

Identify the internal predicate `Bad` with a violation of the inequality.
The interpretation works uniformly for quoted standard codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

open ManySortedModel

variable (M : ManySortedModel World)

set_option synthInstance.maxSize 12288

@[reducible] noncomputable def ec71327_2426_1_69 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_61 ec71327_2426_1_67

@[reducible] noncomputable def ec71327_2426_1_70 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  ec71327_2426_1_64 ec71327_2426_1_67

@[reducible] noncomputable def ec71327_2426_1_71 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2426_1_60 (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2426_1_60 ec71327_2426_1_59)) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2426_1_57 (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2426_1_57 ec71327_2426_1_55))

@[reducible] noncomputable def ec71327_2426_1_72 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_8 ec71327_2426_1_61 ec71327_2426_1_68

@[reducible] noncomputable def ec71327_2426_1_73 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_72 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B ec71327_2426_1_72) A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_72

@[reducible] noncomputable def ec71327_2426_1_74 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_22 ec71327_2426_1_72

@[reducible] noncomputable def ec71327_2426_1_75 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_74 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B ec71327_2426_1_74) A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_74

@[reducible] noncomputable def ec71327_2426_1_76 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_20 ec71327_2426_1_74

@[reducible] noncomputable def ec71327_2426_1_77 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_76 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B ec71327_2426_1_76) A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_76

@[reducible] noncomputable def ec71327_2426_1_78 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_22 ec71327_2426_1_76

@[reducible] noncomputable def ec71327_2426_1_79 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_78 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B ec71327_2426_1_78) A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_78

@[reducible] noncomputable def ec71327_2426_1_80 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_22 ec71327_2426_1_78

@[reducible] noncomputable def ec71327_2426_1_81 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_78 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_78) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_79 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_82 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_80 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B ec71327_2426_1_80) A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_80

@[reducible] noncomputable def ec71327_2426_1_83 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_80 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_84 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_20 ec71327_2426_1_80

@[reducible] noncomputable def ec71327_2426_1_85 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_80 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_82 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_86 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B ec71327_2426_1_84) A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84

@[reducible] noncomputable def ec71327_2426_1_87 :
    (A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84

@[reducible] noncomputable def ec71327_2426_1_88 :
    {A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84

@[reducible] noncomputable def ec71327_2426_1_89 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 B :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84

@[reducible] noncomputable def ec71327_2426_1_90 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84

@[reducible] noncomputable def ec71327_2426_1_91 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_88 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_92 :
    {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 B :=
  @ec71327_2426_1_89 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_93 :
    {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 B :=
  @ec71327_2426_1_89 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_94 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_88 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_95 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_21 ec71327_2426_1_84

@[reducible] noncomputable def ec71327_2426_1_96 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_84) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_86 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_97 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_84) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_86 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_98 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_95 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B ec71327_2426_1_95) A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_95

@[reducible] noncomputable def ec71327_2426_1_99 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_21 ec71327_2426_1_95

@[reducible] noncomputable def ec71327_2426_1_100 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_95 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_95) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_98 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_101 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_95 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_95) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_98 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_102 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B ec71327_2426_1_99) A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99

@[reducible] noncomputable def ec71327_2426_1_103 :
    List.{max 1 1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_21 ec71327_2426_1_99

@[reducible] noncomputable def ec71327_2426_1_104 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_99) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_102 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_105 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_99) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_102 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_106 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_99) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_102 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_107 :
    {A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103

@[reducible] noncomputable def ec71327_2426_1_108 :
    {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 B :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103

@[reducible] noncomputable def ec71327_2426_1_109 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103

@[reducible] noncomputable def ec71327_2426_1_110 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103

@[reducible] noncomputable def ec71327_2426_1_111 :
    (A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 A :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103

@[reducible] noncomputable def ec71327_2426_1_112 :
    {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 B :=
  @ec71327_2426_1_108 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_113 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_107 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_114 :
    {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 B :=
  @ec71327_2426_1_108 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_115 :
    {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 B :=
  @ec71327_2426_1_108 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_116 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_107 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_117 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_107 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_118 :
    {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 B :=
  @ec71327_2426_1_108 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_119 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_114 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_120 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_114 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_121 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_115 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_122 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_33) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_33 :=
  @ec71327_2426_1_114 ec71327_2426_1_33

@[reducible] noncomputable def ec71327_2426_1_123 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_32) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_32 :=
  @ec71327_2426_1_115 ec71327_2426_1_32

@[reducible] noncomputable def ec71327_2426_1_124 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_9 ec71327_2426_1_24) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_9 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_24 :=
  @ec71327_2426_1_108 ec71327_2426_1_9 ec71327_2426_1_24

@[reducible] noncomputable def ec71327_2426_1_125 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec71327_2426_1_14 ec71327_2426_1_32) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (ec71327_2426_1_14 ec71327_2426_1_32) :=
  ec71327_2426_1_111 (ec71327_2426_1_14 ec71327_2426_1_32)

@[reducible] noncomputable def ec71327_2426_1_126 :
    OAI.NumberTheory.EffectiveVojta.Tag → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (ec71327_2426_1_17 ec71327_2426_1_33) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (ec71327_2426_1_17 ec71327_2426_1_33) :=
  ec71327_2426_1_111 (ec71327_2426_1_17 ec71327_2426_1_33)

@[reducible] noncomputable def ec71327_2426_1_127 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec71327_2426_1_43) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_43 :=
  @ec71327_2426_1_108 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort ec71327_2426_1_43

@[reducible] noncomputable def ec71327_2426_1_128 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort :=
  ec71327_2426_1_111 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 204754359930827642523375575) (instOfNatNat (nat_lit 204754359930827642523375575)))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.β.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet OAI.NumberTheory.EffectiveVojta.Algorithm.Params OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.task)

@[reducible] noncomputable def ec71327_2426_1_129 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_9 :=
  ec71327_2426_1_111 ec71327_2426_1_9 (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 317167783302384711628847064) (instOfNatNat (nat_lit 317167783302384711628847064)))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.xs.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet OAI.NumberTheory.EffectiveVojta.Algorithm.Params OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.task)

@[reducible] noncomputable def ec71327_2426_1_130 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_68 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_61 ec71327_2426_1_68) ec71327_2426_1_62 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_68 ec71327_2426_1_62 ec71327_2426_1_61

@[reducible] noncomputable def ec71327_2426_1_131 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_72 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_72) ec71327_2426_1_62 :=
  @ec71327_2426_1_73 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_132 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_74 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_74) ec71327_2426_1_62 :=
  @ec71327_2426_1_75 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_133 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_76 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_76) ec71327_2426_1_62 :=
  @ec71327_2426_1_77 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_134 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_78 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_78) ec71327_2426_1_62 :=
  @ec71327_2426_1_79 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_135 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_80 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) ec71327_2426_1_62 :=
  @ec71327_2426_1_82 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_136 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_62 :=
  @ec71327_2426_1_88 ec71327_2426_1_62

@[reducible] noncomputable def ec71327_2426_1_137 :
    {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_62 B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 B :=
  @ec71327_2426_1_89 ec71327_2426_1_62

@[reducible] noncomputable def ec71327_2426_1_138 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_84) ec71327_2426_1_62 :=
  @ec71327_2426_1_86 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_139 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_95 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_95) ec71327_2426_1_62 :=
  @ec71327_2426_1_98 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_140 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_99) ec71327_2426_1_62 :=
  @ec71327_2426_1_102 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2426_1_141 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_62 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_62 :=
  @ec71327_2426_1_107 ec71327_2426_1_62

@[reducible] noncomputable def ec71327_2426_1_142 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_67 ec71327_2426_1_70

@[reducible] noncomputable def ec71327_2426_1_143 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_85 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_78 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World))

@[reducible] noncomputable def ec71327_2426_1_144 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_116 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World))

@[reducible] noncomputable def ec71327_2426_1_145 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_118 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec71327_2426_1_111 (ec71327_2426_1_18 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) ec71327_2426_1_37 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (n : Nat) ↦ @Nat.cast.{0} (ec71327_2426_1_13 c) instNatCastInt n)

@[reducible] noncomputable def ec71327_2426_1_146 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_33 :=
  ec71327_2426_1_122 (ec71327_2426_1_126 ec71327_2426_1_29 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : ec71327_2426_1_11 c) ↦ @HAdd.hAdd.{0, 0, 0} (ec71327_2426_1_11 c) (ec71327_2426_1_11 c) (ec71327_2426_1_11 c) (@instHAdd.{0} (ec71327_2426_1_11 c) Real.instAdd) a b)

@[reducible] noncomputable def ec71327_2426_1_147 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_58 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_45 :=
  @ec71327_2426_1_108 ec71327_2426_1_58 ec71327_2426_1_45 (ec71327_2426_1_111 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_58 ec71327_2426_1_45) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 576895910129014398635930495) (instOfNatNat (nat_lit 576895910129014398635930495)))) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.HeightReading (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c))

@[reducible] noncomputable def ec71327_2426_1_148 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_85 (ec71327_2426_1_81 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_76 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)))

@[reducible] noncomputable def ec71327_2426_1_149 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_116 (ec71327_2426_1_106 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_95 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)))

@[reducible] noncomputable def ec71327_2426_1_150 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_82 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@ec71327_2426_1_79 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@ec71327_2426_1_77 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_74 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World))))

@[reducible] noncomputable def ec71327_2426_1_151 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_116 (ec71327_2426_1_106 (@ec71327_2426_1_98 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World))))

@[reducible] noncomputable def ec71327_2426_1_152 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_94 (ec71327_2426_1_85 (ec71327_2426_1_81 (@ec71327_2426_1_77 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@ec71327_2426_1_75 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_72 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World))))))

@[reducible] noncomputable def ec71327_2426_1_153 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) ec71327_2426_1_61 :=
  @ec71327_2426_1_82 ec71327_2426_1_61 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@ec71327_2426_1_79 ec71327_2426_1_61 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@ec71327_2426_1_77 ec71327_2426_1_61 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@ec71327_2426_1_75 ec71327_2426_1_61 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@ec71327_2426_1_73 ec71327_2426_1_61 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_68 ec71327_2426_1_61)))))

@[reducible] noncomputable def ec71327_2426_1_154 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_117 (ec71327_2426_1_104 (ec71327_2426_1_100 (ec71327_2426_1_96 ec71327_2426_1_150)))

@[reducible] noncomputable def ec71327_2426_1_155 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_47 :=
  @ec71327_2426_1_93 ec71327_2426_1_47 (ec71327_2426_1_87 (ec71327_2426_1_18 ec71327_2426_1_47) ec71327_2426_1_30 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Prod.mk.{0, 0} (ec71327_2426_1_15 x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_36 x)) ec71327_2426_1_152

@[reducible] noncomputable def ec71327_2426_1_156 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_36 :=
  @ec71327_2426_1_93 ec71327_2426_1_36 (@ec71327_2426_1_92 ec71327_2426_1_42 (ec71327_2426_1_87 (ec71327_2426_1_14 ec71327_2426_1_42) ec71327_2426_1_30 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Prod.mk.{0, 0} (ec71327_2426_1_13 x) (ec71327_2426_1_15 x)) (ec71327_2426_1_91 ec71327_2426_1_150))

@[reducible] noncomputable def ec71327_2426_1_157 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_28 :=
  @ec71327_2426_1_92 ec71327_2426_1_28 (@ec71327_2426_1_93 ec71327_2426_1_41 (ec71327_2426_1_87 (ec71327_2426_1_18 ec71327_2426_1_41) ec71327_2426_1_30 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Prod.mk.{0, 0} (ec71327_2426_1_15 x) (ec71327_2426_1_13 x)) (ec71327_2426_1_94 ec71327_2426_1_143)) (ec71327_2426_1_91 ec71327_2426_1_83)

@[reducible] noncomputable def ec71327_2426_1_158 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_78) ec71327_2426_1_62 :=
  ec71327_2426_1_134 (ec71327_2426_1_133 (ec71327_2426_1_132 (ec71327_2426_1_131 (ec71327_2426_1_130 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_66 ec71327_2426_1_62 ec71327_2426_1_62 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_5 ec71327_2426_1_62))))))

@[reducible] noncomputable def ec71327_2426_1_159 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_145 (ec71327_2426_1_113 (ec71327_2426_1_105 (ec71327_2426_1_101 (ec71327_2426_1_97 ec71327_2426_1_143))))

@[reducible] noncomputable def ec71327_2426_1_160 :
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) :=
  fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c)))

@[reducible] noncomputable def ec71327_2426_1_161 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_33 :=
  ec71327_2426_1_146 (ec71327_2426_1_120 (ec71327_2426_1_146 ec71327_2426_1_144) (ec71327_2426_1_111 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775216832586434758261055) (instOfNatNat (nat_lit 161775216832586434758261055)))) ec71327_2426_1_10) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @HDiv.hDiv.{0, 0, 0} Real (ec71327_2426_1_11 c) Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (Real.log (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@NumberField.discr.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c))))) (@Nat.cast.{0} (ec71327_2426_1_11 c) Real.instNatCast (@Module.finrank.{0, 0} Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) Rat.semiring (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (ec71327_2426_1_160 c)) (@Algebra.toModule.{0, 0} Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) Rat.commSemiring (ec71327_2426_1_160 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c)))))))

@[reducible] noncomputable def ec71327_2426_1_162 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_61 :=
  @ec71327_2426_1_88 ec71327_2426_1_61 ec71327_2426_1_153

@[reducible] noncomputable def ec71327_2426_1_163 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_84) ec71327_2426_1_61 :=
  @ec71327_2426_1_86 ec71327_2426_1_61 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_153

@[reducible] noncomputable def ec71327_2426_1_164 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) ec71327_2426_1_62 :=
  ec71327_2426_1_135 (ec71327_2426_1_134 (ec71327_2426_1_133 (ec71327_2426_1_132 (ec71327_2426_1_131 (ec71327_2426_1_130 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_66 ec71327_2426_1_62))))))

@[reducible] noncomputable def ec71327_2426_1_165 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_36 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_40 :=
  @ec71327_2426_1_89 ec71327_2426_1_36 ec71327_2426_1_40 ec71327_2426_1_155

@[reducible] noncomputable def ec71327_2426_1_166 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_118 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec71327_2426_1_111 (ec71327_2426_1_18 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) ec71327_2426_1_37 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (n : Nat) ↦ @Nat.cast.{0} (ec71327_2426_1_19 c) Rat.instNatCast n) (ec71327_2426_1_113 (ec71327_2426_1_105 (ec71327_2426_1_101 (ec71327_2426_1_97 ec71327_2426_1_148))))

@[reducible] noncomputable def ec71327_2426_1_167 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_120 ec71327_2426_1_161

@[reducible] noncomputable def ec71327_2426_1_168 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_80) ec71327_2426_1_62 :=
  ec71327_2426_1_135 ec71327_2426_1_158

@[reducible] noncomputable def ec71327_2426_1_169 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_95) ec71327_2426_1_61 :=
  @ec71327_2426_1_98 ec71327_2426_1_61 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_163

@[reducible] noncomputable def ec71327_2426_1_170 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_115 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec71327_2426_1_111 (ec71327_2426_1_14 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) ec71327_2426_1_25 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (n : Int) ↦ @Int.cast.{0} (ec71327_2426_1_19 c) Rat.instIntCast n) ec71327_2426_1_154

@[reducible] noncomputable def ec71327_2426_1_171 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_62 :=
  ec71327_2426_1_136 ec71327_2426_1_164

@[reducible] noncomputable def ec71327_2426_1_172 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_84) ec71327_2426_1_62 :=
  ec71327_2426_1_138 ec71327_2426_1_164

@[reducible] noncomputable def ec71327_2426_1_173 :
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) :=
  fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c)))

@[reducible] noncomputable def ec71327_2426_1_174 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_93 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@ec71327_2426_1_93 ec71327_2426_1_31 (ec71327_2426_1_87 (ec71327_2426_1_18 ec71327_2426_1_31) ec71327_2426_1_34 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : ec71327_2426_1_15 c) ↦ @LE.le.{0} (ec71327_2426_1_15 c) instLENat a b) (ec71327_2426_1_87 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (OAI.NumberTheory.EffectiveVojta.Tag.join (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 319761681799235783144942505) (instOfNatNat (nat_lit 319761681799235783144942505)))) ec71327_2426_1_10) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Module.finrank.{0, 0} Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) Rat.semiring (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (ec71327_2426_1_173 c)) (@Algebra.toModule.{0, 0} Rat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) Rat.commSemiring (ec71327_2426_1_173 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort c) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field c)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.World.field OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf c))))) ec71327_2426_1_152

@[reducible] noncomputable def ec71327_2426_1_175 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_32 :=
  ec71327_2426_1_123 (ec71327_2426_1_125 ec71327_2426_1_26 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : ec71327_2426_1_13 c) ↦ @HMul.hMul.{0, 0, 0} (ec71327_2426_1_13 c) (ec71327_2426_1_13 c) (ec71327_2426_1_13 c) (@instHMul.{0} (ec71327_2426_1_13 c) Int.instMul) a b) ec71327_2426_1_159

@[reducible] noncomputable def ec71327_2426_1_176 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_62 :=
  ec71327_2426_1_136 ec71327_2426_1_168

@[reducible] noncomputable def ec71327_2426_1_177 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_84) ec71327_2426_1_62 :=
  ec71327_2426_1_138 ec71327_2426_1_168

@[reducible] noncomputable def ec71327_2426_1_178 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 :=
  ec71327_2426_1_90 ec71327_2426_1_174

@[reducible] noncomputable def ec71327_2426_1_179 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_121 ec71327_2426_1_175

@[reducible] noncomputable def ec71327_2426_1_180 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_99) ec71327_2426_1_61 :=
  @ec71327_2426_1_102 ec71327_2426_1_61 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_169

@[reducible] noncomputable def ec71327_2426_1_181 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_95) ec71327_2426_1_62 :=
  ec71327_2426_1_139 ec71327_2426_1_172

@[reducible] noncomputable def ec71327_2426_1_182 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_36 :=
  ec71327_2426_1_156 (ec71327_2426_1_94 ec71327_2426_1_148)

@[reducible] noncomputable def ec71327_2426_1_183 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_178

@[reducible] noncomputable def ec71327_2426_1_184 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_95) ec71327_2426_1_62 :=
  ec71327_2426_1_139 ec71327_2426_1_177

@[reducible] noncomputable def ec71327_2426_1_185 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_35 :=
  @ec71327_2426_1_112 ec71327_2426_1_35 (ec71327_2426_1_111 (ec71327_2426_1_12 ec71327_2426_1_35) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000109000732001360) (instOfNatNat (nat_lit 1000109000732001360)))) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : ec71327_2426_1_19 c) ↦ @HDiv.hDiv.{0, 0, 0} (ec71327_2426_1_19 c) (ec71327_2426_1_19 c) (ec71327_2426_1_19 c) (@instHDiv.{0} (ec71327_2426_1_19 c) Rat.instDiv) a b) ec71327_2426_1_170

@[reducible] noncomputable def ec71327_2426_1_186 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_61 :=
  @ec71327_2426_1_107 ec71327_2426_1_61 ec71327_2426_1_180

@[reducible] noncomputable def ec71327_2426_1_187 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_99) ec71327_2426_1_62 :=
  ec71327_2426_1_140 ec71327_2426_1_181

@[reducible] noncomputable def ec71327_2426_1_188 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_112 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_185

@[reducible] noncomputable def ec71327_2426_1_189 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@List.cons.{1} (OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_99) ec71327_2426_1_62 :=
  ec71327_2426_1_140 ec71327_2426_1_184

@[reducible] noncomputable def ec71327_2426_1_190 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_62 :=
  ec71327_2426_1_141 ec71327_2426_1_187

@[reducible] noncomputable def ec71327_2426_1_191 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_179 (ec71327_2426_1_145 (ec71327_2426_1_111 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 327666336181190127361371544) (instOfNatNat (nat_lit 327666336181190127361371544)))) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.slack.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet OAI.NumberTheory.EffectiveVojta.Algorithm.Params OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.task)))

@[reducible] noncomputable def ec71327_2426_1_192 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_45 :=
  @ec71327_2426_1_108 ec71327_2426_1_56 ec71327_2426_1_45 (ec71327_2426_1_111 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_56 ec71327_2426_1_45) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 10752202882006647069736956) (instOfNatNat (nat_lit 10752202882006647069736956)))) fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ContactReading (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.field x) (OAI.NumberTheory.EffectiveVojta.Algorithm.World.nf x)) ec71327_2426_1_186

@[reducible] noncomputable def ec71327_2426_1_193 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_62 :=
  ec71327_2426_1_141 ec71327_2426_1_189

@[reducible] noncomputable def ec71327_2426_1_194 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_69 :=
  @ec71327_2426_1_137 ec71327_2426_1_69 (ec71327_2426_1_87 (ec71327_2426_1_63 ec71327_2426_1_69) ec71327_2426_1_30 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_62 x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_61 x)) ec71327_2426_1_171

@[reducible] noncomputable def ec71327_2426_1_195 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_43 :=
  ec71327_2426_1_127 ec71327_2426_1_192

@[reducible] noncomputable def ec71327_2426_1_196 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_32 :=
  ec71327_2426_1_123 (ec71327_2426_1_125 ec71327_2426_1_29 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : ec71327_2426_1_13 c) ↦ @HAdd.hAdd.{0, 0, 0} (ec71327_2426_1_13 c) (ec71327_2426_1_13 c) (ec71327_2426_1_13 c) (@instHAdd.{0} (ec71327_2426_1_13 c) Int.instAdd) a b) ec71327_2426_1_191

@[reducible] noncomputable def ec71327_2426_1_197 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_45 :=
  ec71327_2426_1_147 ec71327_2426_1_190

@[reducible] noncomputable def ec71327_2426_1_198 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_43 :=
  ec71327_2426_1_195 ec71327_2426_1_128

@[reducible] noncomputable def ec71327_2426_1_199 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_61 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_67 :=
  @ec71327_2426_1_89 ec71327_2426_1_61 ec71327_2426_1_67 ec71327_2426_1_194

@[reducible] noncomputable def ec71327_2426_1_200 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_45 :=
  ec71327_2426_1_147 ec71327_2426_1_193

@[reducible] noncomputable def ec71327_2426_1_201 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_121 ec71327_2426_1_196

@[reducible] noncomputable def ec71327_2426_1_202 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_43 :=
  ec71327_2426_1_127 ec71327_2426_1_197

@[reducible] noncomputable def ec71327_2426_1_203 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_142 :=
  @ec71327_2426_1_137 ec71327_2426_1_142 (ec71327_2426_1_87 (ec71327_2426_1_63 ec71327_2426_1_142) ec71327_2426_1_30 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_62 x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_67 x)) ec71327_2426_1_176

@[reducible] noncomputable def ec71327_2426_1_204 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_9 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_24 :=
  ec71327_2426_1_124 ec71327_2426_1_198

@[reducible] noncomputable def ec71327_2426_1_205 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_43 :=
  ec71327_2426_1_127 ec71327_2426_1_200

@[reducible] noncomputable def ec71327_2426_1_206 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_43 :=
  ec71327_2426_1_202 ec71327_2426_1_128

@[reducible] noncomputable def ec71327_2426_1_207 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_24 :=
  ec71327_2426_1_204 ec71327_2426_1_129

@[reducible] noncomputable def ec71327_2426_1_208 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_43 :=
  ec71327_2426_1_205 ec71327_2426_1_128

@[reducible] noncomputable def ec71327_2426_1_209 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_9 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_24 :=
  ec71327_2426_1_124 ec71327_2426_1_206

@[reducible] noncomputable def ec71327_2426_1_210 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_119 ec71327_2426_1_207

@[reducible] noncomputable def ec71327_2426_1_211 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_9 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_24 :=
  ec71327_2426_1_124 ec71327_2426_1_208

@[reducible] noncomputable def ec71327_2426_1_212 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_67 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_70 :=
  @ec71327_2426_1_89 ec71327_2426_1_67 ec71327_2426_1_70 ec71327_2426_1_203

@[reducible] noncomputable def ec71327_2426_1_213 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_24 :=
  ec71327_2426_1_209 ec71327_2426_1_129

@[reducible] noncomputable def ec71327_2426_1_214 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_40 :=
  ec71327_2426_1_165 ec71327_2426_1_182

@[reducible] noncomputable def ec71327_2426_1_215 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_24 :=
  ec71327_2426_1_211 ec71327_2426_1_129

@[reducible] noncomputable def ec71327_2426_1_216 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_119 ec71327_2426_1_213

@[reducible] noncomputable def ec71327_2426_1_217 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_210 ec71327_2426_1_144

@[reducible] noncomputable def ec71327_2426_1_218 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_188 ec71327_2426_1_166

@[reducible] noncomputable def ec71327_2426_1_219 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_119 ec71327_2426_1_215

@[reducible] noncomputable def ec71327_2426_1_220 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_201 (ec71327_2426_1_117 (ec71327_2426_1_104 (ec71327_2426_1_100 (ec71327_2426_1_96 ec71327_2426_1_83))))

@[reducible] noncomputable def ec71327_2426_1_221 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_110 ec71327_2426_1_217

@[reducible] noncomputable def ec71327_2426_1_222 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_49 :=
  @ec71327_2426_1_89 ec71327_2426_1_40 ec71327_2426_1_49 (ec71327_2426_1_87 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_40 ec71327_2426_1_49) ec71327_2426_1_30 fun (x : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_40 x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_28 x)) ec71327_2426_1_214

@[reducible] noncomputable def ec71327_2426_1_223 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_109 ec71327_2426_1_221

@[reducible] noncomputable def ec71327_2426_1_224 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_28 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_46 :=
  @ec71327_2426_1_89 ec71327_2426_1_28 ec71327_2426_1_46 ec71327_2426_1_222

@[reducible] noncomputable def ec71327_2426_1_225 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_112 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec71327_2426_1_111 (ec71327_2426_1_12 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062692034693203868) (instOfNatNat (nat_lit 489419801062692034693203868)))) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (n : Rat) ↦ @Rat.cast.{0} (ec71327_2426_1_11 c) Real.instRatCast n) ec71327_2426_1_218

@[reducible] noncomputable def ec71327_2426_1_226 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_115 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec71327_2426_1_111 (ec71327_2426_1_14 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) ec71327_2426_1_25 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (n : Int) ↦ @Int.cast.{0} (ec71327_2426_1_11 c) Real.instIntCast n) ec71327_2426_1_220

@[reducible] noncomputable def ec71327_2426_1_227 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_216 ec71327_2426_1_149

@[reducible] noncomputable def ec71327_2426_1_228 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_110 ec71327_2426_1_227

@[reducible] noncomputable def ec71327_2426_1_229 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_67 :=
  ec71327_2426_1_199 ec71327_2426_1_162

@[reducible] noncomputable def ec71327_2426_1_230 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_219 ec71327_2426_1_151

@[reducible] noncomputable def ec71327_2426_1_231 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_33 :=
  ec71327_2426_1_122 (ec71327_2426_1_126 ec71327_2426_1_26 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : ec71327_2426_1_11 c) ↦ @HMul.hMul.{0, 0, 0} (ec71327_2426_1_11 c) (ec71327_2426_1_11 c) (ec71327_2426_1_11 c) (@instHMul.{0} (ec71327_2426_1_11 c) Real.instMul) a b) ec71327_2426_1_225

@[reducible] noncomputable def ec71327_2426_1_232 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_109 ec71327_2426_1_228

@[reducible] noncomputable def ec71327_2426_1_233 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_110 ec71327_2426_1_230

@[reducible] noncomputable def ec71327_2426_1_234 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_120 ec71327_2426_1_231

@[reducible] noncomputable def ec71327_2426_1_235 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_109 ec71327_2426_1_233

@[reducible] noncomputable def ec71327_2426_1_236 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_234 ec71327_2426_1_149

@[reducible] noncomputable def ec71327_2426_1_237 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_46 :=
  ec71327_2426_1_224 ec71327_2426_1_157

@[reducible] noncomputable def ec71327_2426_1_238 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_167 ec71327_2426_1_236

@[reducible] noncomputable def ec71327_2426_1_239 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_33 :=
  ec71327_2426_1_146 ec71327_2426_1_238

@[reducible] noncomputable def ec71327_2426_1_240 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_120 ec71327_2426_1_239

@[reducible] noncomputable def ec71327_2426_1_241 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_70 :=
  ec71327_2426_1_212 ec71327_2426_1_229

@[reducible] noncomputable def ec71327_2426_1_242 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_52 :=
  @ec71327_2426_1_89 ec71327_2426_1_71 ec71327_2426_1_52 (ec71327_2426_1_87 (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_71 ec71327_2426_1_52) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 450130564837328039138556909) (instOfNatNat (nat_lit 450130564837328039138556909)))) ec71327_2426_1_27) ec71327_2426_1_241

@[reducible] noncomputable def ec71327_2426_1_243 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_51 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  @ec71327_2426_1_89 ec71327_2426_1_51 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_242

@[reducible] noncomputable def ec71327_2426_1_244 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_240 ec71327_2426_1_226

@[reducible] noncomputable def ec71327_2426_1_245 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_119 (@ec71327_2426_1_114 ec71327_2426_1_24 (ec71327_2426_1_111 (ec71327_2426_1_17 ec71327_2426_1_24) ec71327_2426_1_34 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (a b : ec71327_2426_1_11 c) ↦ @LE.le.{0} (ec71327_2426_1_11 c) Real.instLE a b) ec71327_2426_1_151) ec71327_2426_1_244

@[reducible] noncomputable def ec71327_2426_1_246 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_110 ec71327_2426_1_245

@[reducible] noncomputable def ec71327_2426_1_247 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 ec71327_2426_1_246

@[reducible] noncomputable def ec71327_2426_1_248 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_247 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103)

@[reducible] noncomputable def ec71327_2426_1_249 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  ec71327_2426_1_243 ec71327_2426_1_237

@[reducible] noncomputable def ec71327_2426_1_250 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 :=
  ec71327_2426_1_90 ec71327_2426_1_249

@[reducible] noncomputable def ec71327_2426_1_251 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 ec71327_2426_1_250

@[reducible] noncomputable def ec71327_2426_1_252 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_223 ec71327_2426_1_248

@[reducible] noncomputable def ec71327_2426_1_253 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_232 ec71327_2426_1_252

@[reducible] noncomputable def ec71327_2426_1_254 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_103 :=
  ec71327_2426_1_235 ec71327_2426_1_253

@[reducible] noncomputable def ec71327_2426_1_255 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_99 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_254

@[reducible] noncomputable def ec71327_2426_1_256 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_95 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_95 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_255

@[reducible] noncomputable def ec71327_2426_1_257 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_256

@[reducible] noncomputable def ec71327_2426_1_258 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 :=
  ec71327_2426_1_183 ec71327_2426_1_257

@[reducible] noncomputable def ec71327_2426_1_259 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_84 :=
  ec71327_2426_1_251 ec71327_2426_1_258

@[reducible] noncomputable def ec71327_2426_1_260 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_80 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_80 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_259

@[reducible] noncomputable def ec71327_2426_1_261 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_78 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_78 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_260

@[reducible] noncomputable def ec71327_2426_1_262 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_76 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_76 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_261

@[reducible] noncomputable def ec71327_2426_1_263 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_74 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_74 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_262

@[reducible] noncomputable def ec71327_2426_1_264 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_72 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_72 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2426_1_263

@[reducible] noncomputable def ec71327_2426_1_265 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_68 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_68 ec71327_2426_1_61 ec71327_2426_1_264

@[reducible] noncomputable def ec71327_2426_1_266 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_66 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_66 ec71327_2426_1_62 ec71327_2426_1_265

@[reducible] noncomputable def ec71327_2426_1_267 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_5 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_5 ec71327_2426_1_62 ec71327_2426_1_266

@[reducible] noncomputable def ec71327_2426_1_268 :
    (∀ (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_267 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_267) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2426_1_267

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def unfoldBad : Event fun M : ManySortedModel World =>
    ∀ K A D b (p : M.Z) (q l : M.N) (z : M.Z),
    task.iBad M (M.pair K (M.pair A D))
        (M.pair (M.pair b (M.pair p q)) (M.pair l z)) →
      Violation M K A D b (M.ofRat (M.ofInt p / M.ofNat q))
        (M.ofInt (M.ofNat l * M.ofNat (task.iSlack M) + z)) := by
  exact (ec71327_2426_1_268 fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) (K A : OAI.NumberTheory.EffectiveVojta.HeightCode) (D : OAI.NumberTheory.EffectiveVojta.ContactCode) (b : Nat) (p : Int) (q l : Nat) (z : Int) (a : ec71327_2426_1_27 c (@Prod.mk OAI.NumberTheory.EffectiveVojta.HeightCode (Prod OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) K (@Prod.mk OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode A D)) (@Prod.mk (Prod Nat (Prod Int Nat)) (Prod Nat Int) (@Prod.mk Nat (Prod Int Nat) b (@Prod.mk Int Nat p q)) (@Prod.mk Nat Int l z))) ↦ a)

def Violations : Prop :=
  ∀ [M.Basic] (r : Packet) (p : Params), task.iBad M (M.quote r) (M.quote p) →
    Violation M (M.quote r.1) (M.quote r.2.1) (M.quote r.2.2)
      p.1.1 p.1.2.val (allowance M p.2)

@[reducible] noncomputable def ec71327_2765_1_0 :
    (β : Type) → (inst : Primcodable.{0} OAI.NumberTheory.EffectiveVojta.Recipe) → (inst_1 : Primcodable.{0} β) → (inst_2 : Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Recipe) → (inst_3 : Nonempty.{1} β) → (inst_4 : OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Recipe) → (inst_5 : OAI.NumberTheory.EffectiveVojta.Named β) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Recipe inst inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_1 inst_3 inst_5 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe β) (@Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe β inst inst_1) (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe β inst_4 inst_5) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Recipe

@[reducible] noncomputable def ec71327_2765_1_1 :
    {β : Type} → Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Primcodable.{0} β → Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

theorem ec71327_2765_1_2 :
    Nonempty.{1} Bool :=
  @instNonemptyOfInhabited.{1} Bool instInhabitedBool

@[reducible] noncomputable def ec71327_2765_1_3 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec71327_2765_1_4 :
    (β : Type) → (inst : Primcodable.{0} Nat) → (inst_1 : Primcodable.{0} β) → (inst_2 : Nonempty.{1} Nat) → (inst_3 : Nonempty.{1} β) → (inst_4 : OAI.NumberTheory.EffectiveVojta.Named Nat) → (inst_5 : OAI.NumberTheory.EffectiveVojta.Named β) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat inst inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_1 inst_3 inst_5 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat β) (@Primcodable.prod.{0, 0} Nat β inst inst_1) (@instNonemptyProd.{0, 0} Nat β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat β inst_4 inst_5) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat

@[reducible] noncomputable def ec71327_2765_1_5 :
    Nat → OAI.NumberTheory.EffectiveVojta.RatCode → Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode :=
  @Prod.mk.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode

theorem ec71327_2765_1_6 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

@[reducible] noncomputable def ec71327_2765_1_7 :
    Int → Nat → Prod.{0, 0} Int Nat :=
  @Prod.mk.{0, 0} Int Nat

@[reducible] noncomputable def ec71327_2765_1_8 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode → OAI.NumberTheory.EffectiveVojta.ContactCode :=
  @Prod.snd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode

@[reducible] noncomputable def ec71327_2765_1_9 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec71327_2765_1_10 :
    (β : Type) → (inst : Primcodable.{0} OAI.NumberTheory.EffectiveVojta.HeightCode) → (inst_1 : Primcodable.{0} β) → (inst_2 : Nonempty.{1} OAI.NumberTheory.EffectiveVojta.HeightCode) → (inst_3 : Nonempty.{1} β) → (inst_4 : OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.HeightCode) → (inst_5 : OAI.NumberTheory.EffectiveVojta.Named β) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode inst inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_1 inst_3 inst_5 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : β), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode β) (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.HeightCode β inst_4 inst_5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode β) (@Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode β inst inst_1) (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.HeightCode β inst_4 inst_5) M (@Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode β x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode inst_2 inst_4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_3 inst_5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode inst inst_2 inst_4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_1 inst_3 inst_5 M y)) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode

@[reducible] noncomputable def ec71327_2765_1_11 :
    Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode → OAI.NumberTheory.EffectiveVojta.RatCode :=
  @Prod.snd.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode

theorem ec71327_2765_1_12 :
    Nonempty.{1} Int :=
  @instNonemptyOfInhabited.{1} Int Int.instInhabited

@[reducible] noncomputable def ec71327_2765_1_13 :
    Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode → Nat :=
  @Prod.fst.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode

@[reducible] noncomputable def ec71327_2765_1_14 :
    Nat → Int → Prod.{0, 0} Nat Int :=
  @Prod.mk.{0, 0} Nat Int

@[reducible] noncomputable def ec71327_2765_1_15 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

@[reducible] noncomputable def ec71327_2765_1_16 :
    (β : Type) → (inst : Primcodable.{0} Nat) → (inst_1 : Primcodable.{0} β) → (inst_2 : Nonempty.{1} Nat) → (inst_3 : Nonempty.{1} β) → (inst_4 : OAI.NumberTheory.EffectiveVojta.Named Nat) → (inst_5 : OAI.NumberTheory.EffectiveVojta.Named β) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat inst inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_1 inst_3 inst_5 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : Nat) (y : β), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat β) (@instNonemptyProd.{0, 0} Nat β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat β inst_4 inst_5))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat β) (@Primcodable.prod.{0, 0} Nat β inst inst_1) (@instNonemptyProd.{0, 0} Nat β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat β inst_4 inst_5) M (@Prod.mk.{0, 0} Nat β x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat inst_2 inst_4) (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_3 inst_5) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat inst inst_2 inst_4 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_1 inst_3 inst_5 M y)) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat

@[reducible] noncomputable def ec71327_2765_1_17 :
    OAI.NumberTheory.EffectiveVojta.HeightCode → OAI.NumberTheory.EffectiveVojta.ContactCode → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode :=
  @Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode

@[reducible] noncomputable def ec71327_2765_1_18 :
    Type → Type :=
  Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec71327_2765_1_19 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode → OAI.NumberTheory.EffectiveVojta.HeightCode :=
  @Prod.fst.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode

theorem ec71327_2765_1_20 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec71327_2765_1_21 :
    Primcodable.{0} Int :=
  @Primcodable.ofDenumerable.{0} Int Denumerable.int

@[reducible] noncomputable def ec71327_2765_1_22 :
    (β : Type) → (inst : Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → (inst_1 : Primcodable.{0} β) → (inst_2 : Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → (inst_3 : Nonempty.{1} β) → (inst_4 : OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → (inst_5 : OAI.NumberTheory.EffectiveVojta.Named β) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) inst inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World β inst_1 inst_3 inst_5 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) (@Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β inst inst_1) (@instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β inst_4 inst_5) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

@[reducible] noncomputable def ec71327_2765_1_23 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2765_1_24 :
    Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode → OAI.NumberTheory.EffectiveVojta.Algorithm.Mode → Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode :=
  @Prod.mk.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode

@[reducible] noncomputable def ec71327_2765_1_25 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Int Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec71327_2765_1_26 :
    Primcodable.{0} (List.{0} Nat) :=
  @Primcodable.list.{0} Nat ec71327_2765_1_15

@[reducible] noncomputable def ec71327_2765_1_27 :
    Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode → OAI.NumberTheory.EffectiveVojta.Algorithm.Mode :=
  @Prod.snd.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode

@[reducible] noncomputable def ec71327_2765_1_28 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) → OAI.NumberTheory.EffectiveVojta.HeightCode :=
  @Prod.fst.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)

@[reducible] noncomputable def ec71327_2765_1_29 :
    Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode → Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode :=
  @Prod.fst.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode

@[reducible] noncomputable def ec71327_2765_1_30 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat Int) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat Int OAI.NumberTheory.EffectiveVojta.instNamedNat OAI.NumberTheory.EffectiveVojta.instNamedInt

@[reducible] noncomputable def ec71327_2765_1_31 :
    OAI.NumberTheory.EffectiveVojta.HeightCode → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) :=
  @Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)

@[reducible] noncomputable def ec71327_2765_1_32 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode :=
  @Prod.snd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)

@[reducible] noncomputable def ec71327_2765_1_33 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M :=
  @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.iSlack.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet OAI.NumberTheory.EffectiveVojta.Algorithm.Params OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.task

@[reducible] noncomputable def ec71327_2765_1_34 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2765_1_35 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_25

@[reducible] noncomputable def ec71327_2765_1_36 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat ec71327_2765_1_6 OAI.NumberTheory.EffectiveVojta.instNamedNat

theorem ec71327_2765_1_37 :
    Nonempty.{1} (List.{0} Nat) :=
  @instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec71327_2765_1_6

@[reducible] noncomputable def ec71327_2765_1_38 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Int ec71327_2765_1_12 OAI.NumberTheory.EffectiveVojta.instNamedInt

theorem ec71327_2765_1_39 :
    Nonempty.{1} (Prod.{0, 0} Nat Int) :=
  @instNonemptyProd.{0, 0} Nat Int ec71327_2765_1_6 ec71327_2765_1_12

@[reducible] noncomputable def ec71327_2765_1_40 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat OAI.NumberTheory.EffectiveVojta.RatCode OAI.NumberTheory.EffectiveVojta.instNamedNat ec71327_2765_1_25

@[reducible] noncomputable def ec71327_2765_1_41 :
    Primcodable.{0} (Prod.{0, 0} Int Nat) :=
  @Primcodable.prod.{0, 0} Int Nat ec71327_2765_1_21 ec71327_2765_1_15

theorem ec71327_2765_1_42 :
    Nonempty.{1} (Prod.{0, 0} Int Nat) :=
  @instNonemptyProd.{0, 0} Int Nat ec71327_2765_1_12 ec71327_2765_1_6

@[reducible] noncomputable def ec71327_2765_1_43 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Coeff ec71327_2765_1_35

@[reducible] noncomputable def ec71327_2765_1_44 :
    Primcodable.{0} (Prod.{0, 0} Nat Int) :=
  @Primcodable.prod.{0, 0} Nat Int ec71327_2765_1_15 ec71327_2765_1_21

@[reducible] noncomputable def ec71327_2765_1_45 :
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) :=
  fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Real.instField

@[reducible] noncomputable def ec71327_2765_1_46 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat ec71327_2765_1_6 OAI.NumberTheory.EffectiveVojta.instNamedNat) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat ec71327_2765_1_15 ec71327_2765_1_6 OAI.NumberTheory.EffectiveVojta.instNamedNat

@[reducible] noncomputable def ec71327_2765_1_47 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Int → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Int ec71327_2765_1_12 OAI.NumberTheory.EffectiveVojta.instNamedInt) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Int ec71327_2765_1_21 ec71327_2765_1_12 OAI.NumberTheory.EffectiveVojta.instNamedInt

@[reducible] noncomputable def ec71327_2765_1_48 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_41

theorem ec71327_2765_1_49 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec71327_2765_1_42

@[reducible] noncomputable def ec71327_2765_1_50 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Coeff ec71327_2765_1_48

@[reducible] noncomputable def ec71327_2765_1_51 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec71327_2765_1_3 ec71327_2765_1_35

@[reducible] noncomputable def ec71327_2765_1_52 :
    Primcodable.{0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_15 ec71327_2765_1_41

theorem ec71327_2765_1_53 :
    Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyProd.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_6 ec71327_2765_1_42

@[reducible] noncomputable def ec71327_2765_1_54 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_42 ec71327_2765_1_25

@[reducible] noncomputable def ec71327_2765_1_55 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Mode ec71327_2765_1_39 ec71327_2765_1_30

theorem ec71327_2765_1_56 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Coeff List.instMonad.{0} ec71327_2765_1_49

@[reducible] noncomputable def ec71327_2765_1_57 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec71327_2765_1_51

@[reducible] noncomputable def ec71327_2765_1_58 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat Int) ec71327_2765_1_39 ec71327_2765_1_30

@[reducible] noncomputable def ec71327_2765_1_59 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode ec71327_2765_1_40 ec71327_2765_1_30

@[reducible] noncomputable def ec71327_2765_1_60 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Int Nat) ec71327_2765_1_42 ec71327_2765_1_25

@[reducible] noncomputable def ec71327_2765_1_61 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec71327_2765_1_26 ec71327_2765_1_48

@[reducible] noncomputable def ec71327_2765_1_62 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec71327_2765_1_57

@[reducible] noncomputable def ec71327_2765_1_63 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Int Nat) (@Primcodable.prod.{0, 0} Int Nat ec71327_2765_1_21 ec71327_2765_1_15) (@instNonemptyProd.{0, 0} Int Nat ec71327_2765_1_12 ec71327_2765_1_6) (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Int Nat ec71327_2765_1_21 ec71327_2765_1_15 ec71327_2765_1_12 ec71327_2765_1_6 OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeInt.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

theorem ec71327_2765_1_64 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec71327_2765_1_37 ec71327_2765_1_49

@[reducible] noncomputable def ec71327_2765_1_65 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec71327_2765_1_61

@[reducible] noncomputable def ec71327_2765_1_66 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → OAI.NumberTheory.EffectiveVojta.Algorithm.Mode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Mode ec71327_2765_1_39 ec71327_2765_1_30) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Mode ec71327_2765_1_44 ec71327_2765_1_39 ec71327_2765_1_30

@[reducible] noncomputable def ec71327_2765_1_67 :
    (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → NatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) :=
  fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @AddMonoidWithOne.toNatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c) Real.commRing)))

@[reducible] noncomputable def ec71327_2765_1_68 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → OAI.NumberTheory.EffectiveVojta.RatCode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_42 ec71327_2765_1_25) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_41 ec71327_2765_1_42 ec71327_2765_1_25

@[reducible] noncomputable def ec71327_2765_1_69 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec71327_2765_1_65

@[reducible] noncomputable def ec71327_2765_1_70 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Prod.{0, 0} Int Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Int Nat) ec71327_2765_1_42 ec71327_2765_1_25) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Int Nat) ec71327_2765_1_41 ec71327_2765_1_42 ec71327_2765_1_25

@[reducible] noncomputable def ec71327_2765_1_71 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Prod.{0, 0} Nat Int → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat Int) ec71327_2765_1_39 ec71327_2765_1_30) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat Int) ec71327_2765_1_44 ec71327_2765_1_39 ec71327_2765_1_30

theorem ec71327_2765_1_72 :
    Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) :=
  @instNonemptyProd.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode ec71327_2765_1_53 ec71327_2765_1_39

@[reducible] noncomputable def ec71327_2765_1_73 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) ec71327_2765_1_53 ec71327_2765_1_40

@[reducible] noncomputable def ec71327_2765_1_74 :
    Primcodable.{0} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) :=
  @Primcodable.prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode ec71327_2765_1_52 ec71327_2765_1_44

theorem ec71327_2765_1_75 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} ec71327_2765_1_64

theorem ec71327_2765_1_76 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} ec71327_2765_1_75

@[reducible] noncomputable def ec71327_2765_1_77 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) ec71327_2765_1_53 ec71327_2765_1_40) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) ec71327_2765_1_52 ec71327_2765_1_53 ec71327_2765_1_40

@[reducible] noncomputable def ec71327_2765_1_78 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec71327_2765_1_9 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec71327_2765_1_62 ec71327_2765_1_62

@[reducible] noncomputable def ec71327_2765_1_79 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_41) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec71327_2765_1_42) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_25) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_41 ec71327_2765_1_42 ec71327_2765_1_25 ec71327_2765_1_63

@[reducible] noncomputable def ec71327_2765_1_80 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) ec71327_2765_1_72 ec71327_2765_1_59

@[reducible] noncomputable def ec71327_2765_1_81 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec71327_2765_1_1 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec71327_2765_1_69 ec71327_2765_1_69

theorem ec71327_2765_1_82 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @ec71327_2765_1_20 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec71327_2765_1_76 ec71327_2765_1_76

@[reducible] noncomputable def ec71327_2765_1_83 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec71327_2765_1_9 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec71327_2765_1_62 ec71327_2765_1_78

@[reducible] noncomputable def ec71327_2765_1_84 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → OAI.NumberTheory.EffectiveVojta.Algorithm.Params → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Params ec71327_2765_1_72 ec71327_2765_1_59) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Params ec71327_2765_1_74 ec71327_2765_1_72 ec71327_2765_1_59

@[reducible] noncomputable def ec71327_2765_1_85 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) ec71327_2765_1_72 ec71327_2765_1_59) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) OAI.NumberTheory.EffectiveVojta.Algorithm.Mode) ec71327_2765_1_74 ec71327_2765_1_72 ec71327_2765_1_59

@[reducible] noncomputable def ec71327_2765_1_86 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat (ec71327_2765_1_18 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (ec71327_2765_1_18 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedNat ec71327_2765_1_83

@[reducible] noncomputable def ec71327_2765_1_87 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause ec71327_2765_1_86

@[reducible] noncomputable def ec71327_2765_1_88 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec71327_2765_1_1 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec71327_2765_1_69 ec71327_2765_1_81

@[reducible] noncomputable def ec71327_2765_1_89 :
    Primcodable.{0} (Prod.{0, 0} Nat (ec71327_2765_1_18 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @Primcodable.prod.{0, 0} Nat (ec71327_2765_1_18 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec71327_2765_1_15 ec71327_2765_1_88

@[reducible] noncomputable def ec71327_2765_1_90 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Clause ec71327_2765_1_89

@[reducible] noncomputable def ec71327_2765_1_91 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec71327_2765_1_87 ec71327_2765_1_62

theorem ec71327_2765_1_92 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @ec71327_2765_1_20 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec71327_2765_1_76 ec71327_2765_1_82

@[reducible] noncomputable def ec71327_2765_1_93 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec71327_2765_1_91

@[reducible] noncomputable def ec71327_2765_1_94 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedBool ec71327_2765_1_93

theorem ec71327_2765_1_95 :
    Nonempty.{1} (Prod.{0, 0} Nat (ec71327_2765_1_18 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @instNonemptyProd.{0, 0} Nat (ec71327_2765_1_18 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec71327_2765_1_6 ec71327_2765_1_92

theorem ec71327_2765_1_96 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0} ec71327_2765_1_95

@[reducible] noncomputable def ec71327_2765_1_97 :
    Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec71327_2765_1_90 ec71327_2765_1_69

@[reducible] noncomputable def ec71327_2765_1_98 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @Primcodable.list.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec71327_2765_1_97

@[reducible] noncomputable def ec71327_2765_1_99 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec71327_2765_1_43 ec71327_2765_1_94

@[reducible] noncomputable def ec71327_2765_1_100 :
    Primcodable.{0} (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @Primcodable.prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) Primcodable.bool ec71327_2765_1_98

theorem ec71327_2765_1_101 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec71327_2765_1_96 ec71327_2765_1_76

@[reducible] noncomputable def ec71327_2765_1_102 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))) :=
  @Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec71327_2765_1_50 ec71327_2765_1_100

theorem ec71327_2765_1_103 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) List.instMonad.{0} ec71327_2765_1_101

@[reducible] noncomputable def ec71327_2765_1_104 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec71327_2765_1_87 ec71327_2765_1_87

theorem ec71327_2765_1_105 :
    Nonempty.{1} (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) :=
  @instNonemptyProd.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec71327_2765_1_2 ec71327_2765_1_103

theorem ec71327_2765_1_106 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec71327_2765_1_56 ec71327_2765_1_105

@[reducible] noncomputable def ec71327_2765_1_107 :
    Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) :=
  @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec71327_2765_1_90 ec71327_2765_1_90

@[reducible] noncomputable def ec71327_2765_1_108 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec71327_2765_1_65) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} ec71327_2765_1_75) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec71327_2765_1_57) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Poly ec71327_2765_1_65 ec71327_2765_1_75 ec71327_2765_1_57 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec71327_2765_1_61 ec71327_2765_1_64 ec71327_2765_1_51 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec71327_2765_1_26 ec71327_2765_1_48 ec71327_2765_1_37 ec71327_2765_1_49 ec71327_2765_1_3 ec71327_2765_1_35 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Nat ec71327_2765_1_15 ec71327_2765_1_6 OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) ec71327_2765_1_79))

theorem ec71327_2765_1_109 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec71327_2765_1_96 ec71327_2765_1_96

@[reducible] noncomputable def ec71327_2765_1_110 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2765_1_104 ec71327_2765_1_99

@[reducible] noncomputable def ec71327_2765_1_111 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2765_1_106 ec71327_2765_1_99

@[reducible] noncomputable def ec71327_2765_1_112 :
    Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) :=
  @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2765_1_107 ec71327_2765_1_102

@[reducible] noncomputable def ec71327_2765_1_113 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode ec71327_2765_1_109 ec71327_2765_1_104

theorem ec71327_2765_1_114 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2765_1_109 ec71327_2765_1_106

@[reducible] noncomputable def ec71327_2765_1_115 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_104 ec71327_2765_1_110

@[reducible] noncomputable def ec71327_2765_1_116 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → OAI.NumberTheory.EffectiveVojta.ContactCode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2765_1_106 ec71327_2765_1_99) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2765_1_102 ec71327_2765_1_106 ec71327_2765_1_99

@[reducible] noncomputable def ec71327_2765_1_117 :
    Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) :=
  @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_107 ec71327_2765_1_112

@[reducible] noncomputable def ec71327_2765_1_118 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → OAI.NumberTheory.EffectiveVojta.HeightCode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode ec71327_2765_1_109 ec71327_2765_1_104) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode ec71327_2765_1_107 ec71327_2765_1_109 ec71327_2765_1_104

theorem ec71327_2765_1_119 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_109 ec71327_2765_1_114

@[reducible] noncomputable def ec71327_2765_1_120 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_114 ec71327_2765_1_110

@[reducible] noncomputable def ec71327_2765_1_121 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_114 ec71327_2765_1_110) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_112 ec71327_2765_1_114 ec71327_2765_1_110

@[reducible] noncomputable def ec71327_2765_1_122 :
    OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World :=
  @OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) ec71327_2765_1_119 ec71327_2765_1_115

@[reducible] noncomputable def ec71327_2765_1_123 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet ec71327_2765_1_119 ec71327_2765_1_115) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Algorithm.Params ec71327_2765_1_72 ec71327_2765_1_59) → Prop :=
  @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.iBad.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet OAI.NumberTheory.EffectiveVojta.Algorithm.Params OAI.NumberTheory.EffectiveVojta.Algorithm.fieldSort OAI.NumberTheory.EffectiveVojta.Algorithm.task ec71327_2765_1_119 ec71327_2765_1_72 ec71327_2765_1_115 ec71327_2765_1_59

@[reducible] noncomputable def ec71327_2765_1_124 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Clause ec71327_2765_1_89) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0} ec71327_2765_1_95) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause ec71327_2765_1_86) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Clause ec71327_2765_1_89 ec71327_2765_1_95 ec71327_2765_1_86 (ec71327_2765_1_4 (ec71327_2765_1_18 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec71327_2765_1_15 ec71327_2765_1_88 ec71327_2765_1_6 ec71327_2765_1_92 OAI.NumberTheory.EffectiveVojta.instNamedNat ec71327_2765_1_83 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (ec71327_2765_1_22 (ec71327_2765_1_18 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec71327_2765_1_69 ec71327_2765_1_81 ec71327_2765_1_76 ec71327_2765_1_82 ec71327_2765_1_62 ec71327_2765_1_78 ec71327_2765_1_108 (ec71327_2765_1_22 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec71327_2765_1_69 ec71327_2765_1_69 ec71327_2765_1_76 ec71327_2765_1_76 ec71327_2765_1_62 ec71327_2765_1_62 ec71327_2765_1_108 ec71327_2765_1_108)))

@[reducible] noncomputable def ec71327_2765_1_125 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → OAI.NumberTheory.EffectiveVojta.Packet → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet ec71327_2765_1_119 ec71327_2765_1_115) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Packet ec71327_2765_1_117 ec71327_2765_1_119 ec71327_2765_1_115

@[reducible] noncomputable def ec71327_2765_1_126 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) ec71327_2765_1_119 ec71327_2765_1_115) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) ec71327_2765_1_117 ec71327_2765_1_119 ec71327_2765_1_115

@[reducible] noncomputable def ec71327_2765_1_127 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))))) (@Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec71327_2765_1_50 ec71327_2765_1_100) (@instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec71327_2765_1_56 ec71327_2765_1_105) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec71327_2765_1_43 ec71327_2765_1_94) :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (List.{0} OAI.NumberTheory.EffectiveVojta.Coeff) (Prod.{0, 0} Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)))) ec71327_2765_1_50 ec71327_2765_1_100 ec71327_2765_1_56 ec71327_2765_1_105 ec71327_2765_1_43 ec71327_2765_1_94 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.Coeff ec71327_2765_1_48 ec71327_2765_1_49 ec71327_2765_1_35 ec71327_2765_1_79) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Bool (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) Primcodable.bool ec71327_2765_1_98 ec71327_2765_1_2 ec71327_2765_1_103 OAI.NumberTheory.EffectiveVojta.instNamedBool ec71327_2765_1_93 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeBool.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec71327_2765_1_97 ec71327_2765_1_101 ec71327_2765_1_91 (ec71327_2765_1_0 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec71327_2765_1_90 ec71327_2765_1_69 ec71327_2765_1_96 ec71327_2765_1_76 ec71327_2765_1_87 ec71327_2765_1_62 ec71327_2765_1_124 ec71327_2765_1_108)))

@[reducible] noncomputable def ec71327_2765_1_128 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) (@Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec71327_2765_1_90 ec71327_2765_1_90) (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec71327_2765_1_96 ec71327_2765_1_96) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec71327_2765_1_87 ec71327_2765_1_87) :=
  ec71327_2765_1_0 OAI.NumberTheory.EffectiveVojta.Recipe ec71327_2765_1_90 ec71327_2765_1_90 ec71327_2765_1_96 ec71327_2765_1_96 ec71327_2765_1_87 ec71327_2765_1_87 ec71327_2765_1_124 ec71327_2765_1_124

@[reducible] noncomputable def ec71327_2765_1_129 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_130 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_131 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_36 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_129 M ec71327_2765_1_36

@[reducible] noncomputable def ec71327_2765_1_132 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_129 M ec71327_2765_1_113

@[reducible] noncomputable def ec71327_2765_1_133 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Prop :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_130 M ec71327_2765_1_122) (ec71327_2765_1_126 M (ec71327_2765_1_31 x y)) (@ec71327_2765_1_132 M ec71327_2765_1_120 (ec71327_2765_1_118 M x) (ec71327_2765_1_121 M y))) → (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_130 M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (@ec71327_2765_1_132 M ec71327_2765_1_111 (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) → (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_130 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_129 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_130 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_131 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_130 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_129 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_130 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_131 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_130 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_130 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M

@[reducible] noncomputable def ec71327_2765_1_134 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_135 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_136 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_36 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_134 M ec71327_2765_1_36

@[reducible] noncomputable def ec71327_2765_1_137 :
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_122) (ec71327_2765_1_126 M (ec71327_2765_1_31 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 ec71327_2765_1_120 (ec71327_2765_1_118 M x) (ec71327_2765_1_121 M y))) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_122) (ec71327_2765_1_126 M (ec71327_2765_1_31 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 ec71327_2765_1_120 (ec71327_2765_1_118 M x) (ec71327_2765_1_121 M y))) → (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_113 ec71327_2765_1_111 (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) → (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_113 ec71327_2765_1_111 (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) → (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_122) (ec71327_2765_1_126 M (ec71327_2765_1_31 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 ec71327_2765_1_120 (ec71327_2765_1_118 M x) (ec71327_2765_1_121 M y))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_113 ec71327_2765_1_111 (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) → (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M

@[reducible] noncomputable def ec71327_2765_1_138 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_139 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_140 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_36 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_138 M ec71327_2765_1_36

@[reducible] noncomputable def ec71327_2765_1_141 :
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 ec71327_2765_1_111 (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) → (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_138 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_140 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_138 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_140 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_138 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_140 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_138 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_140 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 ec71327_2765_1_111 (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_138 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_140 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_138 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_140 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_139 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M) (ec71327_2765_1_10 OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2765_1_107 ec71327_2765_1_102 ec71327_2765_1_109 ec71327_2765_1_106 ec71327_2765_1_104 ec71327_2765_1_99 ec71327_2765_1_128 ec71327_2765_1_127)

@[reducible] noncomputable def ec71327_2765_1_142 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_109 ec71327_2765_1_114) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_104 ec71327_2765_1_110))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) (@Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_107 ec71327_2765_1_112) (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_109 ec71327_2765_1_114) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_104 ec71327_2765_1_110) M (@Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode ec71327_2765_1_109 ec71327_2765_1_104) (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_114 ec71327_2765_1_110) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode ec71327_2765_1_107 ec71327_2765_1_109 ec71327_2765_1_104 M x) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_112 ec71327_2765_1_114 ec71327_2765_1_110 M y)) :=
  ec71327_2765_1_10 (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ec71327_2765_1_107 ec71327_2765_1_112 ec71327_2765_1_109 ec71327_2765_1_114 ec71327_2765_1_104 ec71327_2765_1_110 ec71327_2765_1_128 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode ec71327_2765_1_107 ec71327_2765_1_102 ec71327_2765_1_109 ec71327_2765_1_106 ec71327_2765_1_104 ec71327_2765_1_99 ec71327_2765_1_128 ec71327_2765_1_127)

@[reducible] noncomputable def ec71327_2765_1_143 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → NatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_144 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_145 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → IntCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_146 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_147 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_36 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_146 M ec71327_2765_1_36

@[reducible] noncomputable def ec71327_2765_1_148 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_146 M ec71327_2765_1_113

@[reducible] noncomputable def ec71327_2765_1_149 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_146 M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2765_1_150 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_111 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 ec71327_2765_1_111) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_148 M ec71327_2765_1_111

@[reducible] noncomputable def ec71327_2765_1_151 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_143 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastInt

@[reducible] noncomputable def ec71327_2765_1_152 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Prop :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (K A : ec71327_2765_1_144 M ec71327_2765_1_113) (D : ec71327_2765_1_144 M ec71327_2765_1_111) (b : ec71327_2765_1_144 M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (q l : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (z : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M), ec71327_2765_1_123 M (@ec71327_2765_1_148 M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 ec71327_2765_1_111) K (ec71327_2765_1_150 M A D)) (@ec71327_2765_1_146 M (ec71327_2765_1_23 ec71327_2765_1_34) (ec71327_2765_1_23 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@ec71327_2765_1_149 M ec71327_2765_1_34 b (@ec71327_2765_1_146 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) p q)) (@ec71327_2765_1_149 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) l z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violation M K A D b (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instRatCast) (@HDiv.hDiv.{0, 0, 0} (ec71327_2765_1_144 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_144 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHDiv.{0} (ec71327_2765_1_144 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instDiv)) (@ec71327_2765_1_145 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instIntCast) p) (@ec71327_2765_1_143 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instNatCast) q))) (@ec71327_2765_1_145 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instIntCast) (@HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instAdd)) (@HMul.hMul.{0, 0, 0} (ec71327_2765_1_144 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_144 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHMul.{0} (ec71327_2765_1_144 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instMul)) (ec71327_2765_1_151 M l) (ec71327_2765_1_151 M (ec71327_2765_1_33 M))) z))) → (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_144 M ec71327_2765_1_122) (ec71327_2765_1_126 M (ec71327_2765_1_31 x y)) (@ec71327_2765_1_148 M ec71327_2765_1_120 (ec71327_2765_1_118 M x) (ec71327_2765_1_121 M y))) → (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_144 M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (ec71327_2765_1_150 M (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) → (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_144 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_146 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_144 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_147 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_144 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_146 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_144 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_147 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_144 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_144 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M

@[reducible] noncomputable def ec71327_2765_1_153 :
    (∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World), ec71327_2765_1_152 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_152 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_152

@[reducible] noncomputable def ec71327_2765_1_154 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → IntCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_155 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → NatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_156 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_157 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_158 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_156 M ec71327_2765_1_113

@[reducible] noncomputable def ec71327_2765_1_159 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_156 M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2765_1_160 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_155 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastInt

@[reducible] noncomputable def ec71327_2765_1_161 :
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (K A : ec71327_2765_1_157 M ec71327_2765_1_113) (D : ec71327_2765_1_157 M ec71327_2765_1_111) (b : ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (q l : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (z : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M), ec71327_2765_1_123 M (@ec71327_2765_1_158 M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 ec71327_2765_1_111) K (@ec71327_2765_1_158 M ec71327_2765_1_111 A D)) (@ec71327_2765_1_156 M (ec71327_2765_1_23 ec71327_2765_1_34) (ec71327_2765_1_23 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@ec71327_2765_1_159 M ec71327_2765_1_34 b (@ec71327_2765_1_156 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) p q)) (@ec71327_2765_1_159 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) l z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violation M K A D b (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instRatCast) (@HDiv.hDiv.{0, 0, 0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHDiv.{0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instDiv)) (@ec71327_2765_1_154 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instIntCast) p) (@ec71327_2765_1_155 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instNatCast) q))) (@ec71327_2765_1_154 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instIntCast) (@HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instAdd)) (@HMul.hMul.{0, 0, 0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHMul.{0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instMul)) (ec71327_2765_1_160 M l) (ec71327_2765_1_160 M (ec71327_2765_1_33 M))) z))) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (K A : ec71327_2765_1_157 M ec71327_2765_1_113) (D : ec71327_2765_1_157 M ec71327_2765_1_111) (b : ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (q l : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (z : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M), ec71327_2765_1_123 M (@ec71327_2765_1_158 M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 ec71327_2765_1_111) K (@ec71327_2765_1_158 M ec71327_2765_1_111 A D)) (@ec71327_2765_1_156 M (ec71327_2765_1_23 ec71327_2765_1_34) (ec71327_2765_1_23 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@ec71327_2765_1_159 M ec71327_2765_1_34 b (@ec71327_2765_1_156 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) p q)) (@ec71327_2765_1_159 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) l z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violation M K A D b (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instRatCast) (@HDiv.hDiv.{0, 0, 0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHDiv.{0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instDiv)) (@ec71327_2765_1_154 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instIntCast) p) (@ec71327_2765_1_155 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instNatCast) q))) (@ec71327_2765_1_154 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instIntCast) (@HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instAdd)) (@HMul.hMul.{0, 0, 0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHMul.{0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instMul)) (ec71327_2765_1_160 M l) (ec71327_2765_1_160 M (ec71327_2765_1_33 M))) z))) → ec71327_2765_1_133 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_133 :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (K A : ec71327_2765_1_157 M ec71327_2765_1_113) (D : ec71327_2765_1_157 M ec71327_2765_1_111) (b : ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (q l : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (z : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M), ec71327_2765_1_123 M (@ec71327_2765_1_158 M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 ec71327_2765_1_111) K (@ec71327_2765_1_158 M ec71327_2765_1_111 A D)) (@ec71327_2765_1_156 M (ec71327_2765_1_23 ec71327_2765_1_34) (ec71327_2765_1_23 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@ec71327_2765_1_159 M ec71327_2765_1_34 b (@ec71327_2765_1_156 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) p q)) (@ec71327_2765_1_159 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) l z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violation M K A D b (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instRatCast) (@HDiv.hDiv.{0, 0, 0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHDiv.{0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instDiv)) (@ec71327_2765_1_154 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instIntCast) p) (@ec71327_2765_1_155 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instNatCast) q))) (@ec71327_2765_1_154 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instIntCast) (@HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instAdd)) (@HMul.hMul.{0, 0, 0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHMul.{0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instMul)) (ec71327_2765_1_160 M l) (ec71327_2765_1_160 M (ec71327_2765_1_33 M))) z))) ec71327_2765_1_133

@[reducible] noncomputable def ec71327_2765_1_162 :
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (K A : ec71327_2765_1_157 M ec71327_2765_1_113) (D : ec71327_2765_1_157 M ec71327_2765_1_111) (b : ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (q l : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (z : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M), ec71327_2765_1_123 M (@ec71327_2765_1_158 M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 ec71327_2765_1_111) K (@ec71327_2765_1_158 M ec71327_2765_1_111 A D)) (@ec71327_2765_1_156 M (ec71327_2765_1_23 ec71327_2765_1_34) (ec71327_2765_1_23 (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@ec71327_2765_1_159 M ec71327_2765_1_34 b (@ec71327_2765_1_156 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) p q)) (@ec71327_2765_1_159 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) l z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violation M K A D b (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instRatCast) (@HDiv.hDiv.{0, 0, 0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHDiv.{0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instDiv)) (@ec71327_2765_1_154 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instIntCast) p) (@ec71327_2765_1_155 M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Rat.instNatCast) q))) (@ec71327_2765_1_154 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Real.instIntCast) (@HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instAdd)) (@HMul.hMul.{0, 0, 0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@instHMul.{0} (ec71327_2765_1_157 M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ Int.instMul)) (ec71327_2765_1_160 M l) (ec71327_2765_1_160 M (ec71327_2765_1_33 M))) z))) → ec71327_2765_1_133 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_133 :=
  ec71327_2765_1_161 OAI.NumberTheory.EffectiveVojta.Algorithm.unfoldBad

@[reducible] noncomputable def ec71327_2765_1_163 :
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_122) (ec71327_2765_1_126 M (ec71327_2765_1_31 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 ec71327_2765_1_120 (ec71327_2765_1_118 M x) (ec71327_2765_1_121 M y))) → (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_113 ec71327_2765_1_111 (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) → (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : OAI.NumberTheory.EffectiveVojta.HeightCode) (y : OAI.NumberTheory.EffectiveVojta.ContactCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_120) (ec71327_2765_1_121 M (ec71327_2765_1_17 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_113 ec71327_2765_1_111 (ec71327_2765_1_118 M x) (ec71327_2765_1_116 M y))) → (∀ (x : Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.RatCode) (y : OAI.NumberTheory.EffectiveVojta.Algorithm.Mode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_80) (ec71327_2765_1_85 M (ec71327_2765_1_24 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_73 ec71327_2765_1_55 (ec71327_2765_1_77 M x) (ec71327_2765_1_66 M y))) → (∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) → (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_134 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_136 M ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_135 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M :=
  ec71327_2765_1_137 ec71327_2765_1_142

@[reducible] noncomputable def ec71327_2765_1_164 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_165 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → (inst : (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A inst → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_167 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_169 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_170 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → IntCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_171 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → NatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_172 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Div.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → Div.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_173 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → NatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → NatCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_174 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → OAI.NumberTheory.EffectiveVojta.Algorithm.Mode → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) ↦ @OAI.NumberTheory.EffectiveVojta.Algorithm.allowance M inst

@[reducible] noncomputable def ec71327_2765_1_176 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A c)) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_178 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_164 M ec71327_2765_1_113

@[reducible] noncomputable def ec71327_2765_1_179 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_36 B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_164 M ec71327_2765_1_36

@[reducible] noncomputable def ec71327_2765_1_180 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → NatCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M)

@[reducible] noncomputable def ec71327_2765_1_183 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c)) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ec71327_2765_1_169 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2765_1_184 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_113 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_120 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_113 ec71327_2765_1_120) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_178 M ec71327_2765_1_120

@[reducible] noncomputable def ec71327_2765_1_185 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_73 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_55 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_73 ec71327_2765_1_55) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_164 M ec71327_2765_1_73 ec71327_2765_1_55

@[reducible] noncomputable def ec71327_2765_1_186 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → IntCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_170 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2765_1_187 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_38 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_38 ec71327_2765_1_36) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_164 M ec71327_2765_1_38 ec71327_2765_1_36

@[reducible] noncomputable def ec71327_2765_1_188 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_54 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World ec71327_2765_1_36 ec71327_2765_1_54) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_179 M ec71327_2765_1_54

@[reducible] noncomputable def ec71327_2765_1_189 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c)) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ec71327_2765_1_176 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2765_1_190 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → NatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @ec71327_2765_1_171 M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

@[reducible] noncomputable def ec71327_2765_1_191 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → ((c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) → RatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end
end

section
-- module Solutions.OAIQ844VE.NumberTheory_EffectiveVojta_Algorithm_Violation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Auxiliary proofs of OAI.NumberTheory.EffectiveVojta.Algorithm.Violation's original definitions, named here because the de-meta'd
definitions no longer make them (oai-demeta auxfix.py). -/

section

theorem _root_.ecaux66285_1 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

end
end


