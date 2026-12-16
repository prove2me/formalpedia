-- Prove2me | Definitions.hex_07.hex_f7.Def_OAIQ844VE240
-- name    : OAIQ844VE240
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:54:23.719521+00:00
-- url     : https://prove2.me/theorems/07f7c5d6-0d7c-5827-af61-32acec613746
-- title:
--   Definitions bundle OAIQ844VE240 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1059 declarations of OpenAI's Lean: 994 definitions and 65 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_13`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_14`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_23`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_24`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_25`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_33`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_44`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_55`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_65`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_66`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_67`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_74`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_0`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_11`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_1127` and 954 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE224`, `OAIQ844VE226` and `OAIQ844VE227` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE254`, `OAIQ844VE255`, `OAIQ844VE256`, `OAIQ844VE257` and `OAIQ844VE258`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8c.hex_6a.Def_OAIQ844VE224
import Definitions.hex_0c.hex_f0.Def_OAIQ844VE226
import Definitions.hex_eb.hex_cf.Def_OAIQ844VE227

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec96553_3747_1_741 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727

@[reducible] noncomputable def ec96553_3747_1_744 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727

@[reducible] noncomputable def ec96553_3747_1_750 :
    Nat :=
  ec96553_3747_1_744 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_752 :
    Nat :=
  ec96553_3747_1_741 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_768 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_72

@[reducible] noncomputable def ec96553_3747_1_770 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_72

@[reducible] noncomputable def ec96553_3747_1_782 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec96553_3747_1_770

@[reducible] noncomputable def ec96553_3747_1_787 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_129

@[reducible] noncomputable def ec96553_3747_1_790 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_129

@[reducible] noncomputable def ec96553_3747_1_792 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_770

@[reducible] noncomputable def ec96553_3747_1_808 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_175

@[reducible] noncomputable def ec96553_3747_1_815 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_175

@[reducible] noncomputable def ec96553_3747_1_822 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_790

@[reducible] noncomputable def ec96553_3747_1_824 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_787

@[reducible] noncomputable def ec96553_3747_1_826 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 428095486)) ec96553_3747_1_792

@[reducible] noncomputable def ec96553_3747_1_838 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_815

@[reducible] noncomputable def ec96553_3747_1_840 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_252

@[reducible] noncomputable def ec96553_3747_1_850 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_252

@[reducible] noncomputable def ec96553_3747_1_852 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_839

@[reducible] noncomputable def ec96553_3747_1_857 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_839

@[reducible] noncomputable def ec96553_3747_1_859 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_319

@[reducible] noncomputable def ec96553_3747_1_867 :
    Nat :=
  ec96553_3747_1_852 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_869 :
    Nat :=
  Nat.mul (nat_lit 65536) ec96553_3747_1_840

@[reducible] noncomputable def ec96553_3747_1_871 :
    Nat :=
  ec96553_3747_1_857 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_873 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_319

@[reducible] noncomputable def ec96553_3747_1_887 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_838

@[reducible] noncomputable def ec96553_3747_1_892 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_873

@[reducible] noncomputable def ec96553_3747_1_896 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_355

@[reducible] noncomputable def ec96553_3747_1_903 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_355

@[reducible] noncomputable def ec96553_3747_1_904 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_80

@[reducible] noncomputable def ec96553_3747_1_905 :
    Nat :=
  Nat.mul (nat_lit 3) ec96553_3747_1_859

@[reducible] noncomputable def ec96553_3747_1_912 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_80

@[reducible] noncomputable def ec96553_3747_1_926 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_392

@[reducible] noncomputable def ec96553_3747_1_928 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_392

@[reducible] noncomputable def ec96553_3747_1_930 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_115

@[reducible] noncomputable def ec96553_3747_1_933 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_115

@[reducible] noncomputable def ec96553_3747_1_936 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec96553_3747_1_912

@[reducible] noncomputable def ec96553_3747_1_944 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_912

@[reducible] noncomputable def ec96553_3747_1_960 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_405

@[reducible] noncomputable def ec96553_3747_1_964 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_186

@[reducible] noncomputable def ec96553_3747_1_968 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_930

@[reducible] noncomputable def ec96553_3747_1_970 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_405

@[reducible] noncomputable def ec96553_3747_1_971 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_186

@[reducible] noncomputable def ec96553_3747_1_973 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_958

@[reducible] noncomputable def ec96553_3747_1_974 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1711857667)) ec96553_3747_1_944

@[reducible] noncomputable def ec96553_3747_1_977 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_958

@[reducible] noncomputable def ec96553_3747_1_985 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_440

@[reducible] noncomputable def ec96553_3747_1_999 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_240

@[reducible] noncomputable def ec96553_3747_1_1000 :
    Nat :=
  Nat.mul (nat_lit 65536) ec96553_3747_1_971

@[reducible] noncomputable def ec96553_3747_1_1004 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_240

@[reducible] noncomputable def ec96553_3747_1_1005 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_440

@[reducible] noncomputable def ec96553_3747_1_1008 :
    Nat :=
  ec96553_3747_1_977 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_1011 :
    Nat :=
  ec96553_3747_1_973 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_1013 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_968

@[reducible] noncomputable def ec96553_3747_1_1020 :
    Nat :=
  Nat.mul (nat_lit 4) ec96553_3747_1_1004

@[reducible] noncomputable def ec96553_3747_1_1022 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_3747_1_1011

@[reducible] noncomputable def ec96553_3747_1_1023 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_999

@[reducible] noncomputable def ec96553_3747_1_1028 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_44

@[reducible] noncomputable def ec96553_3747_1_1035 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_311

@[reducible] noncomputable def ec96553_3747_1_1042 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_472

@[reducible] noncomputable def ec96553_3747_1_1045 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_472

@[reducible] noncomputable def ec96553_3747_1_1047 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_311

@[reducible] noncomputable def ec96553_3747_1_1048 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_44

@[reducible] noncomputable def ec96553_3747_1_1054 :
    Nat :=
  Nat.mul (nat_lit 594) ec96553_3747_1_1048

@[reducible] noncomputable def ec96553_3747_1_1056 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_101

@[reducible] noncomputable def ec96553_3747_1_1057 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_492

@[reducible] noncomputable def ec96553_3747_1_1064 :
    Nat :=
  Nat.mul (nat_lit 1) ec96553_3747_1_1028

@[reducible] noncomputable def ec96553_3747_1_1067 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_352

@[reducible] noncomputable def ec96553_3747_1_1070 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_492

@[reducible] noncomputable def ec96553_3747_1_1073 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_352

@[reducible] noncomputable def ec96553_3747_1_1076 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_101

@[reducible] noncomputable def ec96553_3747_1_1079 :
    Nat :=
  Nat.mul (nat_lit 8) ec96553_3747_1_1035

@[reducible] noncomputable def ec96553_3747_1_1083 :
    Nat :=
  ec96553_3747_1_15 ec96553_3747_1_1022

@[reducible] noncomputable def ec96553_3747_1_1086 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_172

@[reducible] noncomputable def ec96553_3747_1_1094 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_507

@[reducible] noncomputable def ec96553_3747_1_1098 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_172

@[reducible] noncomputable def ec96553_3747_1_1103 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_507

@[reducible] noncomputable def ec96553_3747_1_1105 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_383

@[reducible] noncomputable def ec96553_3747_1_1109 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_383

@[reducible] noncomputable def ec96553_3747_1_1122 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_242

@[reducible] noncomputable def ec96553_3747_1_1123 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_527

@[reducible] noncomputable def ec96553_3747_1_1124 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_418

@[reducible] noncomputable def ec96553_3747_1_1133 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_418

@[reducible] noncomputable def ec96553_3747_1_1137 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1103

@[reducible] noncomputable def ec96553_3747_1_1138 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_527

@[reducible] noncomputable def ec96553_3747_1_1139 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_242

@[reducible] noncomputable def ec96553_3747_1_1142 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1094

@[reducible] noncomputable def ec96553_3747_1_1146 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_288

@[reducible] noncomputable def ec96553_3747_1_1156 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_426

@[reducible] noncomputable def ec96553_3747_1_1157 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_553

@[reducible] noncomputable def ec96553_3747_1_1160 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_288

@[reducible] noncomputable def ec96553_3747_1_1161 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_553

@[reducible] noncomputable def ec96553_3747_1_1162 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_426

@[reducible] noncomputable def ec96553_3747_1_1165 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_461

@[reducible] noncomputable def ec96553_3747_1_1166 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_362

@[reducible] noncomputable def ec96553_3747_1_1172 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_583

@[reducible] noncomputable def ec96553_3747_1_1174 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_461

@[reducible] noncomputable def ec96553_3747_1_1181 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_583

@[reducible] noncomputable def ec96553_3747_1_1184 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_362

@[reducible] noncomputable def ec96553_3747_1_1193 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1174

@[reducible] noncomputable def ec96553_3747_1_1199 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_600

@[reducible] noncomputable def ec96553_3747_1_1203 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1165

@[reducible] noncomputable def ec96553_3747_1_1205 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_386

@[reducible] noncomputable def ec96553_3747_1_1211 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_386

@[reducible] noncomputable def ec96553_3747_1_1212 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_487

@[reducible] noncomputable def ec96553_3747_1_1214 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_487

@[reducible] noncomputable def ec96553_3747_1_1216 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_600

@[reducible] noncomputable def ec96553_3747_1_1225 :
    Nat :=
  Nat.mul (nat_lit 256) ec96553_3747_1_1205

@[reducible] noncomputable def ec96553_3747_1_1226 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1211

@[reducible] noncomputable def ec96553_3747_1_1229 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_610

@[reducible] noncomputable def ec96553_3747_1_1232 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1214

@[reducible] noncomputable def ec96553_3747_1_1234 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_419

@[reducible] noncomputable def ec96553_3747_1_1241 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_610

@[reducible] noncomputable def ec96553_3747_1_1242 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_519

@[reducible] noncomputable def ec96553_3747_1_1244 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_519

@[reducible] noncomputable def ec96553_3747_1_1249 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_419

@[reducible] noncomputable def ec96553_3747_1_1257 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_1229

@[reducible] noncomputable def ec96553_3747_1_1258 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_533

@[reducible] noncomputable def ec96553_3747_1_1263 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_630

@[reducible] noncomputable def ec96553_3747_1_1267 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_428

@[reducible] noncomputable def ec96553_3747_1_1270 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_533

@[reducible] noncomputable def ec96553_3747_1_1273 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_630

@[reducible] noncomputable def ec96553_3747_1_1275 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_428

@[reducible] noncomputable def ec96553_3747_1_1282 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_551

@[reducible] noncomputable def ec96553_3747_1_1289 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_659

@[reducible] noncomputable def ec96553_3747_1_1291 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_473

@[reducible] noncomputable def ec96553_3747_1_1295 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_659

@[reducible] noncomputable def ec96553_3747_1_1296 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_551

@[reducible] noncomputable def ec96553_3747_1_1300 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_473

@[reducible] noncomputable def ec96553_3747_1_1301 :
    Nat :=
  Nat.mul (nat_lit 100) ec96553_3747_1_1296

@[reducible] noncomputable def ec96553_3747_1_1310 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_671

@[reducible] noncomputable def ec96553_3747_1_1313 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_566

@[reducible] noncomputable def ec96553_3747_1_1317 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_490

@[reducible] noncomputable def ec96553_3747_1_1319 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_671

@[reducible] noncomputable def ec96553_3747_1_1321 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_490

@[reducible] noncomputable def ec96553_3747_1_1324 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_566

@[reducible] noncomputable def ec96553_3747_1_1327 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1310

@[reducible] noncomputable def ec96553_3747_1_1330 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_514

@[reducible] noncomputable def ec96553_3747_1_1333 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_514

@[reducible] noncomputable def ec96553_3747_1_1335 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_697

@[reducible] noncomputable def ec96553_3747_1_1340 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_595

@[reducible] noncomputable def ec96553_3747_1_1344 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_595

@[reducible] noncomputable def ec96553_3747_1_1346 :
    Nat → Nat :=
  Nat.add ec96553_3747_1_1333

@[reducible] noncomputable def ec96553_3747_1_1353 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_619

@[reducible] noncomputable def ec96553_3747_1_1355 :
    Nat :=
  Nat.mul (nat_lit 4) ec96553_3747_1_1330

@[reducible] noncomputable def ec96553_3747_1_1357 :
    Nat :=
  ec96553_3747_1_741 ec96553_3747_1_708

@[reducible] noncomputable def ec96553_3747_1_1359 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_538

@[reducible] noncomputable def ec96553_3747_1_1360 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_619

@[reducible] noncomputable def ec96553_3747_1_1362 :
    Nat :=
  ec96553_3747_1_744 ec96553_3747_1_708

@[reducible] noncomputable def ec96553_3747_1_1367 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_538

@[reducible] noncomputable def ec96553_3747_1_1373 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_626

@[reducible] noncomputable def ec96553_3747_1_1377 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_556

@[reducible] noncomputable def ec96553_3747_1_1382 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_626

@[reducible] noncomputable def ec96553_3747_1_1386 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_556

@[reducible] noncomputable def ec96553_3747_1_1390 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_649

@[reducible] noncomputable def ec96553_3747_1_1393 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_649

@[reducible] noncomputable def ec96553_3747_1_1399 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_577

@[reducible] noncomputable def ec96553_3747_1_1406 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1382

@[reducible] noncomputable def ec96553_3747_1_1409 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1373

@[reducible] noncomputable def ec96553_3747_1_1410 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_577

@[reducible] noncomputable def ec96553_3747_1_1413 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_667

@[reducible] noncomputable def ec96553_3747_1_1417 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_594

@[reducible] noncomputable def ec96553_3747_1_1421 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_594

@[reducible] noncomputable def ec96553_3747_1_1422 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_667

@[reducible] noncomputable def ec96553_3747_1_1432 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_694

@[reducible] noncomputable def ec96553_3747_1_1433 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_621

@[reducible] noncomputable def ec96553_3747_1_1443 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_621

@[reducible] noncomputable def ec96553_3747_1_1444 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_694

@[reducible] noncomputable def ec96553_3747_1_1448 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_636

@[reducible] noncomputable def ec96553_3747_1_1454 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_704

@[reducible] noncomputable def ec96553_3747_1_1455 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_704

@[reducible] noncomputable def ec96553_3747_1_1463 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_636

@[reducible] noncomputable def ec96553_3747_1_1466 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_656

@[reducible] noncomputable def ec96553_3747_1_1470 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_656

@[reducible] noncomputable def ec96553_3747_1_1473 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_731

@[reducible] noncomputable def ec96553_3747_1_1474 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1448

@[reducible] noncomputable def ec96553_3747_1_1476 :
    Nat :=
  Nat.mul (nat_lit 10) ec96553_3747_1_1463

@[reducible] noncomputable def ec96553_3747_1_1481 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_731

@[reducible] noncomputable def ec96553_3747_1_1485 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_751

@[reducible] noncomputable def ec96553_3747_1_1490 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_751

@[reducible] noncomputable def ec96553_3747_1_1494 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_665

@[reducible] noncomputable def ec96553_3747_1_1495 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_665

@[reducible] noncomputable def ec96553_3747_1_1497 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_773

@[reducible] noncomputable def ec96553_3747_1_1498 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_683

@[reducible] noncomputable def ec96553_3747_1_1499 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_683

@[reducible] noncomputable def ec96553_3747_1_1508 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_773

@[reducible] noncomputable def ec96553_3747_1_1513 :
    Nat :=
  Nat.mul (nat_lit 2) ec96553_3747_1_1508

@[reducible] noncomputable def ec96553_3747_1_1515 :
    Nat :=
  Nat.add ec96553_3747_1_768 ec96553_3747_1_859

@[reducible] noncomputable def ec96553_3747_1_1516 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_705

@[reducible] noncomputable def ec96553_3747_1_1522 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_793

@[reducible] noncomputable def ec96553_3747_1_1523 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_705

@[reducible] noncomputable def ec96553_3747_1_1526 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_793

@[reducible] noncomputable def ec96553_3747_1_1534 :
    Nat :=
  ec96553_3747_1_857 ec96553_3747_1_807

@[reducible] noncomputable def ec96553_3747_1_1535 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_739

@[reducible] noncomputable def ec96553_3747_1_1541 :
    Nat :=
  Nat.add ec96553_3747_1_896 ec96553_3747_1_770

@[reducible] noncomputable def ec96553_3747_1_1543 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_739

@[reducible] noncomputable def ec96553_3747_1_1544 :
    Nat :=
  Nat.add ec96553_3747_1_873 ec96553_3747_1_790

@[reducible] noncomputable def ec96553_3747_1_1545 :
    Nat :=
  ec96553_3747_1_852 ec96553_3747_1_807

@[reducible] noncomputable def ec96553_3747_1_1548 :
    Nat :=
  ec96553_3747_1_32 ec96553_3747_1_1515

@[reducible] noncomputable def ec96553_3747_1_1556 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_754

@[reducible] noncomputable def ec96553_3747_1_1559 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_754

@[reducible] noncomputable def ec96553_3747_1_1562 :
    Nat :=
  ec96553_3747_1_52 ec96553_3747_1_1544

@[reducible] noncomputable def ec96553_3747_1_1564 :
    Nat :=
  Nat.add ec96553_3747_1_752 ec96553_3747_1_1005

@[reducible] noncomputable def ec96553_3747_1_1566 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_769

@[reducible] noncomputable def ec96553_3747_1_1567 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_769

@[reducible] noncomputable def ec96553_3747_1_1575 :
    Nat :=
  Nat.add ec96553_3747_1_826 ec96553_3747_1_887

@[reducible] noncomputable def ec96553_3747_1_1581 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_794

@[reducible] noncomputable def ec96553_3747_1_1582 :
    Nat :=
  Nat.add ec96553_3747_1_850 ec96553_3747_1_905

@[reducible] noncomputable def ec96553_3747_1_1583 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_794

@[reducible] noncomputable def ec96553_3747_1_1589 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_812

@[reducible] noncomputable def ec96553_3747_1_1591 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_812

@[reducible] noncomputable def ec96553_3747_1_1596 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_846

@[reducible] noncomputable def ec96553_3747_1_1597 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_846

@[reducible] noncomputable def ec96553_3747_1_1599 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_875

@[reducible] noncomputable def ec96553_3747_1_1600 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_875

@[reducible] noncomputable def ec96553_3747_1_1603 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_915

@[reducible] noncomputable def ec96553_3747_1_1604 :
    Nat :=
  Nat.add ec96553_3747_1_824 ec96553_3747_1_1057

@[reducible] noncomputable def ec96553_3747_1_1605 :
    Nat :=
  Nat.mul (nat_lit 3) ec96553_3747_1_1600

@[reducible] noncomputable def ec96553_3747_1_1607 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_915

@[reducible] noncomputable def ec96553_3747_1_1611 :
    Nat :=
  ec96553_3747_1_973 ec96553_3747_1_932

@[reducible] noncomputable def ec96553_3747_1_1613 :
    Nat :=
  ec96553_3747_1_977 ec96553_3747_1_932

@[reducible] noncomputable def ec96553_3747_1_1614 :
    Nat :=
  Nat.add ec96553_3747_1_904 ec96553_3747_1_1004

@[reducible] noncomputable def ec96553_3747_1_1618 :
    Nat :=
  ec96553_3747_1_53 ec96553_3747_1_1614

@[reducible] noncomputable def ec96553_3747_1_1631 :
    Nat :=
  Nat.add ec96553_3747_1_808 ec96553_3747_1_1161

@[reducible] noncomputable def ec96553_3747_1_1639 :
    Nat :=
  Nat.add ec96553_3747_1_974 ec96553_3747_1_1013

@[reducible] noncomputable def ec96553_3747_1_1641 :
    Nat :=
  Nat.add ec96553_3747_1_1045 ec96553_3747_1_960

@[reducible] noncomputable def ec96553_3747_1_1643 :
    Nat :=
  Nat.add ec96553_3747_1_964 ec96553_3747_1_1020

@[reducible] noncomputable def ec96553_3747_1_1647 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1631

@[reducible] noncomputable def ec96553_3747_1_1652 :
    Nat :=
  Nat.add ec96553_3747_1_1008 ec96553_3747_1_1028

@[reducible] noncomputable def ec96553_3747_1_1654 :
    Nat :=
  Nat.add ec96553_3747_1_892 ec96553_3747_1_1137

@[reducible] noncomputable def ec96553_3747_1_1655 :
    Nat :=
  Nat.add ec96553_3747_1_1199 ec96553_3747_1_822

@[reducible] noncomputable def ec96553_3747_1_1657 :
    Nat :=
  ec96553_3747_1_11 ec96553_3747_1_1641

@[reducible] noncomputable def ec96553_3747_1_1666 :
    Nat :=
  ec96553_3747_1_22 ec96553_3747_1_1654

@[reducible] noncomputable def ec96553_3747_1_1667 :
    Nat :=
  ec96553_3747_1_15 ec96553_3747_1_1652

@[reducible] noncomputable def ec96553_3747_1_1668 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1655

@[reducible] noncomputable def ec96553_3747_1_1676 :
    Nat :=
  Nat.add ec96553_3747_1_1319 ec96553_3747_1_782

@[reducible] noncomputable def ec96553_3747_1_1678 :
    Nat :=
  Nat.add ec96553_3747_1_1123 ec96553_3747_1_985

@[reducible] noncomputable def ec96553_3747_1_1685 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1678

@[reducible] noncomputable def ec96553_3747_1_1689 :
    Nat :=
  Nat.add ec96553_3747_1_1142 ec96553_3747_1_1070

@[reducible] noncomputable def ec96553_3747_1_1692 :
    Nat :=
  Nat.add ec96553_3747_1_1122 ec96553_3747_1_1064

@[reducible] noncomputable def ec96553_3747_1_1699 :
    Nat :=
  Nat.add ec96553_3747_1_1124 ec96553_3747_1_1105

@[reducible] noncomputable def ec96553_3747_1_1702 :
    Nat :=
  Nat.add ec96553_3747_1_1160 ec96553_3747_1_1056

@[reducible] noncomputable def ec96553_3747_1_1703 :
    Nat :=
  Nat.add ec96553_3747_1_970 ec96553_3747_1_1241

@[reducible] noncomputable def ec96553_3747_1_1704 :
    Nat :=
  Nat.add ec96553_3747_1_933 ec96553_3747_1_1270

@[reducible] noncomputable def ec96553_3747_1_1708 :
    Nat :=
  ec96553_3747_1_11 ec96553_3747_1_1689

@[reducible] noncomputable def ec96553_3747_1_1713 :
    Nat :=
  Nat.add ec96553_3747_1_1023 ec96553_3747_1_1193

@[reducible] noncomputable def ec96553_3747_1_1716 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1704

@[reducible] noncomputable def ec96553_3747_1_1717 :
    Nat :=
  ec96553_3747_1_61 ec96553_3747_1_1702

@[reducible] noncomputable def ec96553_3747_1_1722 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1699

@[reducible] noncomputable def ec96553_3747_1_1723 :
    Nat :=
  ec96553_3747_1_11 ec96553_3747_1_1703

@[reducible] noncomputable def ec96553_3747_1_1724 :
    Nat :=
  Nat.add ec96553_3747_1_1327 ec96553_3747_1_896

@[reducible] noncomputable def ec96553_3747_1_1733 :
    Nat :=
  ec96553_3747_1_20 ec96553_3747_1_1713

@[reducible] noncomputable def ec96553_3747_1_1742 :
    Nat :=
  Nat.add ec96553_3747_1_1054 ec96553_3747_1_1225

@[reducible] noncomputable def ec96553_3747_1_1746 :
    Nat :=
  Nat.add ec96553_3747_1_1181 ec96553_3747_1_1138

@[reducible] noncomputable def ec96553_3747_1_1751 :
    Nat :=
  Nat.add ec96553_3747_1_1357 ec96553_3747_1_928

@[reducible] noncomputable def ec96553_3747_1_1756 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec96553_3747_1_1742

@[reducible] noncomputable def ec96553_3747_1_1758 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1746

@[reducible] noncomputable def ec96553_3747_1_1765 :
    Nat :=
  Nat.add ec96553_3747_1_1390 ec96553_3747_1_904

@[reducible] noncomputable def ec96553_3747_1_1768 :
    Nat :=
  Nat.add ec96553_3747_1_867 ec96553_3747_1_1413

@[reducible] noncomputable def ec96553_3747_1_1771 :
    Nat :=
  Nat.add ec96553_3747_1_1203 ec96553_3747_1_1156

@[reducible] noncomputable def ec96553_3747_1_1774 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1751

@[reducible] noncomputable def ec96553_3747_1_1778 :
    Nat :=
  Nat.add ec96553_3747_1_1109 ec96553_3747_1_1282

@[reducible] noncomputable def ec96553_3747_1_1782 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1771

@[reducible] noncomputable def ec96553_3747_1_1785 :
    Nat :=
  Nat.add ec96553_3747_1_1226 ec96553_3747_1_1184

@[reducible] noncomputable def ec96553_3747_1_1787 :
    Nat :=
  Nat.add ec96553_3747_1_1353 ec96553_3747_1_1047

@[reducible] noncomputable def ec96553_3747_1_1790 :
    Nat :=
  Nat.add ec96553_3747_1_1263 ec96553_3747_1_1157

@[reducible] noncomputable def ec96553_3747_1_1799 :
    Nat :=
  Nat.add ec96553_3747_1_999 ec96553_3747_1_1382

@[reducible] noncomputable def ec96553_3747_1_1800 :
    Nat :=
  Nat.add ec96553_3747_1_1076 ec96553_3747_1_1333

@[reducible] noncomputable def ec96553_3747_1_1802 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_1778

@[reducible] noncomputable def ec96553_3747_1_1808 :
    Nat :=
  Nat.add ec96553_3747_1_1241 ec96553_3747_1_1216

@[reducible] noncomputable def ec96553_3747_1_1812 :
    Nat :=
  Nat.add ec96553_3747_1_1212 ec96553_3747_1_1244

@[reducible] noncomputable def ec96553_3747_1_1814 :
    Nat :=
  ec96553_3747_1_58 ec96553_3747_1_1799

@[reducible] noncomputable def ec96553_3747_1_1815 :
    Nat :=
  ec96553_3747_1_61 ec96553_3747_1_1785

@[reducible] noncomputable def ec96553_3747_1_1823 :
    Nat :=
  ec96553_3747_1_61 ec96553_3747_1_1800

@[reducible] noncomputable def ec96553_3747_1_1827 :
    Nat :=
  ec96553_3747_1_66 ec96553_3747_1_1812

theorem ec96553_3747_1_1829 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1810 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec96553_3747_1_1810 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_10 (ec96553_3747_1_1810 g T)

@[reducible] noncomputable def ec96553_3747_1_1842 :
    Nat :=
  Nat.add ec96553_3747_1_1399 ec96553_3747_1_1098

theorem ec96553_3747_1_1850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1832 g T a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec96553_3747_1_1832 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_10 (ec96553_3747_1_1832 g T a)

@[reducible] noncomputable def ec96553_3747_1_1852 :
    Nat :=
  Nat.add ec96553_3747_1_1048 ec96553_3747_1_1448

@[reducible] noncomputable def ec96553_3747_1_1853 :
    Nat :=
  Nat.add ec96553_3747_1_1497 ec96553_3747_1_936

@[reducible] noncomputable def ec96553_3747_1_1856 :
    Nat :=
  Nat.add ec96553_3747_1_1257 ec96553_3747_1_1289

@[reducible] noncomputable def ec96553_3747_1_1857 :
    Nat :=
  Nat.add ec96553_3747_1_1267 ec96553_3747_1_1291

@[reducible] noncomputable def ec96553_3747_1_1859 :
    Nat :=
  Nat.add ec96553_3747_1_1295 ec96553_3747_1_1273

@[reducible] noncomputable def ec96553_3747_1_1862 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_1842

@[reducible] noncomputable def ec96553_3747_1_1868 :
    Nat :=
  Nat.add ec96553_3747_1_1324 ec96553_3747_1_1258

@[reducible] noncomputable def ec96553_3747_1_1870 :
    Nat :=
  Nat.add ec96553_3747_1_1409 ec96553_3747_1_1162

@[reducible] noncomputable def ec96553_3747_1_1872 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6079)) ec96553_3747_1_1852

@[reducible] noncomputable def ec96553_3747_1_1874 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1856

@[reducible] noncomputable def ec96553_3747_1_1875 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1859

theorem ec96553_3747_1_1881 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_236 (ec96553_3747_1_1836 g T a)

theorem ec96553_3747_1_1882 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_173 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_261 (ec96553_3747_1_1836 g T a)

theorem ec96553_3747_1_1884 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_227 (ec96553_3747_1_1836 g T a)

theorem ec96553_3747_1_1885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_173 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_262 (ec96553_3747_1_1836 g T a)

theorem ec96553_3747_1_1887 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_1883 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_1883 g T a)

theorem ec96553_3747_1_1888 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_1883 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_1883 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_1883 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_3747_1_1883 g T a)

@[reducible] noncomputable def ec96553_3747_1_1891 :
    Nat :=
  Nat.add ec96553_3747_1_1340 ec96553_3747_1_1313

@[reducible] noncomputable def ec96553_3747_1_1893 :
    Nat :=
  Nat.add ec96553_3747_1_1301 ec96553_3747_1_1344

@[reducible] noncomputable def ec96553_3747_1_1901 :
    Nat :=
  Nat.add ec96553_3747_1_1079 ec96553_3747_1_1522

@[reducible] noncomputable def ec96553_3747_1_1902 :
    Nat :=
  Nat.add ec96553_3747_1_926 ec96553_3747_1_1582

@[reducible] noncomputable def ec96553_3747_1_1909 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1893

@[reducible] noncomputable def ec96553_3747_1_1911 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1891

@[reducible] noncomputable def ec96553_3747_1_1912 :
    Nat :=
  Nat.add ec96553_3747_1_1545 ec96553_3747_1_1073

@[reducible] noncomputable def ec96553_3747_1_1915 :
    Nat :=
  Nat.add ec96553_3747_1_1476 ec96553_3747_1_1166

@[reducible] noncomputable def ec96553_3747_1_1916 :
    Nat :=
  ec96553_3747_1_1346 ec96553_3747_1_1359

@[reducible] noncomputable def ec96553_3747_1_1917 :
    Nat :=
  Nat.add ec96553_3747_1_1543 ec96553_3747_1_1064

@[reducible] noncomputable def ec96553_3747_1_1922 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_1902

@[reducible] noncomputable def ec96553_3747_1_1927 :
    Nat :=
  Nat.add ec96553_3747_1_1417 ec96553_3747_1_1300

@[reducible] noncomputable def ec96553_3747_1_1930 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1912

@[reducible] noncomputable def ec96553_3747_1_1934 :
    Nat :=
  Nat.add ec96553_3747_1_1355 ec96553_3747_1_1377

@[reducible] noncomputable def ec96553_3747_1_1939 :
    Nat :=
  Nat.add ec96553_3747_1_1490 ec96553_3747_1_1232

@[reducible] noncomputable def ec96553_3747_1_1940 :
    Nat :=
  ec96553_3747_1_79 ec96553_3747_1_1934

@[reducible] noncomputable def ec96553_3747_1_1943 :
    Nat :=
  Nat.add ec96553_3747_1_1282 ec96553_3747_1_1481

@[reducible] noncomputable def ec96553_3747_1_1954 :
    Nat :=
  Nat.add ec96553_3747_1_1604 ec96553_3747_1_1042

@[reducible] noncomputable def ec96553_3747_1_1959 :
    Nat :=
  Nat.add ec96553_3747_1_1470 ec96553_3747_1_1367

@[reducible] noncomputable def ec96553_3747_1_1961 :
    Nat :=
  ec96553_3747_1_11 ec96553_3747_1_1954

@[reducible] noncomputable def ec96553_3747_1_1965 :
    Nat :=
  Nat.add ec96553_3747_1_1432 ec96553_3747_1_1422

@[reducible] noncomputable def ec96553_3747_1_1970 :
    Nat :=
  Nat.add ec96553_3747_1_869 ec96553_3747_1_1676

@[reducible] noncomputable def ec96553_3747_1_1974 :
    Nat :=
  Nat.add ec96553_3747_1_1473 ec96553_3747_1_1406

@[reducible] noncomputable def ec96553_3747_1_1978 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1965

@[reducible] noncomputable def ec96553_3747_1_1985 :
    Nat :=
  Nat.add ec96553_3747_1_1443 ec96553_3747_1_1448

@[reducible] noncomputable def ec96553_3747_1_1986 :
    Nat :=
  Nat.add ec96553_3747_1_1454 ec96553_3747_1_1444

@[reducible] noncomputable def ec96553_3747_1_1987 :
    Nat :=
  Nat.add ec96553_3747_1_1335 ec96553_3747_1_1541

@[reducible] noncomputable def ec96553_3747_1_1992 :
    Nat :=
  ec96553_3747_1_66 ec96553_3747_1_1970

@[reducible] noncomputable def ec96553_3747_1_1994 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1974

@[reducible] noncomputable def ec96553_3747_1_1996 :
    Nat :=
  Nat.add ec96553_3747_1_1597 ec96553_3747_1_1249

@[reducible] noncomputable def ec96553_3747_1_1997 :
    Nat :=
  Nat.add ec96553_3747_1_1567 ec96553_3747_1_1321

@[reducible] noncomputable def ec96553_3747_1_1999 :
    Nat :=
  Nat.add ec96553_3747_1_1067 ec96553_3747_1_1643

@[reducible] noncomputable def ec96553_3747_1_2002 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1986

@[reducible] noncomputable def ec96553_3747_1_2007 :
    Nat :=
  Nat.add ec96553_3747_1_1513 ec96553_3747_1_1393

@[reducible] noncomputable def ec96553_3747_1_2008 :
    Nat :=
  Nat.add ec96553_3747_1_1433 ec96553_3747_1_1495

@[reducible] noncomputable def ec96553_3747_1_2011 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_1996

@[reducible] noncomputable def ec96553_3747_1_2015 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_1999

@[reducible] noncomputable def ec96553_3747_1_2016 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_1997

@[reducible] noncomputable def ec96553_3747_1_2020 :
    Nat :=
  Nat.add ec96553_3747_1_1564 ec96553_3747_1_1362

@[reducible] noncomputable def ec96553_3747_1_2022 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2008

@[reducible] noncomputable def ec96553_3747_1_2026 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_2007

@[reducible] noncomputable def ec96553_3747_1_2030 :
    Nat :=
  Nat.add ec96553_3747_1_1790 ec96553_3747_1_750

@[reducible] noncomputable def ec96553_3747_1_2033 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_2020

@[reducible] noncomputable def ec96553_3747_1_2035 :
    Nat :=
  Nat.add ec96553_3747_1_1448 ec96553_3747_1_1516

@[reducible] noncomputable def ec96553_3747_1_2037 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_2030

@[reducible] noncomputable def ec96553_3747_1_2042 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2035

@[reducible] noncomputable def ec96553_3747_1_2047 :
    Nat :=
  Nat.add ec96553_3747_1_1526 ec96553_3747_1_1485

theorem ec96553_3747_1_2050 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_740 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_159 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_105 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_814 g T (nat_lit 1) (ec96553_3747_1_159 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_1749 g T)

theorem ec96553_3747_1_2051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_740 g T)) (ec96553_3747_1_159 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_105 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_804 g T (nat_lit 1) (ec96553_3747_1_159 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_1749 g T)

@[reducible] noncomputable def ec96553_3747_1_2054 :
    Nat :=
  ec96553_3747_1_1346 ec96553_3747_1_1611

@[reducible] noncomputable def ec96553_3747_1_2055 :
    Nat :=
  Nat.add ec96553_3747_1_1499 ec96553_3747_1_1523

@[reducible] noncomputable def ec96553_3747_1_2056 :
    Nat :=
  Nat.add ec96553_3747_1_1386 ec96553_3747_1_1599

@[reducible] noncomputable def ec96553_3747_1_2057 :
    Nat :=
  Nat.add ec96553_3747_1_1086 ec96553_3747_1_1692

@[reducible] noncomputable def ec96553_3747_1_2068 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2057

@[reducible] noncomputable def ec96553_3747_1_2069 :
    Nat :=
  ec96553_3747_1_79 ec96553_3747_1_2056

@[reducible] noncomputable def ec96553_3747_1_2072 :
    Nat :=
  Nat.add ec96553_3747_1_1494 ec96553_3747_1_1583

@[reducible] noncomputable def ec96553_3747_1_2074 :
    Nat :=
  Nat.add ec96553_3747_1_1596 ec96553_3747_1_1448

@[reducible] noncomputable def ec96553_3747_1_2079 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2072

@[reducible] noncomputable def ec96553_3747_1_2080 :
    Nat :=
  Nat.add ec96553_3747_1_1591 ec96553_3747_1_1498

@[reducible] noncomputable def ec96553_3747_1_2083 :
    Nat :=
  Nat.add ec96553_3747_1_1556 ec96553_3747_1_1566

@[reducible] noncomputable def ec96553_3747_1_2085 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2080

@[reducible] noncomputable def ec96553_3747_1_2086 :
    Nat :=
  Nat.add ec96553_3747_1_1868 ec96553_3747_1_871

@[reducible] noncomputable def ec96553_3747_1_2087 :
    Nat :=
  Nat.add ec96553_3747_1_1613 ec96553_3747_1_1474

@[reducible] noncomputable def ec96553_3747_1_2091 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2086

@[reducible] noncomputable def ec96553_3747_1_2092 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2087

@[reducible] noncomputable def ec96553_3747_1_2099 :
    Nat :=
  Nat.add ec96553_3747_1_1000 ec96553_3747_1_1853

@[reducible] noncomputable def ec96553_3747_1_2104 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2099

@[reducible] noncomputable def ec96553_3747_1_2108 :
    Nat :=
  Nat.add ec96553_3747_1_1172 ec96553_3747_1_1808

@[reducible] noncomputable def ec96553_3747_1_2109 :
    Nat :=
  Nat.add ec96553_3747_1_1242 ec96553_3747_1_1787

@[reducible] noncomputable def ec96553_3747_1_2110 :
    Nat :=
  Nat.add ec96553_3747_1_1605 ec96553_3747_1_1581

@[reducible] noncomputable def ec96553_3747_1_2114 :
    Nat :=
  ec96553_3747_1_34 ec96553_3747_1_2108

@[reducible] noncomputable def ec96553_3747_1_2117 :
    Nat :=
  Nat.add ec96553_3747_1_1607 ec96553_3747_1_1589

@[reducible] noncomputable def ec96553_3747_1_2119 :
    Nat :=
  ec96553_3747_1_4 ec96553_3747_1_2109

@[reducible] noncomputable def ec96553_3747_1_2121 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2110

@[reducible] noncomputable def ec96553_3747_1_2124 :
    Nat :=
  Nat.add ec96553_3747_1_1870 ec96553_3747_1_1133

@[reducible] noncomputable def ec96553_3747_1_2128 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2117

@[reducible] noncomputable def ec96553_3747_1_2129 :
    Nat :=
  Nat.add ec96553_3747_1_1765 ec96553_3747_1_1353

@[reducible] noncomputable def ec96553_3747_1_2135 :
    Nat :=
  ec96553_3747_1_49 ec96553_3747_1_2124

@[reducible] noncomputable def ec96553_3747_1_2142 :
    Nat :=
  ec96553_3747_1_77 ec96553_3747_1_2129

@[reducible] noncomputable def ec96553_3747_1_2145 :
    Nat :=
  Nat.add ec96553_3747_1_1234 ec96553_3747_1_1857

@[reducible] noncomputable def ec96553_3747_1_2153 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2145

@[reducible] noncomputable def ec96553_3747_1_2154 :
    Nat :=
  Nat.add ec96553_3747_1_1139 ec96553_3747_1_1917

@[reducible] noncomputable def ec96553_3747_1_2157 :
    Nat :=
  Nat.add ec96553_3747_1_1915 ec96553_3747_1_1146

@[reducible] noncomputable def ec96553_3747_1_2158 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2154

@[reducible] noncomputable def ec96553_3747_1_2160 :
    Nat :=
  ec96553_3747_1_61 ec96553_3747_1_2157

@[reducible] noncomputable def ec96553_3747_1_2170 :
    Nat :=
  Nat.add ec96553_3747_1_1768 ec96553_3747_1_1534

@[reducible] noncomputable def ec96553_3747_1_2172 :
    Nat :=
  Nat.add ec96553_3747_1_1317 ec96553_3747_1_1916

@[reducible] noncomputable def ec96553_3747_1_2173 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2170

@[reducible] noncomputable def ec96553_3747_1_2177 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2172

@[reducible] noncomputable def ec96553_3747_1_2187 :
    Nat :=
  Nat.add ec96553_3747_1_1927 ec96553_3747_1_1410

@[reducible] noncomputable def ec96553_3747_1_2190 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2187

@[reducible] noncomputable def ec96553_3747_1_2191 :
    Nat :=
  Nat.add ec96553_3747_1_1723 ec96553_3747_1_1647

@[reducible] noncomputable def ec96553_3747_1_2194 :
    Nat :=
  Nat.add ec96553_3747_1_1275 ec96553_3747_1_1985

@[reducible] noncomputable def ec96553_3747_1_2197 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2194

theorem ec96553_3747_1_2198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1669 g T a) ec96553_3747_1_330) (ec96553_3747_1_1669 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1669 g T a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ ec96553_3747_1_330)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ (ec96553_3747_1_1669 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_13 (ec96553_3747_1_1669 g T a) ec96553_3747_1_330 (ec96553_3747_1_1669 g T a)

@[reducible] noncomputable def ec96553_3747_1_2202 :
    Nat :=
  Nat.add ec96553_3747_1_1083 ec96553_3747_1_2069

@[reducible] noncomputable def ec96553_3747_1_2203 :
    Nat :=
  Nat.add ec96553_3747_1_1455 ec96553_3747_1_1943

@[reducible] noncomputable def ec96553_3747_1_2205 :
    Nat :=
  Nat.add ec96553_3747_1_1959 ec96553_3747_1_1421

@[reducible] noncomputable def ec96553_3747_1_2209 :
    Nat :=
  ec96553_3747_1_56 ec96553_3747_1_2203

@[reducible] noncomputable def ec96553_3747_1_2211 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2205

@[reducible] noncomputable def ec96553_3747_1_2212 :
    Nat :=
  Nat.add ec96553_3747_1_1827 ec96553_3747_1_1639

@[reducible] noncomputable def ec96553_3747_1_2215 :
    Nat :=
  Nat.add ec96553_3747_1_1685 ec96553_3747_1_1758

@[reducible] noncomputable def ec96553_3747_1_2228 :
    Nat :=
  Nat.add ec96553_3747_1_1724 ec96553_3747_1_1774

@[reducible] noncomputable def ec96553_3747_1_2230 :
    Nat :=
  Nat.add ec96553_3747_1_1782 ec96553_3747_1_1733

@[reducible] noncomputable def ec96553_3747_1_2234 :
    Nat :=
  Nat.add ec96553_3747_1_1802 ec96553_3747_1_1716

@[reducible] noncomputable def ec96553_3747_1_2236 :
    Nat :=
  Nat.add ec96553_3747_1_1618 ec96553_3747_1_1909

@[reducible] noncomputable def ec96553_3747_1_2248 :
    Nat :=
  Nat.add ec96553_3747_1_1815 ec96553_3747_1_1756

@[reducible] noncomputable def ec96553_3747_1_2249 :
    Nat :=
  Nat.add ec96553_3747_1_2055 ec96553_3747_1_1466

@[reducible] noncomputable def ec96553_3747_1_2252 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2249

@[reducible] noncomputable def ec96553_3747_1_2254 :
    Nat :=
  Nat.add ec96553_3747_1_1667 ec96553_3747_1_1940

@[reducible] noncomputable def ec96553_3747_1_2261 :
    Nat :=
  Nat.add ec96553_3747_1_1559 ec96553_3747_1_2074

@[reducible] noncomputable def ec96553_3747_1_2262 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2261

@[reducible] noncomputable def ec96553_3747_1_2263 :
    Nat :=
  Nat.add ec96553_3747_1_1535 ec96553_3747_1_2083

@[reducible] noncomputable def ec96553_3747_1_2264 :
    Nat :=
  Nat.add ec96553_3747_1_1603 ec96553_3747_1_2054

@[reducible] noncomputable def ec96553_3747_1_2265 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2263

@[reducible] noncomputable def ec96553_3747_1_2266 :
    Nat :=
  Nat.add ec96553_3747_1_1961 ec96553_3747_1_1708

@[reducible] noncomputable def ec96553_3747_1_2267 :
    Nat :=
  ec96553_3747_1_81 ec96553_3747_1_2264

@[reducible] noncomputable def ec96553_3747_1_2275 :
    Nat :=
  Nat.add ec96553_3747_1_1874 ec96553_3747_1_1987

@[reducible] noncomputable def ec96553_3747_1_2276 :
    Nat :=
  Nat.add ec96553_3747_1_1992 ec96553_3747_1_1875

@[reducible] noncomputable def ec96553_3747_1_2278 :
    Nat :=
  Nat.add ec96553_3747_1_2022 ec96553_3747_1_1872

@[reducible] noncomputable def ec96553_3747_1_2284 :
    Nat :=
  Nat.add ec96553_3747_1_1901 ec96553_3747_1_2015

@[reducible] noncomputable def ec96553_3747_1_2293 :
    Nat :=
  Nat.add ec96553_3747_1_1994 ec96553_3747_1_1939

@[reducible] noncomputable def ec96553_3747_1_2296 :
    Nat :=
  Nat.add ec96553_3747_1_2037 ec96553_3747_1_1922

@[reducible] noncomputable def ec96553_3747_1_2300 :
    Nat :=
  Nat.add ec96553_3747_1_1722 ec96553_3747_1_2135

@[reducible] noncomputable def ec96553_3747_1_2302 :
    Nat :=
  Nat.add ec96553_3747_1_1978 ec96553_3747_1_2002

@[reducible] noncomputable def ec96553_3747_1_2307 :
    Nat :=
  Nat.add ec96553_3747_1_1717 ec96553_3747_1_2160

@[reducible] noncomputable def ec96553_3747_1_2310 :
    Nat :=
  Nat.add ec96553_3747_1_1562 ec96553_3747_1_2215

@[reducible] noncomputable def ec96553_3747_1_2315 :
    Nat :=
  Nat.add ec96553_3747_1_2104 ec96553_3747_1_1911

@[reducible] noncomputable def ec96553_3747_1_2317 :
    Nat :=
  Nat.add ec96553_3747_1_1666 ec96553_3747_1_2191

@[reducible] noncomputable def ec96553_3747_1_2320 :
    Nat :=
  Nat.add ec96553_3747_1_2026 ec96553_3747_1_2047

@[reducible] noncomputable def ec96553_3747_1_2325 :
    Nat :=
  Nat.add ec96553_3747_1_2016 ec96553_3747_1_2068

theorem ec96553_3747_1_2327 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1669 g T a) (ec96553_3747_1_1250 g T)) (ec96553_3747_1_2024 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec96553_3747_1_1669 g T a)) (ec96553_3747_1_1250 g T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec96553_3747_1_2024 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_76 (ec96553_3747_1_1669 g T a) (ec96553_3747_1_1250 g T) (ec96553_3747_1_2024 g T a)

theorem ec96553_3747_1_2334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1679 g T a) ec96553_3747_1_105 (ec96553_3747_1_1051 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1730 g T a ec96553_3747_1_105 (ec96553_3747_1_997 g T a) (ec96553_3747_1_1051 g T a) (ec96553_3747_1_1727 g T a)

@[reducible] noncomputable def ec96553_3747_1_2341 :
    Nat :=
  Nat.add ec96553_3747_1_1668 ec96553_3747_1_2228

@[reducible] noncomputable def ec96553_3747_1_2343 :
    Nat :=
  Nat.add ec96553_3747_1_2079 ec96553_3747_1_2085

@[reducible] noncomputable def ec96553_3747_1_2344 :
    Nat :=
  Nat.add ec96553_3747_1_2042 ec96553_3747_1_2121

@[reducible] noncomputable def ec96553_3747_1_2346 :
    Nat :=
  Nat.add ec96553_3747_1_1862 ec96553_3747_1_2202

@[reducible] noncomputable def ec96553_3747_1_2355 :
    Nat :=
  Nat.add ec96553_3747_1_1657 ec96553_3747_1_2266

@[reducible] noncomputable def ec96553_3747_1_2356 :
    Nat :=
  Nat.add ec96553_3747_1_2128 ec96553_3747_1_2092

@[reducible] noncomputable def ec96553_3747_1_2359 :
    Nat :=
  Nat.add ec96553_3747_1_1548 ec96553_3747_1_2275

theorem ec96553_3747_1_2360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1669 g T a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_884 g T) ec96553_3747_1_330)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_884 g T) (ec96553_3747_1_1669 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2198 g T a (ec96553_3747_1_884 g T) (ec96553_3747_1_1677 g T a)

@[reducible] noncomputable def ec96553_3747_1_2362 :
    Nat :=
  Nat.add ec96553_3747_1_2119 ec96553_3747_1_2142

@[reducible] noncomputable def ec96553_3747_1_2371 :
    Nat :=
  Nat.add ec96553_3747_1_2173 ec96553_3747_1_2091

@[reducible] noncomputable def ec96553_3747_1_2374 :
    Nat :=
  Nat.add ec96553_3747_1_1823 ec96553_3747_1_2267

theorem ec96553_3747_1_2377 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a) ec96553_3747_1_105 (ec96553_3747_1_1387 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1881 g T a ec96553_3747_1_105 (ec96553_3747_1_997 g T a) (ec96553_3747_1_1387 g T a) (ec96553_3747_1_1884 g T a)

@[reducible] noncomputable def ec96553_3747_1_2392 :
    Nat :=
  Nat.add ec96553_3747_1_2011 ec96553_3747_1_2262

@[reducible] noncomputable def ec96553_3747_1_2394 :
    Nat :=
  Nat.add ec96553_3747_1_2211 ec96553_3747_1_2153

@[reducible] noncomputable def ec96553_3747_1_2399 :
    Nat :=
  Nat.add ec96553_3747_1_1814 ec96553_3747_1_2302

@[reducible] noncomputable def ec96553_3747_1_2403 :
    Nat :=
  Nat.add ec96553_3747_1_2190 ec96553_3747_1_2197

@[reducible] noncomputable def ec96553_3747_1_2413 :
    Nat :=
  Nat.add ec96553_3747_1_1930 ec96553_3747_1_2300

@[reducible] noncomputable def ec96553_3747_1_2416 :
    Nat :=
  Nat.add ec96553_3747_1_2177 ec96553_3747_1_2252

@[reducible] noncomputable def ec96553_3747_1_2419 :
    Nat :=
  Nat.add ec96553_3747_1_2158 ec96553_3747_1_2265

@[reducible] noncomputable def ec96553_3747_1_2420 :
    Nat :=
  Nat.add ec96553_3747_1_1575 ec96553_3747_1_2359

@[reducible] noncomputable def ec96553_3747_1_2422 :
    Nat :=
  Nat.add ec96553_3747_1_2033 ec96553_3747_1_2296

@[reducible] noncomputable def ec96553_3747_1_2428 :
    Nat :=
  Nat.add ec96553_3747_1_2114 ec96553_3747_1_2276

@[reducible] noncomputable def ec96553_3747_1_2430 :
    Nat :=
  Nat.add ec96553_3747_1_2230 ec96553_3747_1_2234

theorem ec96553_3747_1_2442 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1679 g T a) ec96553_3747_1_16 ec96553_3747_1_304 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1730 g T a ec96553_3747_1_16 (ec96553_3747_1_800 g T a) ec96553_3747_1_304 (ec96553_3747_1_2334 g T a)

theorem ec96553_3747_1_2452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_884 g T) (ec96553_3747_1_884 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Eq.mpr.{0} (@Eq.{1} Real (ec96553_3747_1_884 g T) (ec96553_3747_1_884 g T)) (@Eq.{1} Real (ec96553_3747_1_884 g T) (ec96553_3747_1_884 g T)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec96553_3747_1_884 g T) (ec96553_3747_1_884 g T)) (@Eq.{1} Real (ec96553_3747_1_884 g T) (ec96553_3747_1_884 g T))) (ec96553_3747_1_534 (fun (_a : Real) ↦ @Eq.{1} Real (ec96553_3747_1_884 g T) (ec96553_3747_1_725 g T _a)) ec96553_3747_1_662)) (@Eq.refl.{1} Real (ec96553_3747_1_884 g T))

@[reducible] noncomputable def ec96553_3747_1_2453 :
    Nat :=
  Nat.add ec96553_3747_1_2254 ec96553_3747_1_2278

@[reducible] noncomputable def ec96553_3747_1_2456 :
    Nat :=
  Nat.add ec96553_3747_1_2209 ec96553_3747_1_2315

theorem ec96553_3747_1_2461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_823 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec96553_3747_1_40 (ec96553_3747_1_823 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_3747_1_331 ec96553_3747_1_375 (@Eq.mpr.{0} (@Eq.{1} Real (ec96553_3747_1_823 g) (ec96553_3747_1_823 g)) (@Eq.{1} Real (ec96553_3747_1_823 g) (ec96553_3747_1_823 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec96553_3747_1_823 g) (ec96553_3747_1_823 g)) (@Eq.{1} Real (ec96553_3747_1_823 g) (ec96553_3747_1_823 g))) (ec96553_3747_1_534 (fun (_a : Real) ↦ @Eq.{1} Real (ec96553_3747_1_823 g) (ec96553_3747_1_688 g _a)) ec96553_3747_1_662)) (@Eq.refl.{1} Real (ec96553_3747_1_823 g)))

theorem ec96553_3747_1_2465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real (ec96553_3747_1_28 g a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_827 g a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @ec96553_3747_1_40 (ec96553_3747_1_827 g a) (ec96553_3747_1_28 g a) ec96553_3747_1_331 ec96553_3747_1_375 (@Eq.mpr.{0} (@Eq.{1} Real (ec96553_3747_1_827 g a) (ec96553_3747_1_827 g a)) (@Eq.{1} Real (ec96553_3747_1_827 g a) (ec96553_3747_1_827 g a)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec96553_3747_1_827 g a) (ec96553_3747_1_827 g a)) (@Eq.{1} Real (ec96553_3747_1_827 g a) (ec96553_3747_1_827 g a))) (ec96553_3747_1_534 (fun (_a : Real) ↦ @Eq.{1} Real (ec96553_3747_1_827 g a) (ec96553_3747_1_700 g a _a)) ec96553_3747_1_662)) (@Eq.refl.{1} Real (ec96553_3747_1_827 g a)))

theorem ec96553_3747_1_2469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec96553_3747_1_173 (ec96553_3747_1_1836 g T a) ec96553_3747_1_16 (ec96553_3747_1_1254 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1881 g T a ec96553_3747_1_16 (ec96553_3747_1_159 g T) (ec96553_3747_1_1254 g T a) (ec96553_3747_1_2377 g T a)

theorem ec96553_3747_1_2471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec96553_3747_1_159 g T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_884 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec96553_3747_1_918 g T (ec96553_3747_1_159 g T) ec96553_3747_1_331 ec96553_3747_1_375 (ec96553_3747_1_2452 g T)

@[reducible] noncomputable def ec96553_3747_1_2476 :
    Nat :=
  Nat.add ec96553_3747_1_2236 ec96553_3747_1_2362

@[reducible] noncomputable def ec96553_3747_1_2483 :
    Nat :=
  Nat.add ec96553_3747_1_2293 ec96553_3747_1_2320

@[reducible] noncomputable def ec96553_3747_1_2487 :
    Nat :=
  Nat.add ec96553_3747_1_2248 ec96553_3747_1_2374

theorem ec96553_3747_1_2496 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_827 g a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_823 g) ec96553_3747_1_330)) (ec96553_3747_1_1598 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @ec96553_3747_1_69 (ec96553_3747_1_827 g a) (ec96553_3747_1_823 g) ec96553_3747_1_330 (ec96553_3747_1_1414 g a) ec96553_3747_1_330 (ec96553_3747_1_1598 g a) (@ec96553_3747_1_385 (ec96553_3747_1_823 g) (ec96553_3747_1_823 g) (ec96553_3747_1_28 g a) ec96553_3747_1_331 (ec96553_3747_1_652 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_3747_1_331 ec96553_3747_1_1656)) (ec96553_3747_1_26 (ec96553_3747_1_827 g a)) (ec96553_3747_1_1606 g a)

@[reducible] noncomputable def ec96553_3747_1_2497 :
    Nat :=
  Nat.add ec96553_3747_1_2310 ec96553_3747_1_2341

@[reducible] noncomputable def ec96553_3747_1_2503 :
    Nat :=
  Nat.add ec96553_3747_1_2371 ec96553_3747_1_2284

@[reducible] noncomputable def ec96553_3747_1_2505 :
    Nat :=
  Nat.add ec96553_3747_1_2356 ec96553_3747_1_2307

@[reducible] noncomputable def ec96553_3747_1_2509 :
    Nat :=
  Nat.add ec96553_3747_1_2355 ec96553_3747_1_2317

theorem ec96553_3747_1_2510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @Eq.{1} Real (ec96553_3747_1_384 g a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1015 g a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @ec96553_3747_1_40 (ec96553_3747_1_1015 g a) (ec96553_3747_1_384 g a) ec96553_3747_1_331 ec96553_3747_1_375 (@Eq.mpr.{0} (@Eq.{1} Real (ec96553_3747_1_1015 g a) (ec96553_3747_1_1015 g a)) (@Eq.{1} Real (ec96553_3747_1_1015 g a) (ec96553_3747_1_1015 g a)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec96553_3747_1_1015 g a) (ec96553_3747_1_1015 g a)) (@Eq.{1} Real (ec96553_3747_1_1015 g a) (ec96553_3747_1_1015 g a))) (ec96553_3747_1_534 (fun (_a : Real) ↦ @Eq.{1} Real (ec96553_3747_1_1015 g a) (ec96553_3747_1_832 g a _a)) ec96553_3747_1_662)) (@Eq.refl.{1} Real (ec96553_3747_1_1015 g a)))

@[reducible] noncomputable def ec96553_3747_1_2511 :
    Nat :=
  Nat.add ec96553_3747_1_2343 ec96553_3747_1_2344

@[reducible] noncomputable def ec96553_3747_1_2521 :
    Nat :=
  Nat.add ec96553_3747_1_2394 ec96553_3747_1_2325

theorem ec96553_3747_1_2522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec96553_3747_1_335 ec96553_3747_1_330) (ec96553_3747_1_1250 g T)) (ec96553_3747_1_1251 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec96553_3747_1_35 ec96553_3747_1_335 ec96553_3747_1_330 (ec96553_3747_1_1250 g T) (ec96553_3747_1_1251 g T) ec96553_3747_1_330 (ec96553_3747_1_1251 g T) (@ec96553_3747_1_69 ec96553_3747_1_335 (ec96553_3747_1_884 g T) ec96553_3747_1_330 (ec96553_3747_1_861 g T) ec96553_3747_1_330 (ec96553_3747_1_1251 g T) (ec96553_3747_1_647 (ec96553_3747_1_159 g T) ec96553_3747_1_331 ec96553_3747_1_1658) (ec96553_3747_1_26 ec96553_3747_1_335) (ec96553_3747_1_1285 g T)) (ec96553_3747_1_30 (ec96553_3747_1_1250 g T)) (ec96553_3747_1_1285 g T)

@[reducible] noncomputable def ec96553_3747_1_2559 :
    Nat :=
  Nat.add ec96553_3747_1_2212 ec96553_3747_1_2476

@[reducible] noncomputable def ec96553_3747_1_2563 :
    Nat :=
  Nat.add ec96553_3747_1_2419 ec96553_3747_1_2392

theorem ec96553_3747_1_2567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)

theorem ec96553_3747_1_2568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)

theorem ec96553_3747_1_2569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)

theorem ec96553_3747_1_2570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_2566 g T a)

theorem ec96553_3747_1_2577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_2566 g T a)

@[reducible] noncomputable def ec96553_3747_1_2581 :
    Nat :=
  Nat.add ec96553_3747_1_2416 ec96553_3747_1_2403

@[reducible] noncomputable def ec96553_3747_1_2582 :
    Nat :=
  Nat.add ec96553_3747_1_2346 ec96553_3747_1_2453

@[reducible] noncomputable def ec96553_3747_1_2592 :
    Nat :=
  Nat.add ec96553_3747_1_2413 ec96553_3747_1_2430

@[reducible] noncomputable def ec96553_3747_1_2594 :
    Nat :=
  Nat.add ec96553_3747_1_2428 ec96553_3747_1_2422

theorem ec96553_3747_1_2604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1414 g a) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_844 T) ec96553_3747_1_330)) (ec96553_3747_1_1832 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_69 (ec96553_3747_1_1414 g a) (ec96553_3747_1_844 T) ec96553_3747_1_330 (ec96553_3747_1_1681 g T a) ec96553_3747_1_330 (ec96553_3747_1_1832 g T a) (@ec96553_3747_1_17 (ec96553_3747_1_823 g) (ec96553_3747_1_844 T) (ec96553_3747_1_1429 g T) (ec96553_3747_1_28 g a) ec96553_3747_1_331 (@ec96553_3747_1_385 (ec96553_3747_1_844 T) (ec96553_3747_1_844 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_3747_1_331 (ec96553_3747_1_652 (ec96553_3747_1_86 T) ec96553_3747_1_331 ec96553_3747_1_1656))) (ec96553_3747_1_26 (ec96553_3747_1_1414 g a)) (ec96553_3747_1_1850 g T a)

@[reducible] noncomputable def ec96553_3747_1_2628 :
    Nat :=
  Nat.add ec96553_3747_1_2399 ec96553_3747_1_2483

@[reducible] noncomputable def ec96553_3747_1_2639 :
    Nat :=
  Nat.add ec96553_3747_1_2420 ec96553_3747_1_2497

@[reducible] noncomputable def ec96553_3747_1_2654 :
    Nat :=
  Nat.add ec96553_3747_1_2456 ec96553_3747_1_2503

theorem ec96553_3747_1_2663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_861 g T) ec96553_3747_1_330) (ec96553_3747_1_1350 g a)) (ec96553_3747_1_1669 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_35 (ec96553_3747_1_861 g T) ec96553_3747_1_330 (ec96553_3747_1_1350 g a) (ec96553_3747_1_1669 g T a) ec96553_3747_1_330 (ec96553_3747_1_1669 g T a) (@ec96553_3747_1_69 (ec96553_3747_1_861 g T) (ec96553_3747_1_1015 g a) ec96553_3747_1_330 (ec96553_3747_1_1561 g T a) ec96553_3747_1_330 (ec96553_3747_1_1669 g T a) (@ec96553_3747_1_17 ec96553_3747_1_335 (ec96553_3747_1_1015 g a) (ec96553_3747_1_1014 g a) (ec96553_3747_1_159 g T) ec96553_3747_1_331 (ec96553_3747_1_647 (ec96553_3747_1_384 g a) ec96553_3747_1_331 ec96553_3747_1_1658)) (ec96553_3747_1_26 (ec96553_3747_1_861 g T)) (ec96553_3747_1_1677 g T a)) (ec96553_3747_1_30 (ec96553_3747_1_1350 g a)) (ec96553_3747_1_1677 g T a)

theorem ec96553_3747_1_2667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_780 g) ec96553_3747_1_330) (ec96553_3747_1_1190 g)) (ec96553_3747_1_1585 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec96553_3747_1_35 (ec96553_3747_1_780 g) ec96553_3747_1_330 (ec96553_3747_1_1190 g) (ec96553_3747_1_1585 g) ec96553_3747_1_330 (ec96553_3747_1_1585 g) (@ec96553_3747_1_69 (ec96553_3747_1_780 g) (ec96553_3747_1_823 g) ec96553_3747_1_330 (ec96553_3747_1_1380 g) ec96553_3747_1_330 (ec96553_3747_1_1585 g) (ec96553_3747_1_1584 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_3747_1_331 (ec96553_3747_1_729 g (ec96553_3747_1_693 ec96553_3747_1_2273))) (ec96553_3747_1_26 (ec96553_3747_1_780 g)) (ec96553_3747_1_1595 g)) (ec96553_3747_1_1239 g) (ec96553_3747_1_1595 g)

@[reducible] noncomputable def ec96553_3747_1_2720 :
    Nat :=
  Nat.add ec96553_3747_1_2511 ec96553_3747_1_2505

@[reducible] noncomputable def ec96553_3747_1_2750 :
    Nat :=
  Nat.add ec96553_3747_1_2487 ec96553_3747_1_2581

@[reducible] noncomputable def ec96553_3747_1_2788 :
    Nat :=
  Nat.add ec96553_3747_1_2521 ec96553_3747_1_2563

@[reducible] noncomputable def ec96553_3747_1_2789 :
    Nat :=
  Nat.add ec96553_3747_1_2509 ec96553_3747_1_2594

theorem ec96553_3747_1_2790 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec96553_3747_1_67))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec96553_3747_1_431) (ec96553_3747_1_1153 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Mathlib.Tactic.Ring.Common.div_congr.{0} Real ec96553_3747_1_67 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec96553_3747_1_1187 g) ec96553_3747_1_431 ec96553_3747_1_633 (ec96553_3747_1_1153 g) (@ec96553_3747_1_40 (ec96553_3747_1_813 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec96553_3747_1_331 ec96553_3747_1_375 (@Eq.mpr.{0} (@Eq.{1} Real (ec96553_3747_1_813 g) (ec96553_3747_1_813 g)) (@Eq.{1} Real (ec96553_3747_1_813 g) (ec96553_3747_1_813 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec96553_3747_1_813 g) (ec96553_3747_1_813 g)) (@Eq.{1} Real (ec96553_3747_1_813 g) (ec96553_3747_1_813 g))) (ec96553_3747_1_534 (fun (_a : Real) ↦ @Eq.{1} Real (ec96553_3747_1_813 g) (ec96553_3747_1_690 g _a)) ec96553_3747_1_662)) (@Eq.refl.{1} Real (ec96553_3747_1_813 g)))) ec96553_3747_1_996 (@Mathlib.Tactic.Ring.Common.div_pf.{0} Real ec96553_3747_1_67 (ec96553_3747_1_1187 g) ec96553_3747_1_633 ec96553_3747_1_605 (ec96553_3747_1_1153 g) (@Mathlib.Tactic.Ring.Common.inv_single.{0} Real ec96553_3747_1_67 ec96553_3747_1_335 ec96553_3747_1_256 (@ec96553_3747_1_229 ec96553_3747_1_552 ec96553_3747_1_946)) (@ec96553_3747_1_35 (ec96553_3747_1_813 g) ec96553_3747_1_330 ec96553_3747_1_605 (ec96553_3747_1_1153 g) ec96553_3747_1_330 (ec96553_3747_1_1153 g) (@ec96553_3747_1_69 (ec96553_3747_1_813 g) ec96553_3747_1_256 ec96553_3747_1_330 (ec96553_3747_1_780 g) ec96553_3747_1_330 (ec96553_3747_1_1153 g) (@ec96553_3747_1_385 ec96553_3747_1_256 ec96553_3747_1_256 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec96553_3747_1_331 (@ec96553_3747_1_229 ec96553_3747_1_604 ec96553_3747_1_2052)) (ec96553_3747_1_26 (ec96553_3747_1_813 g)) (ec96553_3747_1_1189 g)) (ec96553_3747_1_30 ec96553_3747_1_605) (ec96553_3747_1_1189 g)))

theorem ec96553_3747_1_2791 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1380 g) ec96553_3747_1_330) (ec96553_3747_1_1218 T)) (ec96553_3747_1_1810 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec96553_3747_1_35 (ec96553_3747_1_1380 g) ec96553_3747_1_330 (ec96553_3747_1_1218 T) (ec96553_3747_1_1810 g T) ec96553_3747_1_330 (ec96553_3747_1_1810 g T) (@ec96553_3747_1_69 (ec96553_3747_1_1380 g) (ec96553_3747_1_844 T) ec96553_3747_1_330 (ec96553_3747_1_1665 g T) ec96553_3747_1_330 (ec96553_3747_1_1810 g T) (@ec96553_3747_1_17 (ec96553_3747_1_780 g) (ec96553_3747_1_844 T) (ec96553_3747_1_1405 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_3747_1_331 (ec96553_3747_1_1584 g (ec96553_3747_1_86 T) ec96553_3747_1_331 (ec96553_3747_1_729 g (ec96553_3747_1_693 ec96553_3747_1_2381)))) (ec96553_3747_1_26 (ec96553_3747_1_1380 g)) (ec96553_3747_1_1829 g T)) (ec96553_3747_1_1276 T) (ec96553_3747_1_1829 g T)

@[reducible] noncomputable def ec96553_3747_1_2793 :
    Nat :=
  Nat.add ec96553_3747_1_2559 ec96553_3747_1_2628

@[reducible] noncomputable def ec96553_3747_1_2797 :
    Nat :=
  Nat.add ec96553_3747_1_2592 ec96553_3747_1_2654

@[reducible] noncomputable def ec96553_3747_1_2802 :
    Nat :=
  Nat.add ec96553_3747_1_2582 ec96553_3747_1_2720

theorem ec96553_3747_1_2810 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_708 (ec96553_3747_1_2524 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_708 (ec96553_3747_1_979 g T) (ec96553_3747_1_2524 g T a) (ec96553_3747_1_2567 g T a)

@[reducible] noncomputable def ec96553_3747_1_2812 :
    Nat :=
  Nat.add ec96553_3747_1_2750 ec96553_3747_1_2788

theorem ec96553_3747_1_2821 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_697 (ec96553_3747_1_2499 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_697 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2499 g T a) (ec96553_3747_1_2810 g T a)

theorem ec96553_3747_1_2830 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_997 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_237 (ec96553_3747_1_1679 g T a) (ec96553_3747_1_379 ec96553_3747_1_728) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_997 g T a) (nat_lit 0) ec96553_3747_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_1731 g T a)) (ec96553_3747_1_1728 g T a ec96553_3747_1_105 (ec96553_3747_1_997 g T a) (ec96553_3747_1_1051 g T a) (ec96553_3747_1_1727 g T a)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec96553_3747_1_1737 g T a ec96553_3747_1_359 ec96553_3747_1_728 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_1731 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_800 g T a) (nat_lit 0) ec96553_3747_1_292 (ec96553_3747_1_1735 g T a) (ec96553_3747_1_1732 g T a ec96553_3747_1_16 (ec96553_3747_1_800 g T a) ec96553_3747_1_304 (ec96553_3747_1_2334 g T a)) ((ec96553_3747_1_765 g T a).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec96553_3747_1_105 (ec96553_3747_1_740 g T) (Nat.add ec96553_3747_1_337 ec96553_3747_1_445) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_585 g T) (nat_lit 0) ec96553_3747_1_239 (ec96553_3747_1_828 g T) (ec96553_3747_1_1748 g T) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_3747_1_831 g T ec96553_3747_1_337 ec96553_3747_1_445 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_3747_1_819 g T) ec96553_3747_1_258 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_819 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_159 g T) (nat_lit 0) ec96553_3747_1_196 (ec96553_3747_1_829 g T) (ec96553_3747_1_2051 g T) (ec96553_3747_1_100 g T))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_819 g T) (ec96553_3747_1_219 g T) (ec96553_3747_1_585 g T) ec96553_3747_1_278 ec96553_3747_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_3747_1_819 g T) (ec96553_3747_1_159 g T) ec96553_3747_1_190 (nat_lit 2) (ec96553_3747_1_2050 g T)) (ec96553_3747_1_1747 g T) (ec96553_3747_1_1096 g T)))) (ec96553_3747_1_369 g a))) (ec96553_3747_1_1737 g T a ec96553_3747_1_312 ec96553_3747_1_614 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_1731 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_247 (ec96553_3747_1_1735 g T a) (ec96553_3747_1_1732 g T a (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2442 g T a)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_1731 g T a) (ec96553_3747_1_907 g T a) (ec96553_3747_1_997 g T a) ec96553_3747_1_474 ec96553_3747_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_1731 g T a) (ec96553_3747_1_800 g T a) ec96553_3747_1_164 ec96553_3747_1_325 ec96553_3747_1_238 (ec96553_3747_1_1728 g T a ec96553_3747_1_16 (ec96553_3747_1_800 g T a) ec96553_3747_1_304 (ec96553_3747_1_2334 g T a)) (ec96553_3747_1_1728 g T a (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2442 g T a))) (ec96553_3747_1_1732 g T a ec96553_3747_1_105 (ec96553_3747_1_997 g T a) (ec96553_3747_1_1051 g T a) (ec96553_3747_1_1727 g T a)) (ec96553_3747_1_910 g T a))))

theorem ec96553_3747_1_2845 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2082 g a) (ec96553_3747_1_1218 T)) (ec96553_3747_1_2241 g T a) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_758 g a) (ec96553_3747_1_86 T)) (ec96553_3747_1_2241 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_63 (ec96553_3747_1_758 g a) (ec96553_3747_1_2082 g a) (ec96553_3747_1_86 T) (ec96553_3747_1_1218 T) (ec96553_3747_1_2241 g T a) (@ec96553_3747_1_63 (ec96553_3747_1_663 g a) (ec96553_3747_1_1687 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_1190 g) (ec96553_3747_1_2082 g a) (@ec96553_3747_1_48 (ec96553_3747_1_28 g a) (ec96553_3747_1_1202 g a) (ec96553_3747_1_562 g) (ec96553_3747_1_1153 g) (ec96553_3747_1_1687 g a) (ec96553_3747_1_2465 g a) (ec96553_3747_1_2790 g) (@ec96553_3747_1_396 (ec96553_3747_1_1153 g) (ec96553_3747_1_1153 g) (ec96553_3747_1_827 g a) (ec96553_3747_1_70 (ec96553_3747_1_1153 g)))) (ec96553_3747_1_2461 g) (@ec96553_3747_1_862 g a (ec96553_3747_1_1153 g) (ec96553_3747_1_1190 g) (ec96553_3747_1_1598 g a) (ec96553_3747_1_1585 g) (ec96553_3747_1_2082 g a) (ec96553_3747_1_2496 g a) (ec96553_3747_1_2667 g) (@ec96553_3747_1_396 (ec96553_3747_1_1585 g) (ec96553_3747_1_1585 g) (ec96553_3747_1_1414 g a) (ec96553_3747_1_70 (ec96553_3747_1_1585 g))))) (ec96553_3747_1_2467 T)

theorem ec96553_3747_1_2886 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1832 g T a) (ec96553_3747_1_1669 g T a)) (ec96553_3747_1_2204 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_493 g T a) (ec96553_3747_1_685 g T a)) (ec96553_3747_1_2204 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_48 (ec96553_3747_1_493 g T a) (ec96553_3747_1_1832 g T a) (ec96553_3747_1_685 g T a) (ec96553_3747_1_1669 g T a) (ec96553_3747_1_2204 g T a) (@ec96553_3747_1_63 (ec96553_3747_1_336 g a) (ec96553_3747_1_1598 g a) (ec96553_3747_1_86 T) (ec96553_3747_1_1218 T) (ec96553_3747_1_1832 g T a) (@ec96553_3747_1_63 (ec96553_3747_1_28 g a) (ec96553_3747_1_1202 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_1190 g) (ec96553_3747_1_1598 g a) (ec96553_3747_1_2465 g a) (ec96553_3747_1_2461 g) (@ec96553_3747_1_862 g a ec96553_3747_1_330 (ec96553_3747_1_1190 g) (ec96553_3747_1_1598 g a) ec96553_3747_1_330 (ec96553_3747_1_1598 g a) (ec96553_3747_1_2496 g a) (ec96553_3747_1_1239 g) (ec96553_3747_1_1606 g a))) (ec96553_3747_1_2467 T) (@ec96553_3747_1_1447 g a ec96553_3747_1_330 (ec96553_3747_1_1218 T) (ec96553_3747_1_1832 g T a) ec96553_3747_1_330 (ec96553_3747_1_1832 g T a) (ec96553_3747_1_2604 g T a) (ec96553_3747_1_1276 T) (ec96553_3747_1_1850 g T a))) (@ec96553_3747_1_63 (ec96553_3747_1_475 g T) (ec96553_3747_1_1251 g T) (ec96553_3747_1_384 g a) (ec96553_3747_1_1350 g a) (ec96553_3747_1_1669 g T a) (@ec96553_3747_1_63 ec96553_3747_1_215 ec96553_3747_1_633 (ec96553_3747_1_159 g T) (ec96553_3747_1_1250 g T) (ec96553_3747_1_1251 g T) (@ec96553_3747_1_14 ec96553_3747_1_215 (nat_lit 2) ec96553_3747_1_588) (ec96553_3747_1_2471 g T) (ec96553_3747_1_2522 g T)) (ec96553_3747_1_2510 g a) (ec96553_3747_1_2663 g T a))

theorem ec96553_3747_1_2892 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_493 g T a) (ec96553_3747_1_685 g T a)) (ec96553_3747_1_2204 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2886 g T a (@ec96553_3747_1_396 (ec96553_3747_1_1669 g T a) (ec96553_3747_1_1669 g T a) (ec96553_3747_1_1681 g T a) (ec96553_3747_1_70 (ec96553_3747_1_1669 g T a)))

theorem ec96553_3747_1_2899 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_1883 g T a) (Nat.add ec96553_3747_1_388 ec96553_3747_1_757) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1888 g T a ec96553_3747_1_388 ec96553_3747_1_757 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_1883 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_997 g T a) (nat_lit 0) ec96553_3747_1_348 (ec96553_3747_1_1887 g T a) (ec96553_3747_1_1885 g T a ec96553_3747_1_105 (ec96553_3747_1_997 g T a) (ec96553_3747_1_1387 g T a) (ec96553_3747_1_1884 g T a)) (ec96553_3747_1_2830 g T a)) (ec96553_3747_1_1888 g T a ec96553_3747_1_359 ec96553_3747_1_612 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_3747_1_1883 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_159 g T) (nat_lit 0) ec96553_3747_1_292 (ec96553_3747_1_1887 g T a) (ec96553_3747_1_1885 g T a ec96553_3747_1_16 (ec96553_3747_1_159 g T) (ec96553_3747_1_1254 g T a) (ec96553_3747_1_2377 g T a)) (ec96553_3747_1_100 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_3747_1_1883 g T a) (ec96553_3747_1_1118 g T a) (ec96553_3747_1_1191 g T a) ec96553_3747_1_516 ec96553_3747_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_3747_1_1883 g T a) (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_346 ec96553_3747_1_325 (ec96553_3747_1_1882 g T a ec96553_3747_1_105 (ec96553_3747_1_997 g T a) (ec96553_3747_1_1387 g T a) (ec96553_3747_1_1884 g T a)) (ec96553_3747_1_1882 g T a ec96553_3747_1_16 (ec96553_3747_1_159 g T) (ec96553_3747_1_1254 g T a) (ec96553_3747_1_2377 g T a))) (ec96553_3747_1_1885 g T a (nat_lit 1) (ec96553_3747_1_1191 g T a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2469 g T a)) (ec96553_3747_1_1119 g T a)))

theorem ec96553_3747_1_2913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_374 ec96553_3747_1_631 → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2204 g T a) ec96553_3747_1_631) (ec96553_3747_1_2243 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1108 g T a) ec96553_3747_1_374) (ec96553_3747_1_2243 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_48 (ec96553_3747_1_1108 g T a) (ec96553_3747_1_2204 g T a) ec96553_3747_1_374 ec96553_3747_1_631 (ec96553_3747_1_2243 g T a) (ec96553_3747_1_2892 g T a)

theorem ec96553_3747_1_2914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2204 g T a) ec96553_3747_1_631) (ec96553_3747_1_2243 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1108 g T a) ec96553_3747_1_374) (ec96553_3747_1_2243 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2913 g T a (@ec96553_3747_1_14 ec96553_3747_1_374 (nat_lit 1) (@ec96553_3747_1_188 ec96553_3747_1_374 (nat_lit 1) ec96553_3747_1_197))

theorem ec96553_3747_1_2916 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec96553_3747_1_2386 g T a) (ec96553_3747_1_2386 g T a)) ec96553_3747_1_330 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing (ec96553_3747_1_2386 g T a) (ec96553_3747_1_2386 g T a) (ec96553_3747_1_351 ec96553_3747_1_282 (ec96553_3747_1_2368 g T a)) ec96553_3747_1_330 (@ec96553_3747_1_41 ec96553_3747_1_328 (ec96553_3747_1_2376 g T a) ec96553_3747_1_282 (ec96553_3747_1_2368 g T a) ec96553_3747_1_1688 (@ec96553_3747_1_41 (ec96553_3747_1_1681 g T a) (ec96553_3747_1_2270 g T a) (ec96553_3747_1_1671 g T a) (ec96553_3747_1_2268 g T a) (@ec96553_3747_1_65 (ec96553_3747_1_28 g a) ec96553_3747_1_331 (ec96553_3747_1_1429 g T) (ec96553_3747_1_1411 g T) (@ec96553_3747_1_415 g (ec96553_3747_1_844 T) (ec96553_3747_1_816 T) (@ec96553_3747_1_432 T ec96553_3747_1_328 ec96553_3747_1_282 ec96553_3747_1_1688))) (@ec96553_3747_1_41 (ec96553_3747_1_1665 g T) (ec96553_3747_1_2024 g T a) (ec96553_3747_1_1653 g T) (ec96553_3747_1_2003 g T a) (@ec96553_3747_1_415 g (ec96553_3747_1_1405 g T) (ec96553_3747_1_1371 g T) (@ec96553_3747_1_432 T (ec96553_3747_1_780 g) (ec96553_3747_1_746 g) (@ec96553_3747_1_65 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec96553_3747_1_331 ec96553_3747_1_256 ec96553_3747_1_144 (@Mathlib.Meta.NormNum.IsRat.to_raw_eq.{0} Real (Int.negOfNat (nat_lit 1)) (nat_lit 2) Real.instDivisionRing ec96553_3747_1_545 ec96553_3747_1_2443)))) (@ec96553_3747_1_41 (ec96553_3747_1_884 g T) (ec96553_3747_1_1669 g T a) (ec96553_3747_1_834 g T) (ec96553_3747_1_1659 g T a) (@ec96553_3747_1_470 g T ec96553_3747_1_328 ec96553_3747_1_282 ec96553_3747_1_1688) (@ec96553_3747_1_41 (ec96553_3747_1_1561 g T a) ec96553_3747_1_330 (ec96553_3747_1_1531 g T a) ec96553_3747_1_330 (@ec96553_3747_1_470 g T (ec96553_3747_1_1014 g a) (ec96553_3747_1_976 g a) (@ec96553_3747_1_65 (ec96553_3747_1_384 g a) ec96553_3747_1_331 ec96553_3747_1_335 ec96553_3747_1_284 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec96553_3747_1_456 ec96553_3747_1_335) (Int.negOfNat (nat_lit 2)) ec96553_3747_1_147 (@ec96553_3747_1_539 ec96553_3747_1_335 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) ec96553_3747_1_491 ec96553_3747_1_590 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 2))))))) (@Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing)))))) (@ec96553_3747_1_25 ec96553_3747_1_328 (ec96553_3747_1_2376 g T a) ec96553_3747_1_282 (ec96553_3747_1_2368 g T a) ec96553_3747_1_330 ec96553_3747_1_1753 (@ec96553_3747_1_25 (ec96553_3747_1_1681 g T a) (ec96553_3747_1_2270 g T a) (ec96553_3747_1_1671 g T a) (ec96553_3747_1_2268 g T a) ec96553_3747_1_330 (@ec96553_3747_1_74 (ec96553_3747_1_1429 g T) (ec96553_3747_1_1411 g T) (ec96553_3747_1_28 g a) ec96553_3747_1_331 (@ec96553_3747_1_74 (ec96553_3747_1_844 T) (ec96553_3747_1_816 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_3747_1_331 (ec96553_3747_1_512 (ec96553_3747_1_86 T) ec96553_3747_1_331 ec96553_3747_1_1753))) (@ec96553_3747_1_25 (ec96553_3747_1_1665 g T) (ec96553_3747_1_2024 g T a) (ec96553_3747_1_1653 g T) (ec96553_3747_1_2003 g T a) ec96553_3747_1_330 (@ec96553_3747_1_74 (ec96553_3747_1_1405 g T) (ec96553_3747_1_1371 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_3747_1_331 (@ec96553_3747_1_74 (ec96553_3747_1_780 g) (ec96553_3747_1_746 g) (ec96553_3747_1_86 T) ec96553_3747_1_331 (@ec96553_3747_1_74 ec96553_3747_1_256 ec96553_3747_1_144 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec96553_3747_1_331 (@Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec96553_3747_1_5 ec96553_3747_1_540 (nat_lit 0) (@Mathlib.Meta.NormNum.IsRat.to_isInt.{0} Real ec96553_3747_1_5 ec96553_3747_1_540 (Int.ofNat (nat_lit 0)) (@Mathlib.Meta.NormNum.isRat_add.{0} Real ec96553_3747_1_5 ec96553_3747_1_351 ec96553_3747_1_256 ec96553_3747_1_144 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) (nat_lit 2) (nat_lit 2) (nat_lit 1) (nat_lit 4) ec96553_3747_1_414 ec96553_3747_1_2418 (@Mathlib.Meta.NormNum.IsRat.of_raw.{0} Real Real.instDivisionRing (Int.negOfNat (nat_lit 1)) (nat_lit 2) (@Mathlib.Meta.NormNum.IsRat.den_nz.{0} Real Real.instDivisionRing ec96553_3747_1_545 (Int.negOfNat (nat_lit 1)) (nat_lit 2) ec96553_3747_1_2443)) ec96553_3747_1_94 (@Eq.refl.{1} Nat (nat_lit 4)))))))) (@ec96553_3747_1_25 (ec96553_3747_1_884 g T) (ec96553_3747_1_1669 g T a) (ec96553_3747_1_834 g T) (ec96553_3747_1_1659 g T a) ec96553_3747_1_330 (ec96553_3747_1_512 (ec96553_3747_1_159 g T) ec96553_3747_1_331 ec96553_3747_1_1753) (@ec96553_3747_1_25 (ec96553_3747_1_1561 g T a) ec96553_3747_1_330 (ec96553_3747_1_1531 g T a) ec96553_3747_1_330 ec96553_3747_1_330 (@ec96553_3747_1_74 (ec96553_3747_1_1014 g a) (ec96553_3747_1_976 g a) (ec96553_3747_1_159 g T) ec96553_3747_1_331 (@ec96553_3747_1_74 ec96553_3747_1_335 ec96553_3747_1_284 (ec96553_3747_1_384 g a) ec96553_3747_1_331 (@ec96553_3747_1_216 (ec96553_3747_1_518 ec96553_3747_1_284) (nat_lit 0) (@ec96553_3747_1_460 ec96553_3747_1_335 ec96553_3747_1_284 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) (Int.ofNat (nat_lit 0)) ec96553_3747_1_414 ec96553_3747_1_590 (ec96553_3747_1_208 (Int.negOfNat (nat_lit 2))) ec96553_3747_1_94)))) (ec96553_3747_1_70 ec96553_3747_1_330))))))

theorem ec96553_3747_1_2929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1108 g T a) ec96553_3747_1_374) (ec96553_3747_1_2243 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2914 g T a (@ec96553_3747_1_13 (ec96553_3747_1_2204 g T a) ec96553_3747_1_330 (ec96553_3747_1_2204 g T a) ec96553_3747_1_328 (ec96553_3747_1_10 (ec96553_3747_1_2204 g T a)))

theorem ec96553_3747_1_2942 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_1191 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_237 (ec96553_3747_1_1836 g T a) (ec96553_3747_1_401 ec96553_3747_1_757) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_1191 g T a) (nat_lit 0) ec96553_3747_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_3747_1_1883 g T a)) (ec96553_3747_1_1882 g T a (nat_lit 1) (ec96553_3747_1_1191 g T a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec96553_3747_1_2469 g T a)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec96553_3747_1_2899 g T a)

theorem ec96553_3747_1_2946 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec96553_3747_1_1191 g T a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec96553_3747_1_997 g T a))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec96553_3747_1_1191 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec96553_3747_1_997 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_146 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_997 g T a) (ec96553_3747_1_2942 g T a)

theorem ec96553_3747_1_2955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_339 g T) (ec96553_3747_1_1250 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2243 g T a) (ec96553_3747_1_1250 g T)) (ec96553_3747_1_2282 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1368 g T a) (ec96553_3747_1_339 g T)) (ec96553_3747_1_2282 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_48 (ec96553_3747_1_1368 g T a) (ec96553_3747_1_2243 g T a) (ec96553_3747_1_339 g T) (ec96553_3747_1_1250 g T) (ec96553_3747_1_2282 g T a) (ec96553_3747_1_2929 g T a)

theorem ec96553_3747_1_2960 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_758 g a) (ec96553_3747_1_86 T)) (ec96553_3747_1_2241 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2845 g T a (@ec96553_3747_1_1447 g a (ec96553_3747_1_1585 g) (ec96553_3747_1_1218 T) (ec96553_3747_1_1832 g T a) (ec96553_3747_1_1810 g T) (ec96553_3747_1_2241 g T a) (ec96553_3747_1_2604 g T a) (ec96553_3747_1_2791 g T) (@ec96553_3747_1_396 (ec96553_3747_1_1810 g T) (ec96553_3747_1_1810 g T) (ec96553_3747_1_1681 g T a) (ec96553_3747_1_70 (ec96553_3747_1_1810 g T))))

theorem ec96553_3747_1_2966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2243 g T a) (ec96553_3747_1_1250 g T)) (ec96553_3747_1_2282 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1368 g T a) (ec96553_3747_1_339 g T)) (ec96553_3747_1_2282 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2955 g T a (@ec96553_3747_1_918 g T (ec96553_3747_1_339 g T) ec96553_3747_1_331 ec96553_3747_1_375 (ec96553_3747_1_2452 g T))

theorem ec96553_3747_1_2980 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2090 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2241 g T a) (ec96553_3747_1_2090 g T a)) (ec96553_3747_1_2386 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_888 g T a) (ec96553_3747_1_1191 g T a)) (ec96553_3747_1_2386 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_48 (ec96553_3747_1_888 g T a) (ec96553_3747_1_2241 g T a) (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2090 g T a) (ec96553_3747_1_2386 g T a) (ec96553_3747_1_2960 g T a)

theorem ec96553_3747_1_2999 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1368 g T a) (ec96553_3747_1_339 g T)) (ec96553_3747_1_2282 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2966 g T a (@ec96553_3747_1_76 (ec96553_3747_1_2204 g T a) (ec96553_3747_1_1250 g T) (ec96553_3747_1_2271 g T a) ec96553_3747_1_328 (ec96553_3747_1_2327 g T a (ec96553_3747_1_1681 g T a) (ec96553_3747_1_2360 g T a)))

theorem ec96553_3747_1_3020 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_759 g T) (ec96553_3747_1_1810 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2282 g T a) (ec96553_3747_1_1810 g T)) (ec96553_3747_1_2386 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1546 g T a) (ec96553_3747_1_759 g T)) (ec96553_3747_1_2386 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_3747_1_48 (ec96553_3747_1_1546 g T a) (ec96553_3747_1_2282 g T a) (ec96553_3747_1_759 g T) (ec96553_3747_1_1810 g T) (ec96553_3747_1_2386 g T a) (ec96553_3747_1_2999 g T a)

theorem ec96553_3747_1_3132 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2241 g T a) (ec96553_3747_1_2090 g T a)) (ec96553_3747_1_2386 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_888 g T a) (ec96553_3747_1_1191 g T a)) (ec96553_3747_1_2386 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2980 g T a (@ec96553_3747_1_48 (ec96553_3747_1_997 g T a) (ec96553_3747_1_1807 g T a) (ec96553_3747_1_159 g T) (ec96553_3747_1_1250 g T) (ec96553_3747_1_2090 g T a) (@ec96553_3747_1_48 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1669 g T a) ec96553_3747_1_164 ec96553_3747_1_631 (ec96553_3747_1_1807 g T a) (@ec96553_3747_1_63 (ec96553_3747_1_585 g T) (ec96553_3747_1_1251 g T) (ec96553_3747_1_384 g a) (ec96553_3747_1_1350 g a) (ec96553_3747_1_1669 g T a) (@ec96553_3747_1_63 ec96553_3747_1_431 ec96553_3747_1_633 (ec96553_3747_1_159 g T) (ec96553_3747_1_1250 g T) (ec96553_3747_1_1251 g T) ec96553_3747_1_996 (ec96553_3747_1_2471 g T) (ec96553_3747_1_2522 g T)) (ec96553_3747_1_2510 g a) (ec96553_3747_1_2663 g T a)) (@ec96553_3747_1_14 ec96553_3747_1_164 (nat_lit 1) (@ec96553_3747_1_188 ec96553_3747_1_164 (nat_lit 1) ec96553_3747_1_197)) (ec96553_3747_1_2198 g T a ec96553_3747_1_328 (ec96553_3747_1_1677 g T a))) (ec96553_3747_1_2471 g T) (ec96553_3747_1_2327 g T a ec96553_3747_1_328 (ec96553_3747_1_2360 g T a)))

theorem ec96553_3747_1_3196 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_888 g T a) (ec96553_3747_1_1191 g T a)) (ec96553_3747_1_2386 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3132 g T a (@ec96553_3747_1_13 (ec96553_3747_1_2241 g T a) (ec96553_3747_1_2024 g T a) (ec96553_3747_1_2376 g T a) ec96553_3747_1_328 (@ec96553_3747_1_76 (ec96553_3747_1_1810 g T) (ec96553_3747_1_2024 g T a) (ec96553_3747_1_2270 g T a) (ec96553_3747_1_1681 g T a) (@ec96553_3747_1_396 (ec96553_3747_1_2024 g T a) (ec96553_3747_1_2024 g T a) (ec96553_3747_1_1665 g T) (ec96553_3747_1_70 (ec96553_3747_1_2024 g T a)))))

theorem ec96553_3747_1_3200 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_2282 g T a) (ec96553_3747_1_1810 g T)) (ec96553_3747_1_2386 g T a) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1546 g T a) (ec96553_3747_1_759 g T)) (ec96553_3747_1_2386 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3020 g T a (@ec96553_3747_1_63 (ec96553_3747_1_658 g) (ec96553_3747_1_1585 g) (ec96553_3747_1_86 T) (ec96553_3747_1_1218 T) (ec96553_3747_1_1810 g T) (@ec96553_3747_1_63 (ec96553_3747_1_562 g) (ec96553_3747_1_1153 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_3747_1_1190 g) (ec96553_3747_1_1585 g) (ec96553_3747_1_2790 g) (ec96553_3747_1_2461 g) (ec96553_3747_1_2667 g)) (ec96553_3747_1_2467 T) (ec96553_3747_1_2791 g T))

theorem ec96553_3747_1_3260 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_1546 g T a) (ec96553_3747_1_759 g T)) (ec96553_3747_1_2386 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3200 g T a (@ec96553_3747_1_76 (ec96553_3747_1_2271 g T a) (ec96553_3747_1_1810 g T) (ec96553_3747_1_2376 g T a) ec96553_3747_1_328 (@ec96553_3747_1_76 (ec96553_3747_1_2024 g T a) (ec96553_3747_1_1810 g T) (ec96553_3747_1_2270 g T a) (ec96553_3747_1_1681 g T a) (@ec96553_3747_1_13 (ec96553_3747_1_2024 g T a) ec96553_3747_1_330 (ec96553_3747_1_2024 g T a) (ec96553_3747_1_1665 g T) (ec96553_3747_1_10 (ec96553_3747_1_2024 g T a)))))

theorem ec96553_3747_1_3289 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1729 g T a) (ec96553_3747_1_2386 g T a) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec96553_3747_1_2386 g T a) (ec96553_3747_1_2386 g T a)) ec96553_3747_1_330 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a)) ec96553_3747_1_330 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing (ec96553_3747_1_1873 g T a) (ec96553_3747_1_2386 g T a) (ec96553_3747_1_1729 g T a) (ec96553_3747_1_2386 g T a) ec96553_3747_1_330 (ec96553_3747_1_3260 g T a)

theorem ec96553_3747_1_3908 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec96553_3747_1_2386 g T a) (ec96553_3747_1_2386 g T a)) ec96553_3747_1_330 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a)) ec96553_3747_1_330 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3289 g T a (ec96553_3747_1_3196 g T a)

theorem ec96553_3747_1_4197 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a)) ec96553_3747_1_330 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3908 g T a (ec96553_3747_1_2916 g T a)

theorem ec96553_3747_1_4202 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real ec96553_3747_1_126 ec96553_3747_1_330 ec96553_3747_1_330 → @Eq.{1} Real ec96553_3747_1_402 ec96553_3747_1_330 → @LE.le.{0} Real ec96553_3747_1_126 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a)) ec96553_3747_1_402 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @Mathlib.Tactic.Ring.le_congr.{0} Real ec96553_3747_1_126 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a)) ec96553_3747_1_330 ec96553_3747_1_330 ec96553_3747_1_402 (ec96553_3747_1_4197 g T a)

theorem ec96553_3747_1_4203 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_402 ec96553_3747_1_330 → @LE.le.{0} Real ec96553_3747_1_126 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a)) ec96553_3747_1_402 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4202 g T a (@le_refl.{0} Real ec96553_3747_1_18 ec96553_3747_1_330)

theorem ec96553_3747_1_4204 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real ec96553_3747_1_126 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a)) ec96553_3747_1_402 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4203 g T a (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec96553_3747_1_402 (@ec96553_3747_1_188 ec96553_3747_1_402 (nat_lit 0) (@Nat.cast_zero.{0} Real ec96553_3747_1_132)))

theorem ec96553_3747_1_4205 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @Mathlib.Tactic.LinearCombination.le_rearrange.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid (ec96553_3747_1_1873 g T a) (ec96553_3747_1_1729 g T a) (ec96553_3747_1_4204 g T a)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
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

@[reducible] noncomputable def ec24948_3334_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec24948_3334_1_25

@[reducible] noncomputable def ec24948_3334_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec24948_3334_1_23

@[reducible] noncomputable def ec24948_3334_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) ec24948_3334_1_65

@[reducible] noncomputable def ec24948_3334_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec24948_3334_1_67

@[reducible] noncomputable def ec24948_3334_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_3334_1_42

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

@[reducible] noncomputable def ec4053_686_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213700) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_7 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g T

@[reducible] noncomputable def ec4053_686_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.rho (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec4053_686_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec4053_686_1_33 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec4053_686_1_34 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec4053_686_1_39 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec4053_686_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_11

@[reducible] noncomputable def ec4053_686_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213700) ec4053_686_1_4

@[reducible] noncomputable def ec4053_686_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) ec4053_686_1_1

@[reducible] noncomputable def ec4053_686_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_10

@[reducible] noncomputable def ec4053_686_1_50 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_25 g)

@[reducible] noncomputable def ec4053_686_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_686_1_6

@[reducible] noncomputable def ec4053_686_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4053_686_1_18

@[reducible] noncomputable def ec4053_686_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec4053_686_1_11

@[reducible] noncomputable def ec4053_686_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec4053_686_1_23

@[reducible] noncomputable def ec4053_686_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec4053_686_1_2

@[reducible] noncomputable def ec4053_686_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4053_686_1_3

@[reducible] noncomputable def ec4053_686_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec4053_686_1_13

@[reducible] noncomputable def ec4053_686_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) ec4053_686_1_9

@[reducible] noncomputable def ec4053_686_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec4053_686_1_0

@[reducible] noncomputable def ec4053_686_1_75 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec4053_686_1_34 g)

@[reducible] noncomputable def ec4053_686_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec4053_686_1_39 g)

@[reducible] noncomputable def ec4053_686_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4053_686_1_39 g)

@[reducible] noncomputable def ec4053_686_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4053_686_1_54

@[reducible] noncomputable def ec4053_686_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) ec4053_686_1_66

@[reducible] noncomputable def ec4053_686_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec4053_686_1_58

@[reducible] noncomputable def ec4053_686_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_48

@[reducible] noncomputable def ec4053_686_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) ec4053_686_1_47

@[reducible] noncomputable def ec4053_686_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_686_1_52

@[reducible] noncomputable def ec4053_686_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec4053_686_1_68

@[reducible] noncomputable def ec4053_686_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec4053_686_1_57

@[reducible] noncomputable def ec4053_686_1_104 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec4053_686_1_42

@[reducible] noncomputable def ec4053_686_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec4053_686_1_65

@[reducible] noncomputable def ec4053_686_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_42

@[reducible] noncomputable def ec4053_686_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec4053_686_1_99

@[reducible] noncomputable def ec4053_686_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec4053_686_1_101

@[reducible] noncomputable def ec4053_686_1_147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec4053_686_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_95

@[reducible] noncomputable def ec4053_686_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106

@[reducible] noncomputable def ec4053_686_1_168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) a

@[reducible] noncomputable def ec4053_686_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2023152))

@[reducible] noncomputable def ec4053_686_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec4053_686_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17768))

@[reducible] noncomputable def ec4053_686_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213700) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213700))

@[reducible] noncomputable def ec4053_686_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec4053_686_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec4053_686_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_160

@[reducible] noncomputable def ec4053_686_1_186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec4053_686_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8884))

@[reducible] noncomputable def ec4053_686_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_104 (ec4053_686_1_34 g)

@[reducible] noncomputable def ec4053_686_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec4053_686_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec4053_686_1_202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Nat.ceil.{0} Real Real.semiring Real.partialOrder ec4053_686_1_44 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec4053_686_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec4053_686_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 565444736))

@[reducible] noncomputable def ec4053_686_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_172 T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec4053_686_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_185

@[reducible] noncomputable def ec4053_686_1_252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec4053_686_1_16 (ec4053_686_1_168 g T a)

@[reducible] noncomputable def ec4053_686_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_86 (ec4053_686_1_8 g) (ec4053_686_1_36 T)

@[reducible] noncomputable def ec4053_686_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_216 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec4053_686_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_229

@[reducible] noncomputable def ec4053_686_1_265 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_225 g T)

@[reducible] noncomputable def ec4053_686_1_266 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_147 g ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_93 (ec4053_686_1_7 g T) ec4053_686_1_63

@[reducible] noncomputable def ec4053_686_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_256

@[reducible] noncomputable def ec4053_686_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_276

@[reducible] noncomputable def ec4053_686_1_282 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_254 g ec4053_686_1_64

@[reducible] noncomputable def ec4053_686_1_285 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_254 g ec4053_686_1_55

@[reducible] noncomputable def ec4053_686_1_287 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_216 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec4053_686_1_59

@[reducible] noncomputable def ec4053_686_1_288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec4053_686_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec4053_686_1_2 ec4053_686_1_28 ec4053_686_1_194

@[reducible] noncomputable def ec4053_686_1_289 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_56 (ec4053_686_1_39 g) ec4053_686_1_180

@[reducible] noncomputable def ec4053_686_1_290 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) ec4053_686_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) ec4053_686_1_9 (ec4053_686_1_39 g) ec4053_686_1_175

@[reducible] noncomputable def ec4053_686_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec4053_686_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec4053_686_1_23 ec4053_686_1_31 ec4053_686_1_198

@[reducible] noncomputable def ec4053_686_1_292 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_86 (ec4053_686_1_225 g T)

@[reducible] noncomputable def ec4053_686_1_293 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_216 (ec4053_686_1_25 g) ec4053_686_1_43

@[reducible] noncomputable def ec4053_686_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_281

@[reducible] noncomputable def ec4053_686_1_298 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_285 g)

@[reducible] noncomputable def ec4053_686_1_299 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_282 g)

@[reducible] noncomputable def ec4053_686_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_287 g)

@[reducible] noncomputable def ec4053_686_1_303 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_173 (ec4053_686_1_202 g)

@[reducible] noncomputable def ec4053_686_1_304 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_293 g)

@[reducible] noncomputable def ec4053_686_1_306 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec4053_686_1_0) :=
  fun (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) ec4053_686_1_0 (ec4053_686_1_73 T) ec4053_686_1_187

@[reducible] noncomputable def ec4053_686_1_307 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec4053_686_1_93 (ec4053_686_1_168 g T a) ec4053_686_1_63

@[reducible] noncomputable def ec4053_686_1_310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec4053_686_1_299 g)

@[reducible] noncomputable def ec4053_686_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_295

@[reducible] noncomputable def ec4053_686_1_312 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Inv.inv.{0} Real Real.instInv (ec4053_686_1_293 g)

@[reducible] noncomputable def ec4053_686_1_313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_147 g (ec4053_686_1_253 g T)

@[reducible] noncomputable def ec4053_686_1_316 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_312 g)

@[reducible] noncomputable def ec4053_686_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_311

@[reducible] noncomputable def ec4053_686_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_173 (ec4053_686_1_268 g T)

@[reducible] noncomputable def ec4053_686_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_172 T (ec4053_686_1_266 g)

@[reducible] noncomputable def ec4053_686_1_328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_321

@[reducible] noncomputable def ec4053_686_1_335 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_299 g) (ec4053_686_1_73 T)

@[reducible] noncomputable def ec4053_686_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_328

@[reducible] noncomputable def ec4053_686_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_277 (ec4053_686_1_145 (ec4053_686_1_7 g T))

@[reducible] noncomputable def ec4053_686_1_343 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_86 (ec4053_686_1_282 g) (ec4053_686_1_36 T)

@[reducible] noncomputable def ec4053_686_1_350 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_193 g (ec4053_686_1_289 g)

@[reducible] noncomputable def ec4053_686_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_343 g T)

@[reducible] noncomputable def ec4053_686_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec4053_686_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec4053_686_1_57 ec4053_686_1_29 ec4053_686_1_291

@[reducible] noncomputable def ec4053_686_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec4053_686_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec4053_686_1_58 ec4053_686_1_30 ec4053_686_1_288

@[reducible] noncomputable def ec4053_686_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_338

@[reducible] noncomputable def ec4053_686_1_356 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec4053_686_1_145 (ec4053_686_1_307 g T a)

@[reducible] noncomputable def ec4053_686_1_357 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_343 g T)

@[reducible] noncomputable def ec4053_686_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_355

@[reducible] noncomputable def ec4053_686_1_361 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec4053_686_1_202 g) (ec4053_686_1_268 g T)

@[reducible] noncomputable def ec4053_686_1_363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec4053_686_1_357 g T)

@[reducible] noncomputable def ec4053_686_1_364 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_172 T (ec4053_686_1_312 g)

@[reducible] noncomputable def ec4053_686_1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_359

@[reducible] noncomputable def ec4053_686_1_370 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_86 ec4053_686_1_81 (ec4053_686_1_312 g)

@[reducible] noncomputable def ec4053_686_1_371 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_38 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec4053_686_1_19)))) (ec4053_686_1_303 g)

@[reducible] noncomputable def ec4053_686_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_351 g T ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_374 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec4053_686_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec4053_686_1_13 ec4053_686_1_301 ec4053_686_1_184

@[reducible] noncomputable def ec4053_686_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_368

@[reducible] noncomputable def ec4053_686_1_376 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec4053_686_1_277 (ec4053_686_1_145 (ec4053_686_1_168 g T a))

@[reducible] noncomputable def ec4053_686_1_378 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_10) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_10 (ec4053_686_1_304 g) ec4053_686_1_170

@[reducible] noncomputable def ec4053_686_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_375

@[reducible] noncomputable def ec4053_686_1_386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_161 (ec4053_686_1_350 g)

@[reducible] noncomputable def ec4053_686_1_389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354

@[reducible] noncomputable def ec4053_686_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_382

@[reducible] noncomputable def ec4053_686_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_339 g T ec4053_686_1_217

@[reducible] noncomputable def ec4053_686_1_403 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_145 (ec4053_686_1_361 g T)

@[reducible] noncomputable def ec4053_686_1_405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_87 (ec4053_686_1_343 g T) ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_406 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_292 g T (ec4053_686_1_312 g)

@[reducible] noncomputable def ec4053_686_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_399

@[reducible] noncomputable def ec4053_686_1_408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec4053_686_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec4053_686_1_101 ec4053_686_1_28 ec4053_686_1_352

@[reducible] noncomputable def ec4053_686_1_409 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_406 g T)

@[reducible] noncomputable def ec4053_686_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_407

@[reducible] noncomputable def ec4053_686_1_411 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_405 g T)

@[reducible] noncomputable def ec4053_686_1_413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4053_686_1_18) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4053_686_1_18 (ec4053_686_1_343 g T) ec4053_686_1_186

@[reducible] noncomputable def ec4053_686_1_414 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_86 (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec4053_686_1_81 (ec4053_686_1_293 g)) (ec4053_686_1_36 T)

@[reducible] noncomputable def ec4053_686_1_415 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_686_1_6) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec4053_686_1_6 (ec4053_686_1_343 g T) ec4053_686_1_171

@[reducible] noncomputable def ec4053_686_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) ec4053_686_1_1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) ec4053_686_1_1 (ec4053_686_1_343 g T) ec4053_686_1_205

@[reducible] noncomputable def ec4053_686_1_418 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213700) ec4053_686_1_4) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213700) ec4053_686_1_4 (ec4053_686_1_343 g T) ec4053_686_1_177

@[reducible] noncomputable def ec4053_686_1_423 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) ec4053_686_1_66) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) ec4053_686_1_66 (ec4053_686_1_299 g) (ec4053_686_1_290 g)

@[reducible] noncomputable def ec4053_686_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec4053_686_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec4053_686_1_65 ec4053_686_1_30 ec4053_686_1_374

@[reducible] noncomputable def ec4053_686_1_426 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_86 (ec4053_686_1_370 g) ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_429 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec4053_686_1_376 g T a ec4053_686_1_217

@[reducible] noncomputable def ec4053_686_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_48 (ec4053_686_1_50 g) (ec4053_686_1_378 g)

@[reducible] noncomputable def ec4053_686_1_436 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4053_686_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec4053_686_1_3 ec4053_686_1_369 ec4053_686_1_203

@[reducible] noncomputable def ec4053_686_1_442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T)

@[reducible] noncomputable def ec4053_686_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_11) :=
  ec4053_686_1_56 ec4053_686_1_379 ec4053_686_1_180

@[reducible] noncomputable def ec4053_686_1_449 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408

@[reducible] noncomputable def ec4053_686_1_454 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_147 g (ec4053_686_1_414 g T)

@[reducible] noncomputable def ec4053_686_1_465 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_454 g T)

@[reducible] noncomputable def ec4053_686_1_470 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g)

@[reducible] noncomputable def ec4053_686_1_473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424

@[reducible] noncomputable def ec4053_686_1_482 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_147 g (ec4053_686_1_426 g)

@[reducible] noncomputable def ec4053_686_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436

@[reducible] noncomputable def ec4053_686_1_491 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_172 T (ec4053_686_1_426 g)

@[reducible] noncomputable def ec4053_686_1_493 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec4053_686_1_68) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) ec4053_686_1_68 (ec4053_686_1_357 g T) (ec4053_686_1_306 T)

@[reducible] noncomputable def ec4053_686_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_42) :=
  ec4053_686_1_104 ec4053_686_1_31 ec4053_686_1_446

@[reducible] noncomputable def ec4053_686_1_499 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec4053_686_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_193 g ec4053_686_1_446

@[reducible] noncomputable def ec4053_686_1_505 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_172 T (ec4053_686_1_482 g)

@[reducible] noncomputable def ec4053_686_1_520 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec4053_686_1_161 ec4053_686_1_498

@[reducible] noncomputable def ec4053_686_1_523 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_161 (ec4053_686_1_499 g)

@[reducible] noncomputable def ec4053_686_1_535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_371 g (ec4053_686_1_401 g T)

@[reducible] noncomputable def ec4053_686_1_540 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_95) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_95 ec4053_686_1_301 (ec4053_686_1_432 g)

@[reducible] noncomputable def ec4053_686_1_546 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) ec4053_686_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) ec4053_686_1_47 (ec4053_686_1_357 g T) (ec4053_686_1_417 g T)

@[reducible] noncomputable def ec4053_686_1_553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec4053_686_1_99) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) ec4053_686_1_99 (ec4053_686_1_299 g) (ec4053_686_1_493 g T)

@[reducible] noncomputable def ec4053_686_1_554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T)

@[reducible] noncomputable def ec4053_686_1_562 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_686_1_52) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec4053_686_1_52 (ec4053_686_1_405 g T) (ec4053_686_1_415 g T)

@[reducible] noncomputable def ec4053_686_1_563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4053_686_1_54) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4053_686_1_54 (ec4053_686_1_405 g T) (ec4053_686_1_413 g T)

@[reducible] noncomputable def ec4053_686_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T)

@[reducible] noncomputable def ec4053_686_1_583 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T)

@[reducible] noncomputable def ec4053_686_1_585 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T)

@[reducible] noncomputable def ec4053_686_1_606 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_160) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_160 (ec4053_686_1_409 g T) (ec4053_686_1_540 g)

@[reducible] noncomputable def ec4053_686_1_629 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_185) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_185 (ec4053_686_1_265 g T) (ec4053_686_1_606 g T)

@[reducible] noncomputable def ec4053_686_1_647 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_229) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_229 ec4053_686_1_379 (ec4053_686_1_629 g T)

@[reducible] noncomputable def ec4053_686_1_660 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_256) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_256 (ec4053_686_1_411 g T) (ec4053_686_1_647 g T)

@[reducible] noncomputable def ec4053_686_1_663 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_276) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_276 ec4053_686_1_31 (ec4053_686_1_660 g T)

@[reducible] noncomputable def ec4053_686_1_669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_281) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_281 ec4053_686_1_29 (ec4053_686_1_663 g T)

@[reducible] noncomputable def ec4053_686_1_673 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_295) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_295 ec4053_686_1_28 (ec4053_686_1_669 g T)

@[reducible] noncomputable def ec4053_686_1_678 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_311) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_311 ec4053_686_1_30 (ec4053_686_1_673 g T)

@[reducible] noncomputable def ec4053_686_1_680 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_321) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_321 (ec4053_686_1_300 g) (ec4053_686_1_678 g T)

@[reducible] noncomputable def ec4053_686_1_686 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_328) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_328 (ec4053_686_1_34 g) (ec4053_686_1_680 g T)

@[reducible] noncomputable def ec4053_686_1_690 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_338) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_338 (ec4053_686_1_298 g) (ec4053_686_1_686 g T)

@[reducible] noncomputable def ec4053_686_1_691 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_355 (ec4053_686_1_39 g) (ec4053_686_1_690 g T)

@[reducible] noncomputable def ec4053_686_1_695 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_359) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_359 (ec4053_686_1_465 g T) (ec4053_686_1_691 g T)

@[reducible] noncomputable def ec4053_686_1_697 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_368) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_368 (ec4053_686_1_33 g) (ec4053_686_1_695 g T)

@[reducible] noncomputable def ec4053_686_1_698 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_375) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_375 (ec4053_686_1_73 T) (ec4053_686_1_697 g T)

@[reducible] noncomputable def ec4053_686_1_700 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_382) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_382 (ec4053_686_1_357 g T) (ec4053_686_1_698 g T)

@[reducible] noncomputable def ec4053_686_1_702 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_399) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_399 (ec4053_686_1_299 g) (ec4053_686_1_700 g T)

@[reducible] noncomputable def ec4053_686_1_703 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) ec4053_686_1_407) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) ec4053_686_1_407 (ec4053_686_1_316 g) (ec4053_686_1_702 g T)

@[reducible] noncomputable def ec4053_686_1_705 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)

@[reducible] noncomputable def ec4053_686_1_955 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_405 g T

@[reducible] noncomputable def ec4053_686_1_956 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_364 g T

@[reducible] noncomputable def ec4053_686_1_957 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_491 g T

@[reducible] noncomputable def ec4053_686_1_958 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_454 g T

@[reducible] noncomputable def ec4053_686_1_959 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_414 g T

@[reducible] noncomputable def ec4053_1551_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_2 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → {d : Nat} → Finite.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → Fintype.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)

@[reducible] noncomputable def ec4053_1551_1_5 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec4053_1551_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_23 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec4053_1551_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) ec4053_1551_1_0

theorem ec4053_1551_1_65 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Finite.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)

@[reducible] noncomputable def ec4053_1551_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) ec4053_1551_1_21

@[reducible] noncomputable def ec4053_1551_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4053_1551_1_16

@[reducible] noncomputable def ec4053_1551_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) ec4053_1551_1_7

@[reducible] noncomputable def ec4053_1551_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_47

@[reducible] noncomputable def ec4053_1551_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec4053_1551_1_31

@[reducible] noncomputable def ec4053_1551_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)

@[reducible] noncomputable def ec4053_1551_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec4053_1551_1_34

@[reducible] noncomputable def ec4053_1551_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec4053_1551_1_17

@[reducible] noncomputable def ec4053_1551_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) ec4053_1551_1_14

@[reducible] noncomputable def ec4053_1551_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4053_1551_1_12

@[reducible] noncomputable def ec4053_1551_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec4053_1551_1_45

@[reducible] noncomputable def ec4053_1551_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec4053_1551_1_38

@[reducible] noncomputable def ec4053_1551_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) ec4053_1551_1_22

@[reducible] noncomputable def ec4053_1551_1_91 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec4053_1551_1_6 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4053_1551_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec4053_1551_1_6

@[reducible] noncomputable def ec4053_1551_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec4053_1551_1_48

@[reducible] noncomputable def ec4053_1551_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4053_1551_1_6

@[reducible] noncomputable def ec4053_1551_1_96 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4053_1551_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_1551_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec4053_1551_1_11

@[reducible] noncomputable def ec4053_1551_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec4053_1551_1_39

@[reducible] noncomputable def ec4053_1551_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_1551_1_11

@[reducible] noncomputable def ec4053_1551_1_102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4053_1551_1_58 g)

@[reducible] noncomputable def ec4053_1551_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g)

@[reducible] noncomputable def ec4053_1551_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_35 (ec4053_1551_1_5 g)

@[reducible] noncomputable def ec4053_1551_1_121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec4053_1551_1_58 g)

@[reducible] noncomputable def ec4053_1551_1_124 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4053_1551_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_1551_1_98) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec4053_1551_1_98

@[reducible] noncomputable def ec4053_1551_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) ec4053_1551_1_66

@[reducible] noncomputable def ec4053_1551_1_128 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) ec4053_1551_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) ec4053_1551_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) ec4053_1551_1_66

@[reducible] noncomputable def ec4053_1551_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) ec4053_1551_1_90

@[reducible] noncomputable def ec4053_1551_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_71

@[reducible] noncomputable def ec4053_1551_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec4053_1551_1_97

@[reducible] noncomputable def ec4053_1551_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4053_1551_1_67

@[reducible] noncomputable def ec4053_1551_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) ec4053_1551_1_85

@[reducible] noncomputable def ec4053_1551_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec4053_1551_1_72

@[reducible] noncomputable def ec4053_1551_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec4053_1551_1_88

@[reducible] noncomputable def ec4053_1551_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec4053_1551_1_82

@[reducible] noncomputable def ec4053_1551_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) ec4053_1551_1_69

@[reducible] noncomputable def ec4053_1551_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) ec4053_1551_1_62

@[reducible] noncomputable def ec4053_1551_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec4053_1551_1_81

@[reducible] noncomputable def ec4053_1551_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec4053_1551_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_1551_1_95

@[reducible] noncomputable def ec4053_1551_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4053_1551_1_86

@[reducible] noncomputable def ec4053_1551_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_1551_1_98

@[reducible] noncomputable def ec4053_1551_1_167 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4053_1551_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4053_1551_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec4053_1551_1_67

@[reducible] noncomputable def ec4053_1551_1_169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_35 (ec4053_1551_1_78 g)

@[reducible] noncomputable def ec4053_1551_1_179 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_115 g)

@[reducible] noncomputable def ec4053_1551_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) ec4053_1551_1_142

@[reducible] noncomputable def ec4053_1551_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4053_1551_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132

@[reducible] noncomputable def ec4053_1551_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) ec4053_1551_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127

@[reducible] noncomputable def ec4053_1551_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_130

@[reducible] noncomputable def ec4053_1551_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4053_1551_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164

@[reducible] noncomputable def ec4053_1551_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4053_1551_1_159

@[reducible] noncomputable def ec4053_1551_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec4053_1551_1_131

@[reducible] noncomputable def ec4053_1551_1_276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec4053_1551_1_179 g)

@[reducible] noncomputable def ec4053_1551_1_280 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_169 g)

@[reducible] noncomputable def ec4053_1551_1_287 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec4053_1551_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 587012))

@[reducible] noncomputable def ec4053_1551_1_290 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_118

@[reducible] noncomputable def ec4053_1551_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec4053_1551_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_250

@[reducible] noncomputable def ec4053_1551_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec4053_1551_1_23 ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec4053_1551_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec4053_1551_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec4053_1551_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec4053_1551_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449424) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2449424))

@[reducible] noncomputable def ec4053_1551_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38453641472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38453641472) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38453641472))

@[reducible] noncomputable def ec4053_1551_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec4053_1551_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec4053_1551_1_329 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec4053_1551_1_334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59638170120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59638170120) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59638170120))

@[reducible] noncomputable def ec4053_1551_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))

@[reducible] noncomputable def ec4053_1551_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13316954889132))

@[reducible] noncomputable def ec4053_1551_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160))

@[reducible] noncomputable def ec4053_1551_1_344 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Nat.ceil.{0} Real Real.semiring Real.partialOrder ec4053_1551_1_73 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec4053_1551_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5963817080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5963817080) (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5963817080))

@[reducible] noncomputable def ec4053_1551_1_374 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_290 g)

@[reducible] noncomputable def ec4053_1551_1_389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_155 (ec4053_1551_1_115 g)

@[reducible] noncomputable def ec4053_1551_1_401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_301

@[reducible] noncomputable def ec4053_1551_1_405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_35 (ec4053_1551_1_344 g)

@[reducible] noncomputable def ec4053_1551_1_406 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_37 (ec4053_1551_1_344 g)

@[reducible] noncomputable def ec4053_1551_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_401

@[reducible] noncomputable def ec4053_1551_1_434 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_163 (ec4053_1551_1_78 g) ec4053_1551_1_94

@[reducible] noncomputable def ec4053_1551_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_407

@[reducible] noncomputable def ec4053_1551_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec4053_1551_1_31) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) ec4053_1551_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_337

@[reducible] noncomputable def ec4053_1551_1_442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_359 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_76

@[reducible] noncomputable def ec4053_1551_1_445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_436

@[reducible] noncomputable def ec4053_1551_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4053_1551_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec4053_1551_1_12 ec4053_1551_1_60 ec4053_1551_1_292

@[reducible] noncomputable def ec4053_1551_1_449 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec4053_1551_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec4053_1551_1_34 ec4053_1551_1_52 ec4053_1551_1_311

@[reducible] noncomputable def ec4053_1551_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_445

@[reducible] noncomputable def ec4053_1551_1_456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_442 g)

@[reducible] noncomputable def ec4053_1551_1_457 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_295 (ec4053_1551_1_344 g)

@[reducible] noncomputable def ec4053_1551_1_461 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.log (ec4053_1551_1_457 g)

@[reducible] noncomputable def ec4053_1551_1_464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_452

@[reducible] noncomputable def ec4053_1551_1_466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec4053_1551_1_456 g)

@[reducible] noncomputable def ec4053_1551_1_469 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) ec4053_1551_1_21) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) ec4053_1551_1_21 (ec4053_1551_1_179 g) ec4053_1551_1_289

@[reducible] noncomputable def ec4053_1551_1_470 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_457 g)

@[reducible] noncomputable def ec4053_1551_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_464

@[reducible] noncomputable def ec4053_1551_1_485 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_470 g)

@[reducible] noncomputable def ec4053_1551_1_486 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec4053_1551_1_23 ec4053_1551_1_453 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec4053_1551_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_480

@[reducible] noncomputable def ec4053_1551_1_490 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4053_1551_1_6) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_91 (ec4053_1551_1_290 g) ec4053_1551_1_326

@[reducible] noncomputable def ec4053_1551_1_496 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_1551_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_96 (ec4053_1551_1_290 g) ec4053_1551_1_308

@[reducible] noncomputable def ec4053_1551_1_506 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_357 (ec4053_1551_1_344 g) (ec4053_1551_1_78 g)

@[reducible] noncomputable def ec4053_1551_1_509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_489

@[reducible] noncomputable def ec4053_1551_1_525 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4053_1551_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec4053_1551_1_86 ec4053_1551_1_51 ec4053_1551_1_447

@[reducible] noncomputable def ec4053_1551_1_526 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec4053_1551_1_81) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec4053_1551_1_81 ec4053_1551_1_59 ec4053_1551_1_449

@[reducible] noncomputable def ec4053_1551_1_530 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_509

@[reducible] noncomputable def ec4053_1551_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_530

@[reducible] noncomputable def ec4053_1551_1_538 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_156 (ec4053_1551_1_490 g)

@[reducible] noncomputable def ec4053_1551_1_556 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec4053_1551_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec4053_1551_1_17 ec4053_1551_1_453 ec4053_1551_1_287

@[reducible] noncomputable def ec4053_1551_1_557 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec4053_1551_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec4053_1551_1_48 ec4053_1551_1_453 ec4053_1551_1_312

@[reducible] noncomputable def ec4053_1551_1_558 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec4053_1551_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec4053_1551_1_38 ec4053_1551_1_453 ec4053_1551_1_318

@[reducible] noncomputable def ec4053_1551_1_559 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59638170120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) ec4053_1551_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59638170120) ec4053_1551_1_22 ec4053_1551_1_453 ec4053_1551_1_334

@[reducible] noncomputable def ec4053_1551_1_562 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_47 ec4053_1551_1_453 ec4053_1551_1_341

@[reducible] noncomputable def ec4053_1551_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5963817080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) ec4053_1551_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5963817080) ec4053_1551_1_0 ec4053_1551_1_453 ec4053_1551_1_346

@[reducible] noncomputable def ec4053_1551_1_566 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec4053_1551_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec4053_1551_1_39 ec4053_1551_1_453 ec4053_1551_1_343

@[reducible] noncomputable def ec4053_1551_1_567 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_217 (ec4053_1551_1_506 g)

@[reducible] noncomputable def ec4053_1551_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) ec4053_1551_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449424) ec4053_1551_1_14 (ec4053_1551_1_456 g) ec4053_1551_1_319

@[reducible] noncomputable def ec4053_1551_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_165 ec4053_1551_1_3 (ec4053_1551_1_506 g)

@[reducible] noncomputable def ec4053_1551_1_570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_135 (ec4053_1551_1_169 g) (ec4053_1551_1_461 g)

@[reducible] noncomputable def ec4053_1551_1_574 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec4053_1551_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) ec4053_1551_1_72 (ec4053_1551_1_405 g) (ec4053_1551_1_440 g)

@[reducible] noncomputable def ec4053_1551_1_579 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_295 (ec4053_1551_1_506 g)

@[reducible] noncomputable def ec4053_1551_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526

@[reducible] noncomputable def ec4053_1551_1_587 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_165 ec4053_1551_1_64 (ec4053_1551_1_506 g)

@[reducible] noncomputable def ec4053_1551_1_588 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec4053_1551_1_570 g)

@[reducible] noncomputable def ec4053_1551_1_590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_570 g)

@[reducible] noncomputable def ec4053_1551_1_596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_57 (ec4053_1551_1_46 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real Real.semiring)))) (ec4053_1551_1_457 g) (ec4053_1551_1_78 g)

@[reducible] noncomputable def ec4053_1551_1_602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec4053_1551_1_159) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec4053_1551_1_159 ec4053_1551_1_52 ec4053_1551_1_525

@[reducible] noncomputable def ec4053_1551_1_604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4053_1551_1_92 ec4053_1551_1_557

@[reducible] noncomputable def ec4053_1551_1_605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_152 (ec4053_1551_1_37 ec4053_1551_1_3) (ec4053_1551_1_37 (ec4053_1551_1_506 g))

@[reducible] noncomputable def ec4053_1551_1_614 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_165 (ec4053_1551_1_569 g)

@[reducible] noncomputable def ec4053_1551_1_622 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec4053_1551_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec4053_1551_1_88 ec4053_1551_1_59 ec4053_1551_1_558

@[reducible] noncomputable def ec4053_1551_1_624 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec4053_1551_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec4053_1551_1_82 ec4053_1551_1_51 ec4053_1551_1_556

@[reducible] noncomputable def ec4053_1551_1_625 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) ec4053_1551_1_85) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449424) ec4053_1551_1_85 (ec4053_1551_1_58 g) (ec4053_1551_1_568 g)

@[reducible] noncomputable def ec4053_1551_1_626 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g)

@[reducible] noncomputable def ec4053_1551_1_629 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_295 (ec4053_1551_1_569 g)

@[reducible] noncomputable def ec4053_1551_1_638 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.log (ec4053_1551_1_629 g)

@[reducible] noncomputable def ec4053_1551_1_644 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4053_1551_1_6) :=
  ec4053_1551_1_91 ec4053_1551_1_552 ec4053_1551_1_326

@[reducible] noncomputable def ec4053_1551_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) ec4053_1551_1_66) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_128 (ec4053_1551_1_456 g) (ec4053_1551_1_469 g)

@[reducible] noncomputable def ec4053_1551_1_649 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec4053_1551_1_45) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec4053_1551_1_45 (ec4053_1551_1_570 g) ec4053_1551_1_329

@[reducible] noncomputable def ec4053_1551_1_653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4053_1551_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec4053_1551_1_16 ec4053_1551_1_571 ec4053_1551_1_324

@[reducible] noncomputable def ec4053_1551_1_656 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602

@[reducible] noncomputable def ec4053_1551_1_661 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_1551_1_98) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_124 (ec4053_1551_1_457 g) (ec4053_1551_1_496 g)

@[reducible] noncomputable def ec4053_1551_1_670 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g)

@[reducible] noncomputable def ec4053_1551_1_671 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622

@[reducible] noncomputable def ec4053_1551_1_679 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624

@[reducible] noncomputable def ec4053_1551_1_698 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec4053_1551_1_156 ec4053_1551_1_644

@[reducible] noncomputable def ec4053_1551_1_700 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4053_1551_1_453 (ec4053_1551_1_570 g)

@[reducible] noncomputable def ec4053_1551_1_701 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_242 (ec4053_1551_1_646 g)

@[reducible] noncomputable def ec4053_1551_1_711 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g)

@[reducible] noncomputable def ec4053_1551_1_720 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4053_1551_1_67) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_167 (ec4053_1551_1_58 g) ec4053_1551_1_653

@[reducible] noncomputable def ec4053_1551_1_721 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec4053_1551_1_67) :=
  ec4053_1551_1_167 ec4053_1551_1_60 ec4053_1551_1_653

@[reducible] noncomputable def ec4053_1551_1_723 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_251 (ec4053_1551_1_661 g)

@[reducible] noncomputable def ec4053_1551_1_725 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_71) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_71 (ec4053_1551_1_456 g) ec4053_1551_1_562

@[reducible] noncomputable def ec4053_1551_1_731 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_531 (ec4053_1551_1_579 g)

@[reducible] noncomputable def ec4053_1551_1_734 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_550 (ec4053_1551_1_570 g)

@[reducible] noncomputable def ec4053_1551_1_739 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_229 (ec4053_1551_1_720 g)

@[reducible] noncomputable def ec4053_1551_1_744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec4053_1551_1_229 ec4053_1551_1_721

@[reducible] noncomputable def ec4053_1551_1_749 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_734 g)

@[reducible] noncomputable def ec4053_1551_1_751 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec4053_1551_1_749 g)

@[reducible] noncomputable def ec4053_1551_1_752 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_550 (Real.log (ec4053_1551_1_596 g))

@[reducible] noncomputable def ec4053_1551_1_754 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_130) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_130 (ec4053_1551_1_58 g) (ec4053_1551_1_725 g)

@[reducible] noncomputable def ec4053_1551_1_758 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59638170120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59638170120) ec4053_1551_1_90) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59638170120) ec4053_1551_1_90 (ec4053_1551_1_570 g) ec4053_1551_1_559

@[reducible] noncomputable def ec4053_1551_1_765 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38453641472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) ec4053_1551_1_7) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38453641472) ec4053_1551_1_7 (ec4053_1551_1_749 g) ec4053_1551_1_323

@[reducible] noncomputable def ec4053_1551_1_768 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g)

@[reducible] noncomputable def ec4053_1551_1_788 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_1551_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_96 (ec4053_1551_1_734 g) ec4053_1551_1_486

@[reducible] noncomputable def ec4053_1551_1_789 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) ec4053_1551_1_66) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_128 (ec4053_1551_1_749 g) (ec4053_1551_1_469 g)

@[reducible] noncomputable def ec4053_1551_1_796 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_250) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_250 (ec4053_1551_1_470 g) (ec4053_1551_1_754 g)

@[reducible] noncomputable def ec4053_1551_1_802 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_242 (ec4053_1551_1_789 g)

@[reducible] noncomputable def ec4053_1551_1_806 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5963817080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) ec4053_1551_1_62) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5963817080) ec4053_1551_1_62 (ec4053_1551_1_734 g) ec4053_1551_1_565

@[reducible] noncomputable def ec4053_1551_1_807 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec4053_1551_1_97) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec4053_1551_1_97 (ec4053_1551_1_734 g) ec4053_1551_1_566

@[reducible] noncomputable def ec4053_1551_1_824 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4053_1551_1_98) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_124 (ec4053_1551_1_570 g) (ec4053_1551_1_788 g)

@[reducible] noncomputable def ec4053_1551_1_826 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_251 (ec4053_1551_1_824 g)

@[reducible] noncomputable def ec4053_1551_1_834 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5963817080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5963817080) ec4053_1551_1_142) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5963817080) ec4053_1551_1_142 (ec4053_1551_1_570 g) (ec4053_1551_1_806 g)

@[reducible] noncomputable def ec4053_1551_1_835 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec4053_1551_1_131) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec4053_1551_1_131 (ec4053_1551_1_570 g) (ec4053_1551_1_807 g)

@[reducible] noncomputable def ec4053_1551_1_836 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_301) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_301 (ec4053_1551_1_590 g) (ec4053_1551_1_796 g)

@[reducible] noncomputable def ec4053_1551_1_840 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38453641472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38453641472) ec4053_1551_1_69) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38453641472) ec4053_1551_1_69 (ec4053_1551_1_734 g) (ec4053_1551_1_765 g)

@[reducible] noncomputable def ec4053_1551_1_850 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g)

@[reducible] noncomputable def ec4053_1551_1_851 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g)

@[reducible] noncomputable def ec4053_1551_1_863 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g)

@[reducible] noncomputable def ec4053_1551_1_873 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_401) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_401 (ec4053_1551_1_280 g) (ec4053_1551_1_836 g)

@[reducible] noncomputable def ec4053_1551_1_883 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_407) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_407 (ec4053_1551_1_485 g) (ec4053_1551_1_873 g)

@[reducible] noncomputable def ec4053_1551_1_895 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_436) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_436 ec4053_1551_1_571 (ec4053_1551_1_883 g)

@[reducible] noncomputable def ec4053_1551_1_898 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_445) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_445 (ec4053_1551_1_179 g) (ec4053_1551_1_895 g)

@[reducible] noncomputable def ec4053_1551_1_907 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_452) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_452 (ec4053_1551_1_749 g) (ec4053_1551_1_898 g)

@[reducible] noncomputable def ec4053_1551_1_908 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_464) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_464 (ec4053_1551_1_374 g) (ec4053_1551_1_907 g)

@[reducible] noncomputable def ec4053_1551_1_912 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_480) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_480 ec4053_1551_1_60 (ec4053_1551_1_908 g)

@[reducible] noncomputable def ec4053_1551_1_916 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_489) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_489 ec4053_1551_1_51 (ec4053_1551_1_912 g)

@[reducible] noncomputable def ec4053_1551_1_919 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_509) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_509 ec4053_1551_1_52 (ec4053_1551_1_916 g)

@[reducible] noncomputable def ec4053_1551_1_920 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) ec4053_1551_1_530) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) ec4053_1551_1_530 ec4053_1551_1_59 (ec4053_1551_1_919 g)

@[reducible] noncomputable def ec4053_1551_1_924 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)

@[reducible] noncomputable def ec4053_1551_1_1108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T

@[reducible] noncomputable def ec4053_1551_1_1109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g T

@[reducible] noncomputable def ec4053_1551_1_1111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_357 T (ec4053_1551_1_434 g)

@[reducible] noncomputable def ec4053_1551_1_1112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_37 (ec4053_1551_1_1108 g T)

@[reducible] noncomputable def ec4053_1551_1_1113 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_37 (ec4053_1551_1_1109 g T)

@[reducible] noncomputable def ec4053_1551_1_1115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_357 T (ec4053_1551_1_78 g)

@[reducible] noncomputable def ec4053_1551_1_1117 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_163 (ec4053_1551_1_1109 g T) ec4053_1551_1_94

@[reducible] noncomputable def ec4053_1551_1_1118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_165 ec4053_1551_1_70 (ec4053_1551_1_1108 g T)

@[reducible] noncomputable def ec4053_1551_1_1119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_137 (ec4053_1551_1_1113 g T) ec4053_1551_1_184

@[reducible] noncomputable def ec4053_1551_1_1120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_37 (ec4053_1551_1_1118 g T)

@[reducible] noncomputable def ec4053_1551_1_1121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_152 ec4053_1551_1_191 (ec4053_1551_1_1112 g T)

@[reducible] noncomputable def ec4053_1551_1_1122 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_105 g T (ec4053_1551_1_1108 g T)

@[reducible] noncomputable def ec4053_1551_1_1124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_37 (ec4053_1551_1_1117 g T)

@[reducible] noncomputable def ec4053_1551_1_1125 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Fintype.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1109 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_1109 g T) (ec4053_1551_1_65 g)

@[reducible] noncomputable def ec4053_1551_1_1126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → List.{0} Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @List.cons.{0} Int (ec4053_1551_1_1113 g T) (@List.nil.{0} Int)

@[reducible] noncomputable def ec4053_1551_1_1127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_157 (ec4053_1551_1_1112 g T) (ec4053_1551_1_1113 g T)

@[reducible] noncomputable def ec4053_1551_1_1128 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1110 T (ec4053_1551_1_1120 g T)

@[reducible] noncomputable def ec4053_1551_1_1129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (ec4053_1551_1_1125 g T)

@[reducible] noncomputable def ec4053_1551_1_1130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_157 (ec4053_1551_1_1124 g T) (ec4053_1551_1_1116 T)

@[reducible] noncomputable def ec4053_1551_1_1131 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → (i : Bool) → Fintype.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1122 g T i)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_1122 g T i) (ec4053_1551_1_65 g)

@[reducible] noncomputable def ec4053_1551_1_1132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_295 (ec4053_1551_1_1129 g T)

@[reducible] noncomputable def ec4053_1551_1_1133 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Real.log (ec4053_1551_1_35 (ec4053_1551_1_1129 g T))

@[reducible] noncomputable def ec4053_1551_1_1134 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_614 g (ec4053_1551_1_1129 g T)

@[reducible] noncomputable def ec4053_1551_1_1135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_567 g (ec4053_1551_1_1129 g T)

@[reducible] noncomputable def ec4053_1551_1_1136 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Real.log (ec4053_1551_1_1132 g T)

@[reducible] noncomputable def ec4053_1551_1_1137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (_x : Bool) ↦ ec4053_1551_1_1135 g T

@[reducible] noncomputable def ec4053_1551_1_1138 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_233 (ec4053_1551_1_1134 g T)

@[reducible] noncomputable def ec4053_1551_1_1139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_348 (ec4053_1551_1_1135 g T)

@[reducible] noncomputable def ec4053_1551_1_1140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_166 (ec4053_1551_1_1137 g T)

@[reducible] noncomputable def ec4053_1551_1_1141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_355 ec4053_1551_1_3 (ec4053_1551_1_1135 g T)

@[reducible] noncomputable def ec4053_1551_1_1142 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_61 (@instHMul.{0} Nat (@MulOne.toMul.{0} Nat (@MulOneClass.toMulOne.{0} Nat (@Monoid.toMulOneClass.{0} Nat Nat.instMonoid)))) T (ec4053_1551_1_1115 g T)

@[reducible] noncomputable def ec4053_1551_1_1143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_425 (ec4053_1551_1_629 g) (ec4053_1551_1_1132 g T)

@[reducible] noncomputable def ec4053_1551_1_1144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_389 g (ec4053_1551_1_1133 g T)

@[reducible] noncomputable def ec4053_1551_1_1145 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Real.log (ec4053_1551_1_1138 g T)

@[reducible] noncomputable def ec4053_1551_1_1146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_155 (ec4053_1551_1_638 g) (ec4053_1551_1_1136 g T)

@[reducible] noncomputable def ec4053_1551_1_1147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_152 (ec4053_1551_1_37 (ec4053_1551_1_569 g)) (ec4053_1551_1_37 (ec4053_1551_1_1129 g T))

@[reducible] noncomputable def ec4053_1551_1_1148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_56 (ec4053_1551_1_24 (@NSMul.toSMul.{0} Nat (@AddMonoid.toNSMul.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) ec4053_1551_1_63 (ec4053_1551_1_1135 g T)

@[reducible] noncomputable def ec4053_1551_1_1149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (i : Bool) ↦ @Fintype.card.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1122 g T i)) (@ec4053_1551_1_2 g (ec4053_1551_1_1122 g T i) (ec4053_1551_1_65 g))

@[reducible] noncomputable def ec4053_1551_1_1150 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_166 (ec4053_1551_1_1149 g T)

@[reducible] noncomputable def ec4053_1551_1_1151 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Fintype.{0} (@Sigma.{0, 0} Bool fun (i : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1122 g T i)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1122 g T a)) (ec4053_1551_1_1131 g T) Bool.fintype

@[reducible] noncomputable def ec4053_1551_1_1152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (ec4053_1551_1_1151 g T)

@[reducible] noncomputable def ec4053_1551_1_1153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_37 (ec4053_1551_1_1152 g T)

@[reducible] noncomputable def ec4053_1551_1_1154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_295 (ec4053_1551_1_1152 g T)

@[reducible] noncomputable def ec4053_1551_1_1155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → List.{0} Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @List.cons.{0} Int (ec4053_1551_1_1147 g T) (@List.cons.{0} Int (ec4053_1551_1_1153 g T) (@List.cons.{0} Int (ec4053_1551_1_1112 g T) (ec4053_1551_1_1126 g T)))

@[reducible] noncomputable def ec4053_1551_1_1156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Lean.Omega.Coeffs :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.Coeffs.ofList (@List.cons.{0} Int (ec4053_1551_1_406 g) (@List.cons.{0} Int (ec4053_1551_1_605 g) (@List.cons.{0} Int (ec4053_1551_1_37 T) (ec4053_1551_1_1155 g T))))

@[reducible] noncomputable def ec4053_1551_1_1157 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval ec4053_1551_1_636 (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1158 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval ec4053_1551_1_181 (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval ec4053_1551_1_513 (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval ec4053_1551_1_209 (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval ec4053_1551_1_667 (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1162 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_157 (ec4053_1551_1_1159 g T)

@[reducible] noncomputable def ec4053_1551_1_1163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (ec4053_1551_1_554 ec4053_1551_1_639) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate ec4053_1551_1_64) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (ec4053_1551_1_554 ec4053_1551_1_209) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_152 (ec4053_1551_1_1158 g T)

@[reducible] noncomputable def ec4053_1551_1_1167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (ec4053_1551_1_126 ec4053_1551_1_681 ec4053_1551_1_516) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (ec4053_1551_1_150 ec4053_1551_1_667 ec4053_1551_1_209) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (ec4053_1551_1_126 ec4053_1551_1_636 ec4053_1551_1_667) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_157 (ec4053_1551_1_1164 g T)

@[reducible] noncomputable def ec4053_1551_1_1171 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mul ec4053_1551_1_181 ec4053_1551_1_636) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1172 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (ec4053_1551_1_150 ec4053_1551_1_513 ec4053_1551_1_209) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (ec4053_1551_1_1156 g T)

@[reducible] noncomputable def ec4053_1551_1_1181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1112 g T

@[reducible] noncomputable def ec4053_1551_1_1182 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1168 g T

@[reducible] noncomputable def ec4053_1551_1_1183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1175 g T

@[reducible] noncomputable def ec4053_1551_1_1184 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1119 g T

@[reducible] noncomputable def ec4053_1551_1_1186 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Lean.Omega.Coeffs :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1156 g T

@[reducible] noncomputable def ec4053_1551_1_1187 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1157 g T

@[reducible] noncomputable def ec4053_1551_1_1188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1167 g T

@[reducible] noncomputable def ec4053_1551_1_1189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1166 g T

@[reducible] noncomputable def ec4053_1551_1_1190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1164 g T

@[reducible] noncomputable def ec4053_1551_1_1191 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1172 g T

@[reducible] noncomputable def ec4053_1551_1_1192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1161 g T

@[reducible] noncomputable def ec4053_1551_1_1193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1165 g T

@[reducible] noncomputable def ec4053_1551_1_1194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1127 g T

@[reducible] noncomputable def ec4053_1551_1_1195 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1162 g T

@[reducible] noncomputable def ec4053_1551_1_1196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1121 g T

@[reducible] noncomputable def ec4053_1551_1_1197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1163 g T

@[reducible] noncomputable def ec4053_1551_1_1198 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1160 g T

@[reducible] noncomputable def ec4053_1551_1_1199 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1169 g T

@[reducible] noncomputable def ec4053_1551_1_1200 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1109 g T

@[reducible] noncomputable def ec4053_1551_1_1201 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1128 g T

@[reducible] noncomputable def ec4053_1551_1_1202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1108 g T

@[reducible] noncomputable def ec4053_1551_1_1203 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1130 g T

@[reducible] noncomputable def ec4053_1551_1_1205 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1170 g T

@[reducible] noncomputable def ec4053_1551_1_1206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1120 g T

@[reducible] noncomputable def ec4053_1551_1_1207 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1117 g T

@[reducible] noncomputable def ec4053_1551_1_1208 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1113 g T

@[reducible] noncomputable def ec4053_1551_1_1209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1124 g T

@[reducible] noncomputable def ec4053_1551_1_1211 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1158 g T

@[reducible] noncomputable def ec4053_1551_1_1212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1171 g T

@[reducible] noncomputable def ec4053_1551_1_1213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1174 g T

@[reducible] noncomputable def ec4053_1551_1_1228 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1152 g T

@[reducible] noncomputable def ec4053_1551_1_1232 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Nat) ↦ ec4053_1551_1_357 x (ec4053_1551_1_434 g)

@[reducible] noncomputable def ec4053_1551_1_1233 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Nat) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g x) (@ec4053_1551_1_2 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g x) (ec4053_1551_1_65 g))

@[reducible] noncomputable def ec4053_1551_1_1234 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Nat) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g x) (@Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) a)) (fun (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) i) (ec4053_1551_1_65 g)) Bool.fintype)

@[reducible] noncomputable def ec4053_1551_1_1237 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (@ec4053_1551_1_2 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g T) (ec4053_1551_1_65 g))

@[reducible] noncomputable def ec4053_1551_1_1238 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (@Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_105 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) a)) (fun (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_105 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) i) (ec4053_1551_1_65 g)) Bool.fintype)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


