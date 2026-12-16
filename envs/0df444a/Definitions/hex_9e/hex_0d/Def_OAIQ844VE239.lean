-- Prove2me | Definitions.hex_9e.hex_0d.Def_OAIQ844VE239
-- name    : OAIQ844VE239
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:56:00.335514+00:00
-- url     : https://prove2.me/theorems/9e0d2005-8b84-52c4-af32-a531bc4109ff
-- title:
--   Definitions bundle OAIQ844VE239 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 612 declarations of OpenAI's Lean: 557 definitions and 55 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_52`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1000`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1003`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1004`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1005`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1006`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1007`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1008`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1009`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1010`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1011`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1014`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1015`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1018`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1022`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1024`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1025`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1027`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1031`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1035`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1036`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1038`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1041`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1042` and 517 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE224`, `OAIQ844VE225` and `OAIQ844VE226` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE253`, `OAIQ844VE254` and `OAIQ844VE258`.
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
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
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
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8c.hex_6a.Def_OAIQ844VE224
import Definitions.hex_1f.hex_85.Def_OAIQ844VE225
import Definitions.hex_0c.hex_f0.Def_OAIQ844VE226

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

theorem ec26791_4298_1_98 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add ec26791_4298_1_63 ec26791_4298_1_65) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_82 g ec26791_4298_1_63 ec26791_4298_1_65 Bool.true Bool.false (ec26791_4298_1_82 g ec26791_4298_1_57 ec26791_4298_1_29 Bool.false Bool.true (ec26791_4298_1_81 g (ec26791_4298_1_48 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec26791_4298_1_34 ec26791_4298_1_36 (ec26791_4298_1_76 g ec26791_4298_1_9 (ec26791_4298_1_48 g) (ec26791_4298_1_62 g) (ec26791_4298_1_88 g)) (ec26791_4298_1_77 g ec26791_4298_1_11 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec26791_4298_1_67 g) (ec26791_4298_1_87 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_big g)) (ec26791_4298_1_83 g ec26791_4298_1_25 Bool.true (nat_lit 65535999989998951423) (ec26791_4298_1_84 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4298_1_6 (nat_lit 0) ec26791_4298_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_4298_1_74 g)) (ec26791_4298_1_94 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec26791_4298_1_95 g)

theorem ec26791_4298_1_99 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) ec26791_4298_1_85 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add ec26791_4298_1_70 ec26791_4298_1_85) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_82 g ec26791_4298_1_70 ec26791_4298_1_85 Bool.true Bool.true (ec26791_4298_1_98 g)

theorem ec26791_4298_1_100 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) (Nat.add ec26791_4298_1_70 ec26791_4298_1_85) (ec26791_4298_1_99 g (ec26791_4298_1_82 g ec26791_4298_1_66 ec26791_4298_1_72 Bool.true Bool.true (ec26791_4298_1_82 g ec26791_4298_1_55 ec26791_4298_1_54 Bool.true Bool.false (ec26791_4298_1_84 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4298_1_37 ec26791_4298_1_24 (ec26791_4298_1_76 g ec26791_4298_1_11 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec26791_4298_1_67 g) (ec26791_4298_1_87 g)) (ec26791_4298_1_77 g ec26791_4298_1_2 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4298_1_10 (ec26791_4298_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) h)) (ec26791_4298_1_83 g ec26791_4298_1_50 Bool.false (nat_lit 6553599998) (ec26791_4298_1_80 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_4298_1_6) ec26791_4298_1_45 ec26791_4298_1_26 ec26791_4298_1_32 (ec26791_4298_1_79 g ec26791_4298_1_6 ec26791_4298_1_19 (nat_lit 10000000000) (ec26791_4298_1_76 g (nat_lit 1) ec26791_4298_1_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 262144000012429324296)) (ec26791_4298_1_93 g))) (ec26791_4298_1_77 g ec26791_4298_1_7 ec26791_4298_1_45 (ec26791_4298_1_35 g) (ec26791_4298_1_89 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_4298_1_45 ec26791_4298_1_6 Bool.false (nat_lit 10000000000) (nat_lit 0) (ec26791_4298_1_21 ec26791_4298_1_5 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))) (ec26791_4298_1_97 g))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma K_H : g.K ≤ g.H := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec26791_4298_1_100 g))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

theorem ec56481_1645_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_285 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_82 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec56481_1645_1_285 g) (ec56481_1645_1_82 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.tower_big g) (ec56481_1645_1_287 g)

theorem ec56481_1645_1_955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_356 ec56481_1645_1_333) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_954 g (ec56481_1645_1_450 g)

theorem ec56481_1645_1_962 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_482) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_482 Bool.false (nat_lit 1638399) (ec56481_1645_1_955 g)

theorem ec56481_1645_1_988 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_357 ec56481_1645_1_348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_986 g ℓ (ec56481_1645_1_450 g)

theorem ec56481_1645_1_991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_485) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_485 Bool.false (nat_lit 1638399) (ec56481_1645_1_988 g ℓ)

theorem ec56481_1645_1_997 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_487 ec56481_1645_1_481) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_487 ec56481_1645_1_481 Bool.false Bool.false (ec56481_1645_1_991 g ℓ)

theorem ec56481_1645_1_1085 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_464 ec56481_1645_1_486) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_990 g (ec56481_1645_1_962 g)

theorem ec56481_1645_1_1115 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_573 ec56481_1645_1_571) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1086 g (ec56481_1645_1_1085 g)

theorem ec56481_1645_1_1116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_647 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_607 ec56481_1645_1_647) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_607 ec56481_1645_1_647 Bool.false Bool.true (ec56481_1645_1_1115 g)

theorem ec56481_1975_1_415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1975_1_319 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec56481_1975_1_319 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_big g) (ec56481_1975_1_322 g)

theorem ec56481_1975_1_416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1975_1_319 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_322 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_big g)

theorem ec56481_1975_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1975_1_245 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1975_1_266 g).1 (ec56481_1975_1_244 g).1 (ec56481_1975_1_416 g)

theorem ec56481_1975_1_561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_290 ec56481_1975_1_226) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_560 g (ec56481_1975_1_415 g)

theorem ec56481_1975_1_572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.mul (Nat.succ (nat_lit 49)) ec56481_1975_1_369) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_501 g ec56481_1975_1_369 Bool.false (nat_lit 49) (ec56481_1975_1_561 g)

theorem ec56481_1975_1_578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_284 ec56481_1975_1_240) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_577 g (ec56481_1975_1_415 g)

theorem ec56481_1975_1_579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) ec56481_1975_1_459 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_496 g) (Nat.add ec56481_1975_1_374 ec56481_1975_1_459) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_505 g ec56481_1975_1_374 ec56481_1975_1_459 Bool.false Bool.true (ec56481_1975_1_572 g)

theorem ec56481_1975_1_583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.mul (Nat.succ (nat_lit 65534)) ec56481_1975_1_368) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_517 g ec56481_1975_1_368 Bool.false (nat_lit 65534) (ec56481_1975_1_578 g)

theorem ec56481_1975_1_594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_455 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_376 ec56481_1975_1_455) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_376 ec56481_1975_1_455 Bool.false Bool.true (ec56481_1975_1_583 g)

theorem ec56481_1975_1_619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_224 ec56481_1975_1_373) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_618 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec56481_1975_1_294 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1975_1_294 g) (ec56481_1975_1_450 g)))

theorem ec56481_1975_1_624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_350 ec56481_1975_1_211) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_622 g ((ec56481_1975_1_266 g).2.2.2.2.2.2.2.2.2.2.1 (ec56481_1975_1_450 g))

theorem ec56481_1975_1_625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.mul (Nat.succ (nat_lit 65535)) ec56481_1975_1_401) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_517 g ec56481_1975_1_401 Bool.false (nat_lit 65535) (ec56481_1975_1_624 g)

theorem ec56481_1975_1_627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) ec56481_1975_1_419 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_409 ec56481_1975_1_419) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_518 g ec56481_1975_1_409 ec56481_1975_1_419 Bool.false Bool.true (ec56481_1975_1_625 g)

theorem ec56481_1975_1_641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_409 ec56481_1975_1_419) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_627 g (ec56481_1975_1_619 g)

theorem ec56481_1975_1_644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_376 ec56481_1975_1_455) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_594 g (ec56481_1975_1_641 g)

theorem ec56481_1975_1_647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_461 ec56481_1975_1_469) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_638 g (ec56481_1975_1_644 g)

theorem ec56481_1975_1_648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_511 g) (Nat.add ec56481_1975_1_485 ec56481_1975_1_513) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_643 g (ec56481_1975_1_647 g)

theorem ec56481_1975_1_649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_1975_1_38 g) (ec56481_1975_1_310 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_568 g (ec56481_1975_1_648 g)

theorem ec56481_1975_1_650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec56481_1975_1_297 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec56481_1975_1_297 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (ec56481_1975_1_310 g) (ec56481_1975_1_38 g) (ec56481_1975_1_52 (nat_lit 0) (ec56481_1975_1_297 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_298 g).1) (ec56481_1975_1_649 g)

theorem ec56481_1975_1_651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_297 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec56481_1975_1_297 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_650 g)

theorem ec56481_1975_1_652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) (Nat.add ec56481_1975_1_158 ec56481_1975_1_169) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_483 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_297 g) ec56481_1975_1_158 ec56481_1975_1_169 (ec56481_1975_1_476 g ec56481_1975_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_262 g) (ec56481_1975_1_533 g)) (ec56481_1975_1_478 g ec56481_1975_1_55 (ec56481_1975_1_297 g) (ec56481_1975_1_306 g) (ec56481_1975_1_530 g)) (ec56481_1975_1_651 g)

theorem ec56481_1975_1_653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) (Nat.mul (Nat.succ (nat_lit 1)) ec56481_1975_1_274) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_481 g ec56481_1975_1_274 Bool.true (nat_lit 1) (ec56481_1975_1_652 g)

theorem ec56481_1975_1_654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) (Nat.add ec56481_1975_1_261 ec56481_1975_1_287) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_482 g ec56481_1975_1_261 ec56481_1975_1_287 Bool.false Bool.true (ec56481_1975_1_484 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec56481_1975_1_239 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec56481_1975_1_156 ec56481_1975_1_159 (ec56481_1975_1_480 g (ec56481_1975_1_239 g) ec56481_1975_1_147 (nat_lit 4) (ec56481_1975_1_476 g (nat_lit 1) (ec56481_1975_1_239 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec56481_1975_1_534 g))) (ec56481_1975_1_535 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_1975_1_239 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) Bool.false (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec56481_1975_1_183 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec56481_1975_1_172 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))) (ec56481_1975_1_653 g)

theorem ec56481_1975_1_655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1975_1_477 g) (Nat.add ec56481_1975_1_321 ec56481_1975_1_379) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_482 g ec56481_1975_1_321 ec56481_1975_1_379 Bool.false Bool.true (ec56481_1975_1_481 g ec56481_1975_1_307 Bool.false (nat_lit 1) (ec56481_1975_1_484 g (ec56481_1975_1_335 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec56481_1975_1_239 g)) ec56481_1975_1_200 ec56481_1975_1_154 (ec56481_1975_1_476 g ec56481_1975_1_105 (ec56481_1975_1_335 g) (ec56481_1975_1_467 g) (ec56481_1975_1_479 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_1975_1_477 g) (ec56481_1975_1_239 g) ec56481_1975_1_146 (nat_lit 2) (ec56481_1975_1_478 g (nat_lit 1) (ec56481_1975_1_239 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec56481_1975_1_534 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_1975_1_335 g) (ec56481_1975_1_234 g) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_1975_1_165 (ec56481_1975_1_234 g) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (ec56481_1975_1_654 g)

theorem ec56481_1975_1_656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (ec56481_1975_1_30 (ec56481_1975_1_421 g) (ec56481_1975_1_297 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (ec56481_1975_1_30 (ec56481_1975_1_421 g) (ec56481_1975_1_297 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 198000000039801800) ec56481_1975_1_186 (ec56481_1975_1_491 g) (Nat.add ec56481_1975_1_488 ec56481_1975_1_523) (ec56481_1975_1_646 g (ec56481_1975_1_634 g (ec56481_1975_1_579 g (ec56481_1975_1_635 g (ec56481_1975_1_501 g ec56481_1975_1_424 Bool.false (nat_lit 49) (ec56481_1975_1_614 g (ec56481_1975_1_52 (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_1975_1_295 g) (ec56481_1975_1_416 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 56) ec56481_1975_1_134 (ec56481_1975_1_474 g) (Nat.add ec56481_1975_1_433 ec56481_1975_1_437) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec56481_1975_1_295 g)) ec56481_1975_1_159 (Nat.mul (nat_lit 2) ec56481_1975_1_184) (ec56481_1975_1_535 g) (ec56481_1975_1_480 g (ec56481_1975_1_295 g) ec56481_1975_1_184 (nat_lit 2) (ec56481_1975_1_476 g ec56481_1975_1_101 (ec56481_1975_1_295 g) (ec56481_1975_1_457 g) (ec56481_1975_1_526 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec56481_1975_1_482 g ec56481_1975_1_433 ec56481_1975_1_437 Bool.true Bool.true (ec56481_1975_1_482 g ec56481_1975_1_309 ec56481_1975_1_375 Bool.true Bool.false (ec56481_1975_1_481 g ec56481_1975_1_291 Bool.true (nat_lit 1) (ec56481_1975_1_483 g (ec56481_1975_1_297 g) (ec56481_1975_1_421 g) ec56481_1975_1_168 ec56481_1975_1_179 (ec56481_1975_1_476 g ec56481_1975_1_55 (ec56481_1975_1_297 g) (ec56481_1975_1_306 g) (ec56481_1975_1_530 g)) (ec56481_1975_1_478 g ec56481_1975_1_72 (ec56481_1975_1_421 g) (ec56481_1975_1_407 g) (ec56481_1975_1_529 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec56481_1975_1_421 g) (ec56481_1975_1_297 g) h))) (ec56481_1975_1_481 g ec56481_1975_1_370 Bool.false (nat_lit 1) (ec56481_1975_1_484 g (ec56481_1975_1_421 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1975_1_295 g) (ec56481_1975_1_335 g)) ec56481_1975_1_175 ec56481_1975_1_326 (ec56481_1975_1_476 g ec56481_1975_1_72 (ec56481_1975_1_421 g) (ec56481_1975_1_407 g) (ec56481_1975_1_529 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1975_1_477 g) (ec56481_1975_1_295 g) (ec56481_1975_1_335 g) ec56481_1975_1_188 ec56481_1975_1_202 (ec56481_1975_1_478 g ec56481_1975_1_101 (ec56481_1975_1_295 g) (ec56481_1975_1_457 g) (ec56481_1975_1_526 g)) (ec56481_1975_1_478 g ec56481_1975_1_105 (ec56481_1975_1_335 g) (ec56481_1975_1_467 g) (ec56481_1975_1_479 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec56481_1975_1_295 g) (ec56481_1975_1_335 g))))) (ec56481_1975_1_655 g)))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec56481_1975_1_657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec56481_1975_1_30 (ec56481_1975_1_421 g) (ec56481_1975_1_297 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (ec56481_1975_1_30 (ec56481_1975_1_421 g) (ec56481_1975_1_297 g)) (ec56481_1975_1_656 g)

theorem ec56481_1975_1_658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1975_1_573 g (ec56481_1975_1_657 g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma count_le :
    (g.scale.N : ℝ) + 2 * (g.C * g.H) ≤ exp (exp (-400 * g.size) * g.height) := by
  exact (@Eq.mpr (ec56481_1975_1_30 (ec56481_1975_1_71 (ec56481_1975_1_28 (ec56481_1975_1_12 g)) (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g)) (ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g)) (@id (@Eq Prop (ec56481_1975_1_30 (ec56481_1975_1_71 (ec56481_1975_1_28 (ec56481_1975_1_12 g)) (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g)) (ec56481_1975_1_30 (ec56481_1975_1_324 g (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g))) (@congrArg Nat Prop (ec56481_1975_1_12 g) (ec56481_1975_1_278 g) (fun (_a : Nat) ↦ ec56481_1975_1_30 (ec56481_1975_1_71 (ec56481_1975_1_28 _a) (ec56481_1975_1_269 g)) (ec56481_1975_1_297 g)) (@id (@Eq Nat (ec56481_1975_1_12 g) (ec56481_1975_1_278 g)) (@id (ec56481_1975_1_300 g (ec56481_1975_1_278 g)) (@Eq.mpr (ec56481_1975_1_300 g (ec56481_1975_1_97 (Real.exp (ec56481_1975_1_206 (ec56481_1975_1_65 (ec56481_1975_1_63 g) (ec56481_1975_1_23 g)))))) (ec56481_1975_1_300 g (ec56481_1975_1_97 (Real.exp (ec56481_1975_1_318 g)))) (@id (@Eq Prop (ec56481_1975_1_300 g (ec56481_1975_1_97 (Real.exp (ec56481_1975_1_206 (ec56481_1975_1_65 (ec56481_1975_1_63 g) (ec56481_1975_1_23 g)))))) (ec56481_1975_1_300 g (ec56481_1975_1_97 (Real.exp (ec56481_1975_1_318 g))))) (@ec56481_1975_1_19 (ec56481_1975_1_317 g) (ec56481_1975_1_318 g) (fun (_a : Real) ↦ ec56481_1975_1_300 g (ec56481_1975_1_97 (Real.exp _a))) (@Eq.symm Real (ec56481_1975_1_318 g) (ec56481_1975_1_317 g) (@mul_assoc Real Real.instSemigroup ec56481_1975_1_164 (ec56481_1975_1_63 g) (ec56481_1975_1_23 g))))) (@Eq.refl Nat (ec56481_1975_1_296 g))))))) (ec56481_1975_1_658 g))

theorem ec56481_2270_1_270 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_196 g (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_2270_1_157 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_2270_1_159 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_big g))

theorem ec56481_2270_1_455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_133 ec56481_2270_1_162) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_454 g (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec56481_2270_1_157 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_big g) (ec56481_2270_1_159 g))

theorem ec56481_2270_1_457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25599)) ec56481_2270_1_217) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_217 Bool.false (nat_lit 25599) (ec56481_2270_1_455 g)

theorem ec56481_2270_1_495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_230 ec56481_2270_1_147) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_494 g (ec56481_2270_1_143 g (ec56481_2270_1_270 g))

theorem ec56481_2270_1_499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25599)) ec56481_2270_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_259 Bool.false (nat_lit 25599) (ec56481_2270_1_495 g)

theorem ec56481_2270_1_522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_228 ec56481_2270_1_222) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_450 g (ec56481_2270_1_457 g)

theorem ec56481_2270_1_524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_286 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_275 ec56481_2270_1_286) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_275 ec56481_2270_1_286 Bool.false Bool.true (ec56481_2270_1_522 g)

theorem ec56481_2270_1_553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (ec56481_2270_1_5 ec56481_2270_1_61 (ec56481_2270_1_139 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (ec56481_2270_1_5 ec56481_2270_1_61 (ec56481_2270_1_139 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) (Nat.add ec56481_2270_1_307 ec56481_2270_1_341) (ec56481_2270_1_550 g (ec56481_2270_1_539 g (ec56481_2270_1_524 g (ec56481_2270_1_317 g ec56481_2270_1_240 ec56481_2270_1_260 Bool.true Bool.false (ec56481_2270_1_319 g ec56481_2270_1_234 Bool.true (nat_lit 25599) (ec56481_2270_1_415 g (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec56481_2270_1_139 g) ec56481_2270_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec56481_2270_1_61 (ec56481_2270_1_139 g) h) (ec56481_2270_1_270 g)))) (ec56481_2270_1_499 g))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec56481_2270_1_554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec56481_2270_1_5 ec56481_2270_1_61 (ec56481_2270_1_139 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (ec56481_2270_1_5 ec56481_2270_1_61 (ec56481_2270_1_139 g)) (ec56481_2270_1_553 g)

theorem ec56481_2270_1_555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Ne.{1} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (Real.exp (ec56481_2270_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) → @LE.le.{0} Real Real.instLE (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Nat.cast.{0} Real Real.instNatCast (ec56481_2270_1_6 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec56481_2270_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)))) (Real.exp (ec56481_2270_1_139 g)) → @Exists.{1} (Fin (ec56481_2270_1_6 g) → Nat) fun (f : Fin (ec56481_2270_1_6 g) → Nat) ↦ And (@Function.Injective.{1, 1} (Fin (ec56481_2270_1_6 g)) Nat f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (@LE.le.{0} Real Real.instLE (ec56481_2270_1_139 g) (Real.log (@Nat.cast.{0} Real Real.instNatCast (f i)))) (@LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (f i))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (ec56481_2270_1_139 g)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.helper_primes (ec56481_2270_1_6 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g) (ec56481_2270_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec56481_2270_1_139 g) (ec56481_2270_1_554 g)

theorem ec56481_2270_1_556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (Real.exp (ec56481_2270_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) → @LE.le.{0} Real Real.instLE (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Nat.cast.{0} Real Real.instNatCast (ec56481_2270_1_6 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec56481_2270_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)))) (Real.exp (ec56481_2270_1_139 g)) → @Exists.{1} (Fin (ec56481_2270_1_6 g) → Nat) fun (f : Fin (ec56481_2270_1_6 g) → Nat) ↦ And (@Function.Injective.{1, 1} (Fin (ec56481_2270_1_6 g)) Nat f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (@LE.le.{0} Real Real.instLE (ec56481_2270_1_139 g) (Real.log (@Nat.cast.{0} Real Real.instNatCast (f i)))) (@LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (f i))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (ec56481_2270_1_139 g)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_555 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e_ne g)

theorem ec56481_2270_1_557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Nat.cast.{0} Real Real.instNatCast (ec56481_2270_1_6 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec56481_2270_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)))) (Real.exp (ec56481_2270_1_139 g)) → @Exists.{1} (Fin (ec56481_2270_1_6 g) → Nat) fun (f : Fin (ec56481_2270_1_6 g) → Nat) ↦ And (@Function.Injective.{1, 1} (Fin (ec56481_2270_1_6 g)) Nat f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (@LE.le.{0} Real Real.instLE (ec56481_2270_1_139 g) (Real.log (@Nat.cast.{0} Real Real.instNatCast (f i)))) (@LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (f i))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (ec56481_2270_1_139 g)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_556 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e_le g)

theorem ec56481_2270_1_558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Exists.{1} (Fin (ec56481_2270_1_6 g) → Nat) fun (f : Fin (ec56481_2270_1_6 g) → Nat) ↦ And (@Function.Injective.{1, 1} (Fin (ec56481_2270_1_6 g)) Nat f) (∀ (i : Fin (ec56481_2270_1_6 g)), And (Nat.Prime (f i)) (And (Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt (f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.e g))) (And (@LE.le.{0} Real Real.instLE (ec56481_2270_1_139 g) (Real.log (@Nat.cast.{0} Real Real.instNatCast (f i)))) (@LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (f i))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (ec56481_2270_1_139 g)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_557 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.count_le g)

theorem ec56481_2270_1_559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), (∀ (w : Fin (ec56481_2270_1_6 g) → Nat), ec56481_2270_1_267 g w → Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g)) → Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Exists.casesOn.{1} (Fin (ec56481_2270_1_6 g) → Nat) (ec56481_2270_1_267 g) (fun (x : @Exists.{1} (Fin (ec56481_2270_1_6 g) → Nat) (ec56481_2270_1_267 g)) ↦ Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g)) (ec56481_2270_1_558 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

/-- Full probes with deeper columns to be used in the simulation. -/
def full (z : g.σ → ℤ) (a : Bool) : Matrix (g.Row T) (g.Deep T) ℤ :=
  g.plan.S T (g.depth T) z a

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

@[reducible] noncomputable def ec73979_3284_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec73979_3284_1_36

@[reducible] noncomputable def ec73979_3284_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec73979_3284_1_3

@[reducible] noncomputable def ec73979_3284_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73979_3284_1_20

@[reducible] noncomputable def ec73979_3284_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_29

@[reducible] noncomputable def ec73979_3284_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec73979_3284_1_66

@[reducible] noncomputable def ec73979_3284_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_75

@[reducible] noncomputable def ec73979_3284_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec73979_3284_1_63

@[reducible] noncomputable def ec73979_3284_1_108 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_82 g Bool.true

@[reducible] noncomputable def ec73979_3284_1_112 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → {β : Type} → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Int → (Int → β) → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) β :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Matrix.map.{0, 0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) Int

@[reducible] noncomputable def ec73979_3284_1_113 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → [inst : AddZeroClass.{0} Nat] → AddZeroClass.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat inst))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Finsupp.instAddZeroClass.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat

@[reducible] noncomputable def ec73979_3284_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → [Zero.{0} Nat] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat

@[reducible] noncomputable def ec73979_3284_1_124 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → AddCommMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Finsupp.instAddCommMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddCommMonoid

@[reducible] noncomputable def ec73979_3284_1_130 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → AddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid

@[reducible] noncomputable def ec73979_3284_1_133 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec73979_3284_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) (nat_lit 1) ec73979_3284_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 326064))

@[reducible] noncomputable def ec73979_3284_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_100

@[reducible] noncomputable def ec73979_3284_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 (ec73979_3284_1_24 g)

@[reducible] noncomputable def ec73979_3284_1_142 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (T : Nat) → {K : Type} → [Field.{0} K] → {p s : Nat} → [Fact (Nat.Prime p)] → [Fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T)] → [DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T)] → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p s K) → (ι → Bool → Matrix.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) K) → Bool → ι → Real → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (T : Nat) ↦ @OAI.NumberTheory.ABC.HasCert.{0, 0, 0, 0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ι Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T)

@[reducible] noncomputable def ec73979_3284_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_139

@[reducible] noncomputable def ec73979_3284_1_145 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Zero.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat ec73979_3284_1_31) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Finsupp.instZero.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat ec73979_3284_1_31

@[reducible] noncomputable def ec73979_3284_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec73979_3284_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec73979_3284_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) ec73979_3284_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))

@[reducible] noncomputable def ec73979_3284_1_150 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Add.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec73979_3284_1_40))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Finsupp.instAdd.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat ec73979_3284_1_40

@[reducible] noncomputable def ec73979_3284_1_154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_133 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec73979_3284_1_156 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → AddZeroClass.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec73979_3284_1_40))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_113 g ec73979_3284_1_40

@[reducible] noncomputable def ec73979_3284_1_161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_120 (ec73979_3284_1_6 g)

@[reducible] noncomputable def ec73979_3284_1_171 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_120 (ec73979_3284_1_24 g)

@[reducible] noncomputable def ec73979_3284_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_144

@[reducible] noncomputable def ec73979_3284_1_183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) ec73979_3284_1_77

@[reducible] noncomputable def ec73979_3284_1_185 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 (ec73979_3284_1_98 g)

@[reducible] noncomputable def ec73979_3284_1_187 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 (ec73979_3284_1_85 g Bool.false)

@[reducible] noncomputable def ec73979_3284_1_189 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (T : Nat) → (a b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) → Decidable (@Eq.{1} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec73979_3284_1_25 g T)) a b) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (T : Nat) (a b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T) ↦ @OAI.NumberTheory.Transcendence.PolyAction.Mon.instDecidableEq.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec73979_3284_1_25 g T) ec_h0 a b

@[reducible] noncomputable def ec73979_3284_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_181

@[reducible] noncomputable def ec73979_3284_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_191

@[reducible] noncomputable def ec73979_3284_1_201 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) ec73979_3284_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) ec73979_3284_1_42 (ec73979_3284_1_78 g)

@[reducible] noncomputable def ec73979_3284_1_202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 (ec73979_3284_1_154 g)

@[reducible] noncomputable def ec73979_3284_1_203 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec73979_3284_1_36) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) ec73979_3284_1_36 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_149

@[reducible] noncomputable def ec73979_3284_1_206 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → One.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) ec73979_3284_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AddMonoidAlgebra.zero.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) ec73979_3284_1_42 (@Finsupp.instZero.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31)

@[reducible] noncomputable def ec73979_3284_1_209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_162 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_62

@[reducible] noncomputable def ec73979_3284_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_200

@[reducible] noncomputable def ec73979_3284_1_212 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) ec73979_3284_1_42) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) ec73979_3284_1_42 (@Finsupp.instAddZeroClass.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_40)

@[reducible] noncomputable def ec73979_3284_1_213 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (a b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Decidable (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) a b) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ @Fintype.decidablePiFintype.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (fun (a : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ Int) (fun (a : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ Int.instDecidableEq) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g) a b

@[reducible] noncomputable def ec73979_3284_1_215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_29 ec73979_3284_1_86 ec73979_3284_1_138

@[reducible] noncomputable def ec73979_3284_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_210

@[reducible] noncomputable def ec73979_3284_1_217 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → AddMonoid.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AddCommMonoid.toAddMonoid.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_124 g)

@[reducible] noncomputable def ec73979_3284_1_218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_3284_1_209 g)

@[reducible] noncomputable def ec73979_3284_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_90 (ec73979_3284_1_141 g (ec73979_3284_1_51 T))

@[reducible] noncomputable def ec73979_3284_1_220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_90 (ec73979_3284_1_90 (ec73979_3284_1_6 g) (ec73979_3284_1_51 T))

@[reducible] noncomputable def ec73979_3284_1_223 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) ec73979_3284_1_42) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) ec73979_3284_1_42 (ec73979_3284_1_78 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} Int Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat ec73979_3284_1_31) Int.instCommSemiring ec73979_3284_1_42 (@Algebra.id.{0} Int Int.instCommSemiring) (ec73979_3284_1_78 g)

@[reducible] noncomputable def ec73979_3284_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_216

@[reducible] noncomputable def ec73979_3284_1_234 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → MulZeroOneClass.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @NonAssocSemiring.toMulZeroOneClass.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (ec73979_3284_1_212 g)

@[reducible] noncomputable def ec73979_3284_1_242 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_3284_1_43 (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_208

@[reducible] noncomputable def ec73979_3284_1_243 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ @Finset.image.{0, 0} ι (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (ec73979_3284_1_213 g) z (ec73979_3284_1_10 ι ec_h1)

@[reducible] noncomputable def ec73979_3284_1_246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 ec73979_3284_1_214 (ec73979_3284_1_24 g)

@[reducible] noncomputable def ec73979_3284_1_250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 ec73979_3284_1_205 (ec73979_3284_1_24 g)

@[reducible] noncomputable def ec73979_3284_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_3284_1_242 g)

@[reducible] noncomputable def ec73979_3284_1_257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_13 (ec73979_3284_1_242 g)

@[reducible] noncomputable def ec73979_3284_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_75 ec73979_3284_1_46 ec73979_3284_1_215

@[reducible] noncomputable def ec73979_3284_1_259 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OfNat.ofNat.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (nat_lit 1) (@One.toOfNat1.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (ec73979_3284_1_206 g))

@[reducible] noncomputable def ec73979_3284_1_262 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → AddZero.{0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AddZeroClass.toAddZero.{0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) (@ec73979_3284_1_113 g (@AddMonoid.toAddZeroClass.{0} Nat (@AddMonoidWithOne.toAddMonoid.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat Nat.instSemiring))))))

@[reducible] noncomputable def ec73979_3284_1_267 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 (ec73979_3284_1_242 g)

@[reducible] noncomputable def ec73979_3284_1_273 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → @ec73979_3284_1_115 g ec73979_3284_1_31 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OfNat.ofNat.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31) (nat_lit 0) (@Zero.toOfNat0.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_145 g))

@[reducible] noncomputable def ec73979_3284_1_275 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_162 (ec73979_3284_1_209 g) ec73979_3284_1_59

@[reducible] noncomputable def ec73979_3284_1_276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_90 (ec73979_3284_1_246 g)

@[reducible] noncomputable def ec73979_3284_1_284 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_3284_1_275 g)

@[reducible] noncomputable def ec73979_3284_1_285 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (T : Nat) → Fintype.{0} (@Sigma.{0, 0} Bool fun (i : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) T (ec73979_3284_1_25 g T) i)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) T (ec73979_3284_1_25 g T) a)) (fun (i : Bool) ↦ @OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) T (ec73979_3284_1_25 g T) i) (@Finite.of_fintype.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g))) Bool.fintype

@[reducible] noncomputable def ec73979_3284_1_291 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec73979_3284_1_3) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec73979_3284_1_3 (ec73979_3284_1_242 g) (ec73979_3284_1_105 g)

@[reducible] noncomputable def ec73979_3284_1_293 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_90 (ec73979_3284_1_250 g) (ec73979_3284_1_51 T)

@[reducible] noncomputable def ec73979_3284_1_297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_179 (ec73979_3284_1_198 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165)

@[reducible] noncomputable def ec73979_3284_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_179 (ec73979_3284_1_198 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_3284_1_165)

@[reducible] noncomputable def ec73979_3284_1_302 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec73979_3284_1_63) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) ec73979_3284_1_63 ec73979_3284_1_208 (ec73979_3284_1_203 g)

@[reducible] noncomputable def ec73979_3284_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_100) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_100 ec73979_3284_1_53 ec73979_3284_1_258

@[reducible] noncomputable def ec73979_3284_1_305 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_179 (ec73979_3284_1_198 (ec73979_3284_1_24 g) ec73979_3284_1_165)

@[reducible] noncomputable def ec73979_3284_1_310 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ @Membership.mem.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (@Finset.instSetLike.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int))) (ec73979_3284_1_243 g ι ec_h1 z)

@[reducible] noncomputable def ec73979_3284_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73979_3284_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec73979_3284_1_20 ec73979_3284_1_274 ec73979_3284_1_147

@[reducible] noncomputable def ec73979_3284_1_315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec73979_3284_1_102 (ec73979_3284_1_302 g)

@[reducible] noncomputable def ec73979_3284_1_320 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_297 g ec73979_3284_1_167

@[reducible] noncomputable def ec73979_3284_1_321 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → FunLike.{1, 1, 1} (@AddMonoidHom.{0, 0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (ec73979_3284_1_262 g) ec73979_3284_1_93) (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AddMonoidHom.instFunLike.{0, 0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (ec73979_3284_1_262 g) ec73979_3284_1_93

@[reducible] noncomputable def ec73979_3284_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_300 g ec73979_3284_1_167

@[reducible] noncomputable def ec73979_3284_1_323 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_305 g ec73979_3284_1_168

@[reducible] noncomputable def ec73979_3284_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_305 g ec73979_3284_1_167

@[reducible] noncomputable def ec73979_3284_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_305 g ec73979_3284_1_169

@[reducible] noncomputable def ec73979_3284_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec73979_3284_1_322 g)

@[reducible] noncomputable def ec73979_3284_1_328 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec73979_3284_1_320 g)

@[reducible] noncomputable def ec73979_3284_1_331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec73979_3284_1_324 g)

@[reducible] noncomputable def ec73979_3284_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73979_3284_1_74 ec73979_3284_1_311

@[reducible] noncomputable def ec73979_3284_1_347 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec73979_3284_1_66) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec73979_3284_1_66 ec73979_3284_1_208 (ec73979_3284_1_291 g)

@[reducible] noncomputable def ec73979_3284_1_359 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec73979_3284_1_87 (ec73979_3284_1_347 g)

@[reducible] noncomputable def ec73979_3284_1_365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_139) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_139 ec73979_3284_1_221 ec73979_3284_1_304

@[reducible] noncomputable def ec73979_3284_1_370 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_176 (ec73979_3284_1_322 g) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_371 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_176 (ec73979_3284_1_324 g) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_176 (ec73979_3284_1_323 g) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_373 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_176 (ec73979_3284_1_325 g) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_144) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_144 ec73979_3284_1_44 ec73979_3284_1_365

@[reducible] noncomputable def ec73979_3284_1_392 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_297 g (ec73979_3284_1_322 g)

@[reducible] noncomputable def ec73979_3284_1_395 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_305 g (ec73979_3284_1_346 T)

@[reducible] noncomputable def ec73979_3284_1_397 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_176 (ec73979_3284_1_392 g) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_395 g T) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_408 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_181) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_181 (ec73979_3284_1_284 g) ec73979_3284_1_390

@[reducible] noncomputable def ec73979_3284_1_413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_191 (ec73979_3284_1_218 g) (ec73979_3284_1_408 g)

@[reducible] noncomputable def ec73979_3284_1_414 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_200) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_200 (ec73979_3284_1_48 g) (ec73979_3284_1_413 g)

@[reducible] noncomputable def ec73979_3284_1_421 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_210) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_210 ec73979_3284_1_283 (ec73979_3284_1_414 g)

@[reducible] noncomputable def ec73979_3284_1_424 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 326064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 326064) ec73979_3284_1_216) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 326064) ec73979_3284_1_216 (ec73979_3284_1_253 g) (ec73979_3284_1_421 g)

@[reducible] noncomputable def ec73979_3284_1_430 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 326064) ec73979_3284_1_226 (ec73979_3284_1_424 g)

@[reducible] noncomputable def ec73979_3284_1_486 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_67 g p

@[reducible] noncomputable def ec73979_3284_1_487 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_73 g p

@[reducible] noncomputable def ec73979_3284_1_494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_395 g T

@[reducible] noncomputable def ec73979_3284_1_496 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_401 g T

@[reducible] noncomputable def ec73979_3284_1_498 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_293 g T

@[reducible] noncomputable def ec73979_3284_1_501 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_172 p (ec73979_3284_1_183 g)

@[reducible] noncomputable def ec73979_3284_1_502 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_89 g (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_505 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [inst : CommSemiring.{0} (ZMod p)] → (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) inst → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_106 g (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_506 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_61 g (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_509 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_243 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_510 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_12 (ec73979_3284_1_501 g p)

@[reducible] noncomputable def ec73979_3284_1_511 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_151 (ec73979_3284_1_501 g p)

@[reducible] noncomputable def ec73979_3284_1_512 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_310 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_513 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [inst : Fact (Nat.Prime p)] → Real → Real → Real → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p inst))) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p inst))) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_58 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.nz g)

@[reducible] noncomputable def ec73979_3284_1_514 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_162 (ec73979_3284_1_12 p) (ec73979_3284_1_183 g)

@[reducible] noncomputable def ec73979_3284_1_515 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_114 T (ec73979_3284_1_501 g p)

@[reducible] noncomputable def ec73979_3284_1_516 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_190 (ec73979_3284_1_501 g p) T

@[reducible] noncomputable def ec73979_3284_1_517 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [inst : Semiring.{0} (ZMod p)] → [Add.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31)] → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) inst) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AddMonoidAlgebra.instMul.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31)

@[reducible] noncomputable def ec73979_3284_1_518 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [inst : CommSemiring.{0} (ZMod p)] → [AddCommMonoid.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31)] → CommSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (@CommSemiring.toSemiring.{0} (ZMod p) inst)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AddMonoidAlgebra.commSemiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31)

@[reducible] noncomputable def ec73979_3284_1_519 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [inst : Semiring.{0} (ZMod p)] → [AddZeroClass.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31)] → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) inst) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31)

@[reducible] noncomputable def ec73979_3284_1_520 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [Fact (Nat.Prime p)] → [CommRing.{0} (ZMod p)] → CommRing.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @OAI.NumberTheory.ABC.Witt.W.instCommRing.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_521 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_122 (ec73979_3284_1_510 g p)

@[reducible] noncomputable def ec73979_3284_1_522 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [inst : Semiring.{0} (ZMod p)] → [AddMonoid.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31)] → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) inst) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31)

@[reducible] noncomputable def ec73979_3284_1_523 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_12 (ec73979_3284_1_515 g T p)

@[reducible] noncomputable def ec73979_3284_1_524 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [self : CommRing.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p))] → Ring.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @CommRing.toRing.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p))

@[reducible] noncomputable def ec73979_3284_1_525 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_521 g p ec73979_3284_1_117

@[reducible] noncomputable def ec73979_3284_1_526 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_152 T (ec73979_3284_1_514 g p)

@[reducible] noncomputable def ec73979_3284_1_527 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_133 g (ec73979_3284_1_510 g p)

@[reducible] noncomputable def ec73979_3284_1_528 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [self : Ring.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p))] → AddGroupWithOne.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Ring.toAddGroupWithOne.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p))

@[reducible] noncomputable def ec73979_3284_1_529 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_202 g (ec73979_3284_1_510 g p)

@[reducible] noncomputable def ec73979_3284_1_530 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [IntCast.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p))] → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Int.cast.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p))

@[reducible] noncomputable def ec73979_3284_1_531 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_239 T (ec73979_3284_1_511 g p)

@[reducible] noncomputable def ec73979_3284_1_532 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_521 g p ec73979_3284_1_214

@[reducible] noncomputable def ec73979_3284_1_533 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [self : AddGroupWithOne.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p))] → IntCast.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AddGroupWithOne.toIntCast.{0} (OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p))

@[reducible] noncomputable def ec73979_3284_1_535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_179 (ec73979_3284_1_198 (ec73979_3284_1_511 g p) ec73979_3284_1_165)

@[reducible] noncomputable def ec73979_3284_1_536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_219 g T (ec73979_3284_1_514 g p)

@[reducible] noncomputable def ec73979_3284_1_537 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_120 (ec73979_3284_1_51 T) (ec73979_3284_1_514 g p)

@[reducible] noncomputable def ec73979_3284_1_538 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_179 (ec73979_3284_1_198 (ec73979_3284_1_510 g p) ec73979_3284_1_165)

@[reducible] noncomputable def ec73979_3284_1_539 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_220 g T (ec73979_3284_1_514 g p)

@[reducible] noncomputable def ec73979_3284_1_540 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [inst : Semiring.{0} (ZMod p)] → [@Algebra.{0, 0} Int (ZMod p) Int.instCommSemiring inst] → [inst_2 : AddMonoid.{0} (@ec73979_3284_1_115 g ec73979_3284_1_31)] → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) inst) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) inst inst_2) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} Int (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) Int.instCommSemiring

@[reducible] noncomputable def ec73979_3284_1_543 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [inst : CommSemiring.{0} (ZMod p)] → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) inst :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @MvPolynomial.X.{0, 0} (ZMod p) (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)))

@[reducible] noncomputable def ec73979_3284_1_544 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_202 g (ec73979_3284_1_531 g T p)

@[reducible] noncomputable def ec73979_3284_1_545 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_152 T (ec73979_3284_1_529 g p)

@[reducible] noncomputable def ec73979_3284_1_546 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_535 g p ec73979_3284_1_126

@[reducible] noncomputable def ec73979_3284_1_547 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_538 g p ec73979_3284_1_167

@[reducible] noncomputable def ec73979_3284_1_548 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_152 T (ec73979_3284_1_527 g p)

@[reducible] noncomputable def ec73979_3284_1_549 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_276 g (ec73979_3284_1_531 g T p)

@[reducible] noncomputable def ec73979_3284_1_550 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_185 g (ec73979_3284_1_531 g T p)

@[reducible] noncomputable def ec73979_3284_1_551 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_535 g p ec73979_3284_1_167

@[reducible] noncomputable def ec73979_3284_1_552 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_133 g (ec73979_3284_1_531 g T p)

@[reducible] noncomputable def ec73979_3284_1_553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_141 g (ec73979_3284_1_523 g T p)

@[reducible] noncomputable def ec73979_3284_1_554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_535 g p ec73979_3284_1_169

@[reducible] noncomputable def ec73979_3284_1_555 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_187 g (ec73979_3284_1_531 g T p)

@[reducible] noncomputable def ec73979_3284_1_556 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_535 g p ec73979_3284_1_159

@[reducible] noncomputable def ec73979_3284_1_557 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [Fact (Nat.Prime p)] → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ZMod p) (ZMod.commRing p)

@[reducible] noncomputable def ec73979_3284_1_558 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_13 (ec73979_3284_1_545 g T p)

@[reducible] noncomputable def ec73979_3284_1_559 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_161 g (ec73979_3284_1_537 g T p)

@[reducible] noncomputable def ec73979_3284_1_562 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → CommRing.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AddMonoidAlgebra.commRing.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ZMod.commRing p) (ec73979_3284_1_124 g)

@[reducible] noncomputable def ec73979_3284_1_563 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Eq.{1} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p))

@[reducible] noncomputable def ec73979_3284_1_564 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → [Fact (Nat.Prime p)] → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @OAI.NumberTheory.ABC.Witt.shift.{0, 0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ZMod p) (ZMod.commRing p)

@[reducible] noncomputable def ec73979_3284_1_565 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → {β : Type} → {γ : outParam.{2} Type} → [self : HMul.{0, 0, 0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) β γ] → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → β → γ :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @HMul.hMul.{0, 0, 0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p))

@[reducible] noncomputable def ec73979_3284_1_566 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_13 (ec73979_3284_1_267 g (ec73979_3284_1_526 g T p))

@[reducible] noncomputable def ec73979_3284_1_567 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_300 g (ec73979_3284_1_547 g p)

@[reducible] noncomputable def ec73979_3284_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_308 T (ec73979_3284_1_547 g p)

@[reducible] noncomputable def ec73979_3284_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_297 g (ec73979_3284_1_547 g p)

@[reducible] noncomputable def ec73979_3284_1_570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_547 g p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_571 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_90 (ec73979_3284_1_498 g T) (ec73979_3284_1_532 g p)

@[reducible] noncomputable def ec73979_3284_1_572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Eq.{1} Real (ec73979_3284_1_547 g p)

@[reducible] noncomputable def ec73979_3284_1_573 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_551 g p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_575 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_313 T (ec73979_3284_1_554 g p)

@[reducible] noncomputable def ec73979_3284_1_576 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_313 T (ec73979_3284_1_551 g p)

@[reducible] noncomputable def ec73979_3284_1_577 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_546 g p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_578 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_313 T (ec73979_3284_1_556 g p)

@[reducible] noncomputable def ec73979_3284_1_579 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Eq.{1} Real (ec73979_3284_1_551 g p)

@[reducible] noncomputable def ec73979_3284_1_580 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (B : Type) → [inst : CommSemiring.{0} (ZMod p)] → [inst_1 : Semiring.{0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p))] → [inst_2 : Semiring.{0} B] → [@Algebra.{0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) inst inst_1] → [@Algebra.{0, 0} (ZMod p) B inst inst_2] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p))

@[reducible] noncomputable def ec73979_3284_1_582 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → {B : Type} → [inst : CommSemiring.{0} (ZMod p)] → [inst_1 : Semiring.{0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p))] → [inst_2 : Semiring.{0} B] → [inst_3 : @Algebra.{0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) inst inst_1] → [inst_4 : @Algebra.{0, 0} (ZMod p) B inst inst_2] → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) B inst inst_1 inst_2 inst_3 inst_4) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) B :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AlgHom.funLike.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p))

@[reducible] noncomputable def ec73979_3284_1_584 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_305 g (ec73979_3284_1_575 g T p)

@[reducible] noncomputable def ec73979_3284_1_585 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_576 g T p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_586 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_569 g p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_587 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_297 g (ec73979_3284_1_567 g p)

@[reducible] noncomputable def ec73979_3284_1_588 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_305 g (ec73979_3284_1_578 g T p)

@[reducible] noncomputable def ec73979_3284_1_589 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_568 g T p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_308 T (ec73979_3284_1_569 g p)

@[reducible] noncomputable def ec73979_3284_1_596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_308 T (ec73979_3284_1_587 g p)

@[reducible] noncomputable def ec73979_3284_1_597 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_587 g p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_598 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_588 g T p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_599 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_584 g T p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_600 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_590 g T p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_603 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_522 g p (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)

@[reducible] noncomputable def ec73979_3284_1_604 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_519 g p (ec73979_3284_1_542 p) (ec73979_3284_1_156 g)

@[reducible] noncomputable def ec73979_3284_1_607 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @AddMonoidHom.{0, 0} (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (@AddZeroClass.toAddZero.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) (@Finsupp.instAddZeroClass.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddMonoidWithOne.toAddMonoid.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat Nat.instSemiring))))))) (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Finsupp.weight.{0, 0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Real Nat Nat.instSemiring (ec73979_3284_1_486 g p) Real.instAddCommMonoid (@AddCommMonoid.toNatModule.{0} Real Real.instAddCommMonoid)

@[reducible] noncomputable def ec73979_3284_1_608 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_596 g T p) ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_612 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @OAI.NumberTheory.ABC.Witt.waeval.{0, 0, 0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ZMod p) (ZMod p) (ZMod.commRing p) (ZMod.commRing p) (ec73979_3284_1_541 p)

@[reducible] noncomputable def ec73979_3284_1_613 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.patchPower.{0} (@ec73979_3284_1_502 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_562 g p) T (ec73979_3284_1_498 g T)

@[reducible] noncomputable def ec73979_3284_1_614 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Monoid.{0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @Semiring.toMonoid.{0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_603 g p)

@[reducible] noncomputable def ec73979_3284_1_615 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → HMul.{0, 0, 0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @instHMul.{0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (@ec73979_3284_1_517 g p (ec73979_3284_1_542 p) (ec73979_3284_1_150 g))

@[reducible] noncomputable def ec73979_3284_1_617 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_508 p) (ec73979_3284_1_542 p) (ec73979_3284_1_541 p) (ec73979_3284_1_130 g)

@[reducible] noncomputable def ec73979_3284_1_618 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @DFunLike.coe.{1, 1, 1} (@AddMonoidHom.{0, 0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (ec73979_3284_1_262 g) ec73979_3284_1_93) (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) (fun (x : @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) ↦ Real) (ec73979_3284_1_321 g) (ec73979_3284_1_607 g p)

@[reducible] noncomputable def ec73979_3284_1_620 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Nat → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @HPow.hPow.{0, 0, 0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) Nat (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (@instHPow.{0, 0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) Nat (@NPow.toPow.{0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (@Monoid.toNPow.{0} (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_614 g p))))

@[reducible] noncomputable def ec73979_3284_1_621 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p x)))) fun (F : @ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p x)))) ↦ @Exists.{1} (@ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p x)))) fun (U : @ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p x)))) ↦ @ec73979_3284_1_513 g p x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (ec73979_3284_1_509 g ι ec_h1 z) F U

@[reducible] noncomputable def ec73979_3284_1_622 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_582 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)

@[reducible] noncomputable def ec73979_3284_1_623 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_620 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.base g p) (ec73979_3284_1_501 g p)

@[reducible] noncomputable def ec73979_3284_1_624 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (x : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_142 g ι T (ZMod p) (@ZMod.instField p x) p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) x (ec73979_3284_1_285 g T) (ec73979_3284_1_189 g ec_h0 T) (fun (i : ι) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @ec73979_3284_1_530 g p (@ec73979_3284_1_533 g p (@ec73979_3284_1_528 g p (@ec73979_3284_1_524 g p (@ec73979_3284_1_520 g p x (ZMod.commRing p))))) (z i t)) (fun (i : ι) (a : Bool) ↦ @ec73979_3284_1_112 g T (ZMod p) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T (z i) a) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@ec73979_3284_1_497 p (@ec73979_3284_1_492 p (@ZMod.instField p x))))))) Bool.false star (ec73979_3284_1_539 g T p) (ec73979_3284_1_536 g T p)

@[reducible] noncomputable def ec73979_3284_1_628 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_565 g p (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_615 g p) (ec73979_3284_1_623 g p)

@[reducible] noncomputable def ec73979_3284_1_629 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @DFunLike.coe.{1, 1, 1} (@ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (fun (x : @ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) ↦ ZMod p) (ec73979_3284_1_622 g p)

@[reducible] noncomputable def ec73979_3284_1_630 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_603 g p) (ec73979_3284_1_617 g p) (ec73979_3284_1_617 g p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @DFunLike.coe.{1, 1, 1} (@ec73979_3284_1_580 g p (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_603 g p) (ec73979_3284_1_617 g p) (ec73979_3284_1_617 g p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (fun (x : @ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) ↦ @ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (@ec73979_3284_1_582 g p (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_603 g p) (ec73979_3284_1_617 g p) (ec73979_3284_1_617 g p))

@[reducible] noncomputable def ec73979_3284_1_632 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_501 g p

@[reducible] noncomputable def ec73979_3284_1_633 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_547 g p

@[reducible] noncomputable def ec73979_3284_1_634 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_618 g p

@[reducible] noncomputable def ec73979_3284_1_635 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_597 g p

@[reducible] noncomputable def ec73979_3284_1_636 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Nat → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_620 g p

@[reducible] noncomputable def ec73979_3284_1_637 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_612 g p

@[reducible] noncomputable def ec73979_3284_1_638 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_629 g p

@[reducible] noncomputable def ec73979_3284_1_639 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_577 g p

@[reducible] noncomputable def ec73979_3284_1_640 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_567 g p

@[reducible] noncomputable def ec73979_3284_1_641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_570 g p

@[reducible] noncomputable def ec73979_3284_1_642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_502 g p

@[reducible] noncomputable def ec73979_3284_1_643 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_494 g T

@[reducible] noncomputable def ec73979_3284_1_644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_529 g p

@[reducible] noncomputable def ec73979_3284_1_647 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_511 g p

@[reducible] noncomputable def ec73979_3284_1_648 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_546 g p

@[reducible] noncomputable def ec73979_3284_1_649 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_604 g p

@[reducible] noncomputable def ec73979_3284_1_650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_586 g p

@[reducible] noncomputable def ec73979_3284_1_651 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_622 g p

@[reducible] noncomputable def ec73979_3284_1_652 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_498 g T

@[reducible] noncomputable def ec73979_3284_1_655 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_487 g p

@[reducible] noncomputable def ec73979_3284_1_656 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_563 g p

@[reducible] noncomputable def ec73979_3284_1_657 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_506 g p

@[reducible] noncomputable def ec73979_3284_1_661 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_510 g p

@[reducible] noncomputable def ec73979_3284_1_662 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_628 g p

@[reducible] noncomputable def ec73979_3284_1_664 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_486 g p

@[reducible] noncomputable def ec73979_3284_1_665 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_527 g p

@[reducible] noncomputable def ec73979_3284_1_667 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_603 g p

@[reducible] noncomputable def ec73979_3284_1_668 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_617 g p

@[reducible] noncomputable def ec73979_3284_1_669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_532 g p

@[reducible] noncomputable def ec73979_3284_1_671 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_573 g p

@[reducible] noncomputable def ec73979_3284_1_673 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_496 g T

@[reducible] noncomputable def ec73979_3284_1_675 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_587 g p

@[reducible] noncomputable def ec73979_3284_1_676 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_514 g p

@[reducible] noncomputable def ec73979_3284_1_677 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → CommRing.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_562 g p

@[reducible] noncomputable def ec73979_3284_1_678 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_569 g p

@[reducible] noncomputable def ec73979_3284_1_681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_551 g p

@[reducible] noncomputable def ec73979_3284_1_682 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_539 g T p

@[reducible] noncomputable def ec73979_3284_1_683 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_515 g T p

@[reducible] noncomputable def ec73979_3284_1_684 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_550 g T p

@[reducible] noncomputable def ec73979_3284_1_685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_590 g T p

@[reducible] noncomputable def ec73979_3284_1_686 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_516 g T p

@[reducible] noncomputable def ec73979_3284_1_687 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_559 g T p

@[reducible] noncomputable def ec73979_3284_1_688 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_566 g T p

@[reducible] noncomputable def ec73979_3284_1_689 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_549 g T p

@[reducible] noncomputable def ec73979_3284_1_690 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_585 g T p

@[reducible] noncomputable def ec73979_3284_1_691 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_557 g p hp

@[reducible] noncomputable def ec73979_3284_1_693 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_599 g T p

@[reducible] noncomputable def ec73979_3284_1_695 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_552 g T p

@[reducible] noncomputable def ec73979_3284_1_696 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_545 g T p

@[reducible] noncomputable def ec73979_3284_1_697 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_558 g T p

@[reducible] noncomputable def ec73979_3284_1_698 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_531 g T p

@[reducible] noncomputable def ec73979_3284_1_701 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_544 g T p

@[reducible] noncomputable def ec73979_3284_1_703 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_608 g T p

@[reducible] noncomputable def ec73979_3284_1_704 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_589 g T p

@[reducible] noncomputable def ec73979_3284_1_705 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_523 g T p

@[reducible] noncomputable def ec73979_3284_1_706 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_576 g T p

@[reducible] noncomputable def ec73979_3284_1_707 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_553 g T p

@[reducible] noncomputable def ec73979_3284_1_708 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_568 g T p

@[reducible] noncomputable def ec73979_3284_1_710 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_548 g T p

@[reducible] noncomputable def ec73979_3284_1_711 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_596 g T p

@[reducible] noncomputable def ec73979_3284_1_713 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_613 g T p

@[reducible] noncomputable def ec73979_3284_1_714 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_600 g T p

@[reducible] noncomputable def ec73979_3284_1_715 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_571 g T p

@[reducible] noncomputable def ec73979_3284_1_716 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_598 g T p

@[reducible] noncomputable def ec73979_3284_1_717 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_512 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_719 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) ↦ ec73979_3284_1_624 g ι ec_h0 z star T p

@[reducible] noncomputable def ec73979_3284_1_721 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_505 g p (ec73979_3284_1_718 p hp)

@[reducible] noncomputable def ec73979_3284_1_722 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → Mul.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @MulOne.toMul.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_723 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → {β : Type} → {γ : outParam.{2} Type} → [self : HMul.{0, 0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) β γ] → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → β → γ :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @HMul.hMul.{0, 0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_724 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → NPow.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @Monoid.toNPow.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_727 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [Mul.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → HMul.{0, 0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @instHMul.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_728 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → MulOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @MulZeroOneClass.toMulOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_730 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : MulOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @MulOneClass.toMulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_731 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [NPow.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → Pow.{0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @NPow.toPow.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_732 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → One.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @MulOne.toOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_733 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → MulOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @Monoid.toMulOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_734 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [One.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → OfNat.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @One.toOfNat1.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_735 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_737 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [Pow.{0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Nat] → HPow.{0, 0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Nat (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @instHPow.{0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Nat

@[reducible] noncomputable def ec73979_3284_1_739 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → CommSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_518 g p (ec73979_3284_1_718 p hp) (ec73979_3284_1_124 g)

@[reducible] noncomputable def ec73979_3284_1_740 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : OfNat.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (nat_lit 1)] → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @OfNat.ofNat.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_742 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_721 g p hp (ec73979_3284_1_664 g p)

@[reducible] noncomputable def ec73979_3284_1_743 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_721 g p hp (ec73979_3284_1_655 g p)

@[reducible] noncomputable def ec73979_3284_1_744 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → CommMonoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @CommRing.toCommMonoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_677 g p)

@[reducible] noncomputable def ec73979_3284_1_745 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_517 g p (ec73979_3284_1_720 p hp) (ec73979_3284_1_150 g)

@[reducible] noncomputable def ec73979_3284_1_746 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_519 g p (ec73979_3284_1_720 p hp) (ec73979_3284_1_156 g)

@[reducible] noncomputable def ec73979_3284_1_747 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_522 g p (ec73979_3284_1_720 p hp) (ec73979_3284_1_130 g)

@[reducible] noncomputable def ec73979_3284_1_748 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_742 g p hp (ec73979_3284_1_644 g p)

@[reducible] noncomputable def ec73979_3284_1_750 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_743 g p hp (ec73979_3284_1_665 g p)

@[reducible] noncomputable def ec73979_3284_1_752 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_742 g p hp (ec73979_3284_1_684 g T p)

@[reducible] noncomputable def ec73979_3284_1_753 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_742 g p hp (ec73979_3284_1_555 g T p)

@[reducible] noncomputable def ec73979_3284_1_754 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → One.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @AddMonoidAlgebra.zero.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_145 g)

@[reducible] noncomputable def ec73979_3284_1_755 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_743 g p hp (ec73979_3284_1_695 g T p)

@[reducible] noncomputable def ec73979_3284_1_756 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_503 p (@ec73979_3284_1_484 p (@ec73979_3284_1_493 p (@ec73979_3284_1_490 p (ec73979_3284_1_720 p hp))))

@[reducible] noncomputable def ec73979_3284_1_757 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_530 g p (@ec73979_3284_1_533 g p (@ec73979_3284_1_528 g p (@ec73979_3284_1_524 g p (@ec73979_3284_1_520 g p hp (ZMod.commRing p)))))

@[reducible] noncomputable def ec73979_3284_1_758 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p hp))) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p hp))) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_513 g p hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (ec73979_3284_1_509 g ι ec_h1 z)

@[reducible] noncomputable def ec73979_3284_1_760 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : HPow.{0, 0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Nat (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @HPow.hPow.{0, 0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Nat (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_761 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @CommSemiring.toSemiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_739 g p hp)

@[reducible] noncomputable def ec73979_3284_1_762 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_540 g p (ec73979_3284_1_720 p hp) (@ec73979_3284_1_489 p (@ec73979_3284_1_497 p (@ec73979_3284_1_492 p (ec73979_3284_1_654 p hp)))) (ec73979_3284_1_217 g)

@[reducible] noncomputable def ec73979_3284_1_763 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_565 g p (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_657 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_615 g p) (ec73979_3284_1_623 g p)

@[reducible] noncomputable def ec73979_3284_1_764 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) (i : ι) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_757 g p hp (z i t)

@[reducible] noncomputable def ec73979_3284_1_765 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_764 g ι z p hp star

@[reducible] noncomputable def ec73979_3284_1_766 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @CommMonoid.toMonoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_744 g p hp)

@[reducible] noncomputable def ec73979_3284_1_767 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @NonAssocSemiring.toMulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_746 g p hp)

@[reducible] noncomputable def ec73979_3284_1_768 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @Semiring.toMonoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_747 g p hp)

@[reducible] noncomputable def ec73979_3284_1_769 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_637 g p (ec73979_3284_1_765 g ι z star p hp)

@[reducible] noncomputable def ec73979_3284_1_770 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_638 g p (ec73979_3284_1_637 g p fun (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_757 g p hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))

@[reducible] noncomputable def ec73979_3284_1_771 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → [self : HMul.{0, 0, 0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))] → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_723 g p hp (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp))

@[reducible] noncomputable def ec73979_3284_1_772 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_638 g p (ec73979_3284_1_769 g ι z star p hp)

@[reducible] noncomputable def ec73979_3284_1_773 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_630 g p (@ec73979_3284_1_564 g p hp (ec73979_3284_1_765 g ι z star p hp))

@[reducible] noncomputable def ec73979_3284_1_774 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_728 g p hp (@instMulZeroOneClassOfSemiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_747 g p hp))

@[reducible] noncomputable def ec73979_3284_1_775 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_740 g p hp (@ec73979_3284_1_734 g p hp (ec73979_3284_1_754 g p hp))

@[reducible] noncomputable def ec73979_3284_1_776 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_730 g p hp (ec73979_3284_1_774 g p hp)

@[reducible] noncomputable def ec73979_3284_1_777 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_723 g p hp (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_657 g p (ec73979_3284_1_508 p)) (@ec73979_3284_1_727 g p hp (ec73979_3284_1_745 g p hp))

@[reducible] noncomputable def ec73979_3284_1_778 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_735 g p hp fun (U : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_758 g ι ec_h1 z p hp F U

@[reducible] noncomputable def ec73979_3284_1_779 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_96 g (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)

@[reducible] noncomputable def ec73979_3284_1_780 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_739 g p hp)) (@AddMonoidAlgebra.algebra.{0, 0, 0} Int Int (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int.instCommSemiring (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Algebra.id.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat Nat.instAddMonoid)) (ec73979_3284_1_762 g p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @MvPolynomial.aeval.{0, 0, 0} Int (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (ec73979_3284_1_739 g p hp) (ec73979_3284_1_762 g p hp) fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @ec73979_3284_1_543 g p (ec73979_3284_1_718 p hp) (@Prod.mk.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) i (@OfNat.ofNat.{0} (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) (nat_lit 0) (@Fin.instOfNat (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.nz g) (nat_lit 0))))

@[reducible] noncomputable def ec73979_3284_1_781 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_740 g p hp (@ec73979_3284_1_734 g p hp (@ec73979_3284_1_732 g p hp (@ec73979_3284_1_730 g p hp (@ec73979_3284_1_733 g p hp (ec73979_3284_1_768 g p hp)))))

@[reducible] noncomputable def ec73979_3284_1_782 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @HPow.hPow.{0, 0, 0} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) Nat (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_747 g p hp)))))

@[reducible] noncomputable def ec73979_3284_1_783 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_760 g p hp (@ec73979_3284_1_737 g p hp (@ec73979_3284_1_731 g p hp (@ec73979_3284_1_724 g p hp (ec73979_3284_1_768 g p hp))))

@[reducible] noncomputable def ec73979_3284_1_784 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_760 g p hp (@ec73979_3284_1_737 g p hp (@ec73979_3284_1_731 g p hp (@ec73979_3284_1_724 g p hp (ec73979_3284_1_766 g p hp))))

@[reducible] noncomputable def ec73979_3284_1_785 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_771 g p hp (@ec73979_3284_1_727 g p hp (@ec73979_3284_1_722 g p hp (@ec73979_3284_1_730 g p hp (@ec73979_3284_1_733 g p hp (ec73979_3284_1_766 g p hp)))))

@[reducible] noncomputable def ec73979_3284_1_786 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @DFunLike.coe.{1, 1, 1} (@ec73979_3284_1_107 g (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) ↦ @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_779 g p hp) (ec73979_3284_1_780 g p hp)

@[reducible] noncomputable def ec73979_3284_1_787 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_786 g p hp (ec73979_3284_1_259 g)

@[reducible] noncomputable def ec73979_3284_1_788 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_786 g p hp (ec73979_3284_1_108 g)

@[reducible] noncomputable def ec73979_3284_1_789 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_783 g p hp (ec73979_3284_1_788 g p hp)

@[reducible] noncomputable def ec73979_3284_1_790 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_789 g p hp (ec73979_3284_1_632 g p)

@[reducible] noncomputable def ec73979_3284_1_791 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_777 g p hp (ec73979_3284_1_783 g p hp (ec73979_3284_1_786 g p hp (ec73979_3284_1_104 g)) (ec73979_3284_1_683 g T p))

@[reducible] noncomputable def ec73979_3284_1_792 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_777 g p hp (ec73979_3284_1_789 g p hp (ec73979_3284_1_683 g T p))

@[reducible] noncomputable def ec73979_3284_1_793 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @HMul.hMul.{0, 0, 0} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (@instHMul.{0} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (ec73979_3284_1_745 g p hp)) (ec73979_3284_1_782 g p hp (ec73979_3284_1_786 g p hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g)) (ec73979_3284_1_632 g p))

@[reducible] noncomputable def ec73979_3284_1_794 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_783 g p hp (ec73979_3284_1_790 g p hp) T

@[reducible] noncomputable def ec73979_3284_1_796 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_665 g p

@[reducible] noncomputable def ec73979_3284_1_799 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_656 g p

@[reducible] noncomputable def ec73979_3284_1_800 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_667 g p

@[reducible] noncomputable def ec73979_3284_1_801 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_651 g p

@[reducible] noncomputable def ec73979_3284_1_802 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_635 g p

@[reducible] noncomputable def ec73979_3284_1_803 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_650 g p

@[reducible] noncomputable def ec73979_3284_1_804 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_644 g p

@[reducible] noncomputable def ec73979_3284_1_805 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_638 g p

@[reducible] noncomputable def ec73979_3284_1_808 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_655 g p

@[reducible] noncomputable def ec73979_3284_1_809 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_639 g p

@[reducible] noncomputable def ec73979_3284_1_810 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_664 g p

@[reducible] noncomputable def ec73979_3284_1_812 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_633 g p

@[reducible] noncomputable def ec73979_3284_1_813 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_661 g p

@[reducible] noncomputable def ec73979_3284_1_814 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_662 g p

@[reducible] noncomputable def ec73979_3284_1_815 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_648 g p

@[reducible] noncomputable def ec73979_3284_1_816 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_676 g p

@[reducible] noncomputable def ec73979_3284_1_817 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_718 p hp

@[reducible] noncomputable def ec73979_3284_1_818 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_652 g T

@[reducible] noncomputable def ec73979_3284_1_819 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_671 g p

@[reducible] noncomputable def ec73979_3284_1_821 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_669 g p

@[reducible] noncomputable def ec73979_3284_1_822 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_657 g p

@[reducible] noncomputable def ec73979_3284_1_826 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_642 g p

@[reducible] noncomputable def ec73979_3284_1_827 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_637 g p

@[reducible] noncomputable def ec73979_3284_1_829 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_675 g p

@[reducible] noncomputable def ec73979_3284_1_830 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_756 p hp

@[reducible] noncomputable def ec73979_3284_1_833 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_634 g p

@[reducible] noncomputable def ec73979_3284_1_834 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_640 g p

@[reducible] noncomputable def ec73979_3284_1_836 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_649 g p

@[reducible] noncomputable def ec73979_3284_1_837 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_673 g T

@[reducible] noncomputable def ec73979_3284_1_838 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_641 g p

@[reducible] noncomputable def ec73979_3284_1_840 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_678 g p

@[reducible] noncomputable def ec73979_3284_1_841 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_632 g p

@[reducible] noncomputable def ec73979_3284_1_843 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_647 g p

@[reducible] noncomputable def ec73979_3284_1_845 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Nat → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_636 g p

@[reducible] noncomputable def ec73979_3284_1_846 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_668 g p

@[reducible] noncomputable def ec73979_3284_1_847 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_681 g p

@[reducible] noncomputable def ec73979_3284_1_848 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_643 g T

@[reducible] noncomputable def ec73979_3284_1_851 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_703 g T p

@[reducible] noncomputable def ec73979_3284_1_852 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_689 g T p

@[reducible] noncomputable def ec73979_3284_1_853 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_785 g p hp

@[reducible] noncomputable def ec73979_3284_1_854 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_748 g p hp

@[reducible] noncomputable def ec73979_3284_1_855 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_686 g T p

@[reducible] noncomputable def ec73979_3284_1_857 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_768 g p hp

@[reducible] noncomputable def ec73979_3284_1_858 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_743 g p hp

@[reducible] noncomputable def ec73979_3284_1_859 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_779 g p hp

@[reducible] noncomputable def ec73979_3284_1_860 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_782 g p hp

@[reducible] noncomputable def ec73979_3284_1_861 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_698 g T p

@[reducible] noncomputable def ec73979_3284_1_862 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_707 g T p

@[reducible] noncomputable def ec73979_3284_1_864 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_763 g p hp

@[reducible] noncomputable def ec73979_3284_1_866 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_757 g p hp

@[reducible] noncomputable def ec73979_3284_1_867 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_781 g p hp

@[reducible] noncomputable def ec73979_3284_1_868 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_710 g T p

@[reducible] noncomputable def ec73979_3284_1_869 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_687 g T p

@[reducible] noncomputable def ec73979_3284_1_870 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_789 g p hp

@[reducible] noncomputable def ec73979_3284_1_872 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_793 g p hp

@[reducible] noncomputable def ec73979_3284_1_873 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_690 g T p

@[reducible] noncomputable def ec73979_3284_1_874 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_777 g p hp

@[reducible] noncomputable def ec73979_3284_1_875 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_776 g p hp

@[reducible] noncomputable def ec73979_3284_1_877 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_775 g p hp

@[reducible] noncomputable def ec73979_3284_1_879 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_695 g T p

@[reducible] noncomputable def ec73979_3284_1_880 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_762 g p hp

@[reducible] noncomputable def ec73979_3284_1_881 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_767 g p hp

@[reducible] noncomputable def ec73979_3284_1_882 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_705 g T p

@[reducible] noncomputable def ec73979_3284_1_883 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_716 g T p

@[reducible] noncomputable def ec73979_3284_1_884 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_714 g T p

@[reducible] noncomputable def ec73979_3284_1_885 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_750 g p hp

@[reducible] noncomputable def ec73979_3284_1_886 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_715 g T p

@[reducible] noncomputable def ec73979_3284_1_887 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_688 g T p

@[reducible] noncomputable def ec73979_3284_1_888 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_696 g T p

@[reducible] noncomputable def ec73979_3284_1_889 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_685 g T p

@[reducible] noncomputable def ec73979_3284_1_890 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_683 g T p

@[reducible] noncomputable def ec73979_3284_1_891 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_783 g p hp

@[reducible] noncomputable def ec73979_3284_1_892 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_704 g T p

@[reducible] noncomputable def ec73979_3284_1_893 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_761 g p hp

@[reducible] noncomputable def ec73979_3284_1_894 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_784 g p hp

@[reducible] noncomputable def ec73979_3284_1_895 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_682 g T p

@[reducible] noncomputable def ec73979_3284_1_896 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_790 g p hp

@[reducible] noncomputable def ec73979_3284_1_897 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_684 g T p

@[reducible] noncomputable def ec73979_3284_1_898 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_708 g T p

@[reducible] noncomputable def ec73979_3284_1_899 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_693 g T p

@[reducible] noncomputable def ec73979_3284_1_900 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_697 g T p

@[reducible] noncomputable def ec73979_3284_1_903 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_701 g T p

@[reducible] noncomputable def ec73979_3284_1_905 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_786 g p hp

@[reducible] noncomputable def ec73979_3284_1_906 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_691 g p hp

@[reducible] noncomputable def ec73979_3284_1_907 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_711 g T p

@[reducible] noncomputable def ec73979_3284_1_908 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_787 g p hp

@[reducible] noncomputable def ec73979_3284_1_909 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_706 g T p

@[reducible] noncomputable def ec73979_3284_1_910 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_735 g p hp

@[reducible] noncomputable def ec73979_3284_1_912 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_742 g p hp

@[reducible] noncomputable def ec73979_3284_1_913 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_755 g T p hp

@[reducible] noncomputable def ec73979_3284_1_914 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_752 g T p hp

@[reducible] noncomputable def ec73979_3284_1_915 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_713 g T p F

@[reducible] noncomputable def ec73979_3284_1_916 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_794 g T p hp

@[reducible] noncomputable def ec73979_3284_1_917 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_792 g T p hp

@[reducible] noncomputable def ec73979_3284_1_918 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_717 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_919 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_753 g T p hp

@[reducible] noncomputable def ec73979_3284_1_920 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_791 g T p hp

@[reducible] noncomputable def ec73979_3284_1_921 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_764 g ι z p hp

@[reducible] noncomputable def ec73979_3284_1_922 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ And (ec73979_3284_1_885 g p hp F)

@[reducible] noncomputable def ec73979_3284_1_923 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_772 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_924 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_773 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_925 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_765 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_926 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_923 g ι z star p hp F

@[reducible] noncomputable def ec73979_3284_1_927 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) ↦ ec73979_3284_1_719 g ι ec_h0 z star T p

@[reducible] noncomputable def ec73979_3284_1_928 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p hp))) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_758 g ι ec_h1 z p hp F

@[reducible] noncomputable def ec73979_3284_1_929 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ And (ec73979_3284_1_495 p (ec73979_3284_1_770 g p hp F) (ec73979_3284_1_830 p hp))

@[reducible] noncomputable def ec73979_3284_1_930 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_928 g ι ec_h1 z p hp F U

@[reducible] noncomputable def ec73979_3284_1_931 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_836 g p

@[reducible] noncomputable def ec73979_3284_1_932 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_809 g p

@[reducible] noncomputable def ec73979_3284_1_934 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_815 g p

@[reducible] noncomputable def ec73979_3284_1_935 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_826 g p

@[reducible] noncomputable def ec73979_3284_1_936 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_846 g p

@[reducible] noncomputable def ec73979_3284_1_939 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_827 g p

@[reducible] noncomputable def ec73979_3284_1_942 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_829 g p

@[reducible] noncomputable def ec73979_3284_1_943 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_834 g p

@[reducible] noncomputable def ec73979_3284_1_944 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_796 g p

@[reducible] noncomputable def ec73979_3284_1_945 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_818 g T

@[reducible] noncomputable def ec73979_3284_1_946 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_847 g p

@[reducible] noncomputable def ec73979_3284_1_947 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_838 g p

@[reducible] noncomputable def ec73979_3284_1_949 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_801 g p

@[reducible] noncomputable def ec73979_3284_1_950 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_843 g p

@[reducible] noncomputable def ec73979_3284_1_951 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_812 g p

@[reducible] noncomputable def ec73979_3284_1_952 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_822 g p

@[reducible] noncomputable def ec73979_3284_1_953 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_802 g p

@[reducible] noncomputable def ec73979_3284_1_954 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_819 g p

@[reducible] noncomputable def ec73979_3284_1_958 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_816 g p

@[reducible] noncomputable def ec73979_3284_1_959 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_803 g p

@[reducible] noncomputable def ec73979_3284_1_960 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_799 g p

@[reducible] noncomputable def ec73979_3284_1_961 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_833 g p

@[reducible] noncomputable def ec73979_3284_1_962 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_821 g p

@[reducible] noncomputable def ec73979_3284_1_963 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_805 g p

@[reducible] noncomputable def ec73979_3284_1_968 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_840 g p

@[reducible] noncomputable def ec73979_3284_1_969 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_837 g T

@[reducible] noncomputable def ec73979_3284_1_970 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_804 g p

@[reducible] noncomputable def ec73979_3284_1_971 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_841 g p

@[reducible] noncomputable def ec73979_3284_1_972 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_813 g p

@[reducible] noncomputable def ec73979_3284_1_973 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_810 g p

@[reducible] noncomputable def ec73979_3284_1_975 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_800 g p

@[reducible] noncomputable def ec73979_3284_1_977 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_848 g T

@[reducible] noncomputable def ec73979_3284_1_978 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_808 g p

@[reducible] noncomputable def ec73979_3284_1_984 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_903 g T p

@[reducible] noncomputable def ec73979_3284_1_986 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_890 g T p

@[reducible] noncomputable def ec73979_3284_1_987 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_908 g p hp

@[reducible] noncomputable def ec73979_3284_1_988 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_875 g p hp

@[reducible] noncomputable def ec73979_3284_1_990 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_896 g p hp

@[reducible] noncomputable def ec73979_3284_1_991 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_874 g p hp

@[reducible] noncomputable def ec73979_3284_1_992 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_906 g p hp

@[reducible] noncomputable def ec73979_3284_1_993 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_912 g p hp

@[reducible] noncomputable def ec73979_3284_1_994 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_882 g T p

@[reducible] noncomputable def ec73979_3284_1_995 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_900 g T p

@[reducible] noncomputable def ec73979_3284_1_996 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_879 g T p

@[reducible] noncomputable def ec73979_3284_1_997 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_895 g T p

@[reducible] noncomputable def ec73979_3284_1_998 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_886 g T p

@[reducible] noncomputable def ec73979_3284_1_1000 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_891 g p hp

@[reducible] noncomputable def ec73979_3284_1_1001 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_861 g T p

@[reducible] noncomputable def ec73979_3284_1_1002 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_880 g p hp

@[reducible] noncomputable def ec73979_3284_1_1003 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_907 g T p

@[reducible] noncomputable def ec73979_3284_1_1004 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_866 g p hp

@[reducible] noncomputable def ec73979_3284_1_1005 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_877 g p hp

@[reducible] noncomputable def ec73979_3284_1_1006 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_851 g T p

@[reducible] noncomputable def ec73979_3284_1_1007 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_852 g T p

@[reducible] noncomputable def ec73979_3284_1_1008 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_869 g T p

@[reducible] noncomputable def ec73979_3284_1_1009 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_858 g p hp

@[reducible] noncomputable def ec73979_3284_1_1010 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_868 g T p

@[reducible] noncomputable def ec73979_3284_1_1011 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_909 g T p

@[reducible] noncomputable def ec73979_3284_1_1012 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_910 g p hp

@[reducible] noncomputable def ec73979_3284_1_1014 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_899 g T p

@[reducible] noncomputable def ec73979_3284_1_1015 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_887 g T p

@[reducible] noncomputable def ec73979_3284_1_1016 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_884 g T p

@[reducible] noncomputable def ec73979_3284_1_1018 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_894 g p hp

@[reducible] noncomputable def ec73979_3284_1_1020 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_870 g p hp

@[reducible] noncomputable def ec73979_3284_1_1021 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_857 g p hp

@[reducible] noncomputable def ec73979_3284_1_1022 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_885 g p hp

@[reducible] noncomputable def ec73979_3284_1_1024 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_893 g p hp

@[reducible] noncomputable def ec73979_3284_1_1025 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_873 g T p

@[reducible] noncomputable def ec73979_3284_1_1026 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_853 g p hp

@[reducible] noncomputable def ec73979_3284_1_1027 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_855 g T p

@[reducible] noncomputable def ec73979_3284_1_1029 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_881 g p hp

@[reducible] noncomputable def ec73979_3284_1_1030 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_892 g T p

@[reducible] noncomputable def ec73979_3284_1_1031 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_883 g T p

@[reducible] noncomputable def ec73979_3284_1_1032 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_898 g T p

@[reducible] noncomputable def ec73979_3284_1_1033 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_862 g T p

@[reducible] noncomputable def ec73979_3284_1_1034 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_888 g T p

@[reducible] noncomputable def ec73979_3284_1_1035 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_889 g T p

@[reducible] noncomputable def ec73979_3284_1_1036 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_905 g p hp

@[reducible] noncomputable def ec73979_3284_1_1038 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_897 g T p

@[reducible] noncomputable def ec73979_3284_1_1041 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_859 g p hp

@[reducible] noncomputable def ec73979_3284_1_1042 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_867 g p hp

@[reducible] noncomputable def ec73979_3284_1_1043 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_913 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1044 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_914 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1045 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_917 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1046 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_916 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1047 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_920 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1048 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_918 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_1049 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_864 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1050 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_919 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1051 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_921 g ι z p hp

@[reducible] noncomputable def ec73979_3284_1_1052 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_860 g p hp U T

@[reducible] noncomputable def ec73979_3284_1_1053 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1000 g p hp U T

@[reducible] noncomputable def ec73979_3284_1_1054 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_923 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_1055 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_925 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_1056 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_926 g ι z star p hp F

@[reducible] noncomputable def ec73979_3284_1_1057 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) ↦ ec73979_3284_1_927 g ι ec_h0 z star T p

@[reducible] noncomputable def ec73979_3284_1_1058 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_845 g p (ec73979_3284_1_1049 g p hp U) T

@[reducible] noncomputable def ec73979_3284_1_1059 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_915 g T p hp F (ec73979_3284_1_814 g p U)

@[reducible] noncomputable def ec73979_3284_1_1060 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1045 g T p hp (ec73979_3284_1_1052 g T p hp U)

@[reducible] noncomputable def ec73979_3284_1_1061 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1054 g ι z star p hp (ec73979_3284_1_1049 g p hp U)

@[reducible] noncomputable def ec73979_3284_1_1062 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1018 g p hp (ec73979_3284_1_1026 g p hp (ec73979_3284_1_990 g p hp) U) T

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

@[reducible] noncomputable def ec24948_3334_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a

@[reducible] noncomputable def ec24948_3334_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


