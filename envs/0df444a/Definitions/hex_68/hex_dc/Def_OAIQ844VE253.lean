-- Prove2me | Definitions.hex_68.hex_dc.Def_OAIQ844VE253
-- name    : OAIQ844VE253
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:16:14.083079+00:00
-- url     : https://prove2.me/theorems/68dce89e-e455-5102-af03-65dc5692d4f4
-- title:
--   Definitions bundle OAIQ844VE253 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 528 declarations of OpenAI's Lean: 378 definitions and 150 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_248`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_252`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_29`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_31`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_311`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_312` and 338 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE235`, `OAIQ844VE236`, `OAIQ844VE237`, `OAIQ844VE238`, `OAIQ844VE239` and `OAIQ844VE243` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE266`, `OAIQ844VE267`, `OAIQ844VE268`, `OAIQ844VE269` and `OAIQ844VE270`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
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
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a4.hex_6c.Def_OAIQ844VE235
import Definitions.hex_17.hex_d4.Def_OAIQ844VE236
import Definitions.hex_c2.hex_0b.Def_OAIQ844VE237
import Definitions.hex_2e.hex_fa.Def_OAIQ844VE238
import Definitions.hex_9e.hex_0d.Def_OAIQ844VE239
import Definitions.hex_f9.hex_4f.Def_OAIQ844VE243

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_194 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f g : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' g → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) D D') (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) E E') (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instHMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instMul.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_5836_1_66 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAdd.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_5836_1_66 B K H a))) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) f g) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.mul (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_449 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @MulHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0))))) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_318 B K H a p ec_h0))) (ec73929_5836_1_397 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @NonUnitalAlgSemiHomClass.toMulHomClass.{0, 0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (ZMod p) (ZMod p) (ec73929_5836_1_137 p ec_h0) (ec73929_5836_1_137 p ec_h0) (ec73929_5836_1_17 p (ec73929_5836_1_2 p (ec73929_5836_1_42 p (ec73929_5836_1_137 p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0))) (ec73929_5836_1_318 B K H a p ec_h0) (@ec73929_5836_1_50 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_122 p ec_h0) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0)) (@ec73929_5836_1_26 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0))) (@ec73929_5836_1_50 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_122 p ec_h0) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_249 B K H a p ec_h0)) (@ec73929_5836_1_26 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0))) (ec73929_5836_1_397 B K H a p ec_h0) (@AlgHom.instNonUnitalAlgHomClassOfAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (ZMod p) (ec73929_5836_1_103 p ec_h0) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0) (ec73929_5836_1_397 B K H a p ec_h0) (@ec73929_5836_1_8 p (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)))

omit g [Fact p.Prime] in
theorem ec73929_5836_1_499 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f g : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' g → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) D D') (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) E E') (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instHMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instMul.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_5836_1_66 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAdd.{0, 0} (Prod.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (Fin (ec73929_5836_1_66 B K H a))) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) f g) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_5836_1_194 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_5836_1_525 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @MulHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_103 p ec_h0) (ec73929_5836_1_253 B K H a p ec_h0) (ec73929_5836_1_249 B K H a p ec_h0) (ec73929_5836_1_295 B K H a p ec_h0) (ec73929_5836_1_289 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_253 B K H a p ec_h0))))) (@Distrib.toMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) (ec73929_5836_1_318 B K H a p ec_h0))) (ec73929_5836_1_397 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_449 B K H a p ec_h0

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec56481_1645_1_78 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_le g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_pos g)

theorem ec56481_1645_1_79 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_pos g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_le g)

theorem ec56481_1645_1_400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_212 g).1 (ec56481_1645_1_182 g).1 (ec56481_1645_1_79 g)

theorem ec56481_1645_1_479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_183 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_212 g).2.2.2.2.2.2.2.2.2.2.1 (ec56481_1645_1_400 g)

theorem ec56481_1645_1_498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_119 g).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_pos g) ((ec56481_1645_1_97 g).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1645_1_285 g) (ec56481_1645_1_82 g) (ec56481_1645_1_287 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.tower_big g)))

theorem ec56481_1645_1_521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_104 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_119 g).2.2.2.2.2.2.2.2.2.2.1 (ec56481_1645_1_498 g)

theorem ec56481_1645_1_798 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_455 ec56481_1645_1_323) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_794 g ℓ (ec56481_1645_1_479 g)

theorem ec56481_1645_1_805 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_530) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_530 Bool.false (nat_lit 1638399) (ec56481_1645_1_798 g ℓ)

theorem ec56481_1645_1_815 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_516 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_534 ec56481_1645_1_516) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_534 ec56481_1645_1_516 Bool.false Bool.false (ec56481_1645_1_805 g ℓ)

theorem ec56481_1645_1_863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_296 ec56481_1645_1_440) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_862 g ℓ ((ec56481_1645_1_213 g).2.2.2.2.2.2.2.2.2.2.1 ((ec56481_1645_1_213 g).1 (ec56481_1645_1_185 g).1 (ec56481_1645_1_79 g)))

theorem ec56481_1645_1_874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_513) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_513 Bool.false (nat_lit 1638399) (ec56481_1645_1_863 g ℓ)

theorem ec56481_1645_1_950 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_494 ec56481_1645_1_370) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_949 g (ec56481_1645_1_479 g)

theorem ec56481_1645_1_958 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_555) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_555 Bool.false (nat_lit 1638399) (ec56481_1645_1_950 g)

theorem ec56481_1645_1_965 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_558 ec56481_1645_1_587) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_558 ec56481_1645_1_587 Bool.false Bool.false (ec56481_1645_1_958 g)

theorem ec56481_1645_1_967 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_292 ec56481_1645_1_367) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_966 g (ec56481_1645_1_78 g)

theorem ec56481_1645_1_973 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_469) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_469 Bool.false (nat_lit 1638399) (ec56481_1645_1_967 g)

theorem ec56481_1645_1_978 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_546 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_477 ec56481_1645_1_546) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_477 ec56481_1645_1_546 Bool.false Bool.true (ec56481_1645_1_973 g)

theorem ec56481_1645_1_1000 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_309 ec56481_1645_1_366) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_999 g ℓ (ec56481_1645_1_78 g)

theorem ec56481_1645_1_1004 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_473) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_473 Bool.false (nat_lit 1638399) (ec56481_1645_1_1000 g ℓ)

theorem ec56481_1645_1_1007 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_496 ec56481_1645_1_369) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1005 g ℓ (ec56481_1645_1_479 g)

theorem ec56481_1645_1_1013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_534 ec56481_1645_1_516) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_815 g ℓ (ec56481_1645_1_889 g ℓ)

theorem ec56481_1645_1_1014 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_556) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_556 Bool.false (nat_lit 1638399) (ec56481_1645_1_1007 g ℓ)

theorem ec56481_1645_1_1019 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_585 ec56481_1645_1_572) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_585 ec56481_1645_1_572 Bool.false Bool.false (ec56481_1645_1_1013 g ℓ)

theorem ec56481_1645_1_1023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_557 ec56481_1645_1_593) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_557 ec56481_1645_1_593 Bool.false Bool.false (ec56481_1645_1_1014 g ℓ)

theorem ec56481_1645_1_1038 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_345 ec56481_1645_1_472) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1031 g ((ec56481_1645_1_162 g).2.2.2.2.2.2.2.2.2.2.1 ((ec56481_1645_1_162 g).1 (ec56481_1645_1_686 g) (ec56481_1645_1_498 g)))

theorem ec56481_1645_1_1042 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_541) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_541 Bool.false (nat_lit 1638399) (ec56481_1645_1_1038 g)

theorem ec56481_1645_1_1045 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_409 ec56481_1645_1_518) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_925 g ℓ (ec56481_1645_1_874 g ℓ)

theorem ec56481_1645_1_1080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_261 ec56481_1645_1_436) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1078 g (ec56481_1645_1_521 g)

theorem ec56481_1645_1_1081 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_508) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_508 Bool.false (nat_lit 1638399) (ec56481_1645_1_1080 g)

theorem ec56481_1645_1_1083 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_544 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_509 ec56481_1645_1_544) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_509 ec56481_1645_1_544 Bool.false Bool.false (ec56481_1645_1_1081 g)

theorem ec56481_1645_1_1089 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_274 ec56481_1645_1_444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1088 g ℓ (ec56481_1645_1_521 g)

theorem ec56481_1645_1_1090 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_515) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_515 Bool.false (nat_lit 1638399) (ec56481_1645_1_1089 g ℓ)

theorem ec56481_1645_1_1091 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_566 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_519 ec56481_1645_1_566) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_519 ec56481_1645_1_566 Bool.false Bool.false (ec56481_1645_1_1090 g ℓ)

theorem ec56481_1645_1_1095 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_487 ec56481_1645_1_481) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_997 g ℓ (ec56481_1645_1_1004 g ℓ)

theorem ec56481_1645_1_1097 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_477 ec56481_1645_1_546) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_978 g (ec56481_1645_1_1033 g)

theorem ec56481_1645_1_1098 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_612 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_583 ec56481_1645_1_612) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_583 ec56481_1645_1_612 Bool.true Bool.false (ec56481_1645_1_1097 g)

theorem ec56481_1645_1_1100 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_554 ec56481_1645_1_570) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_977 g ℓ (ec56481_1645_1_1045 g ℓ)

theorem ec56481_1645_1_1103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_603 ec56481_1645_1_614) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_603 ec56481_1645_1_614 Bool.false Bool.false (ec56481_1645_1_1100 g ℓ)

theorem ec56481_1645_1_1113 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_509 ec56481_1645_1_544) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1083 g (ec56481_1645_1_1042 g)

theorem ec56481_1645_1_1114 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_476 ec56481_1645_1_575) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1022 g ℓ (ec56481_1645_1_1095 g ℓ)

theorem ec56481_1645_1_1117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_558 ec56481_1645_1_587) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_965 g (ec56481_1645_1_1113 g)

theorem ec56481_1645_1_1124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_576 ec56481_1645_1_592) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1096 g ℓ (ec56481_1645_1_1114 g ℓ)

theorem ec56481_1645_1_1127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_662 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_634 ec56481_1645_1_662) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_634 ec56481_1645_1_662 Bool.false Bool.true (ec56481_1645_1_1124 g ℓ)

theorem ec56481_1645_1_1128 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_583 ec56481_1645_1_612) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1098 g (ec56481_1645_1_1117 g)

theorem ec56481_1645_1_1131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_607 ec56481_1645_1_647) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1116 g (ec56481_1645_1_1128 g)

theorem ec56481_1645_1_1134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1130 g (ec56481_1645_1_1131 g)

theorem ec56481_1645_1_1135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_1645_1_327 g) (ec56481_1645_1_247 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1051 g (ec56481_1645_1_1134 g)

theorem ec56481_1645_1_1136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec56481_1645_1_233 g) (ec56481_1645_1_194 g) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec56481_1645_1_233 g) (ec56481_1645_1_194 g)) (ec56481_1645_1_247 g) (ec56481_1645_1_327 g) (ec56481_1645_1_277 g (ec56481_1645_1_172 g) (ec56481_1645_1_400 g)) (ec56481_1645_1_1135 g)

theorem ec56481_1645_1_1137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_1645_1_194 g) (ec56481_1645_1_233 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec56481_1645_1_233 g) (ec56481_1645_1_194 g) (ec56481_1645_1_1136 g)

theorem ec56481_1645_1_1138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_525 g ℓ) (Nat.add ec56481_1645_1_113 ec56481_1645_1_114) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_531 g ℓ (ec56481_1645_1_194 g) (ec56481_1645_1_233 g) ec56481_1645_1_113 ec56481_1645_1_114 (ec56481_1645_1_532 g ℓ (ec56481_1645_1_172 g) ec56481_1645_1_102 (nat_lit 2) (ec56481_1645_1_527 g ℓ ec56481_1645_1_3 (ec56481_1645_1_172 g) (ec56481_1645_1_135 g ℓ) (ec56481_1645_1_642 g ℓ))) (ec56481_1645_1_641 g ℓ) (ec56481_1645_1_1137 g)

theorem ec56481_1645_1_1139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_525 g ℓ) (Nat.add ec56481_1645_1_269 ec56481_1645_1_176) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_528 g ℓ ec56481_1645_1_269 ec56481_1645_1_176 Bool.false Bool.true (ec56481_1645_1_529 g ℓ ec56481_1645_1_250 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_1645_1_525 g ℓ) (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_273 g ℓ) ec56481_1645_1_124 ec56481_1645_1_158 (ec56481_1645_1_527 g ℓ ec56481_1645_1_54 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_439 g ℓ) (ec56481_1645_1_524 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1645_1_525 g ℓ) (ec56481_1645_1_110 g ℓ) (ec56481_1645_1_172 g) ec56481_1645_1_93 ec56481_1645_1_106 (ec56481_1645_1_523 g ℓ (nat_lit 1) (ec56481_1645_1_110 g ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec56481_1645_1_665 g ℓ)) (ec56481_1645_1_523 g ℓ ec56481_1645_1_3 (ec56481_1645_1_172 g) (ec56481_1645_1_135 g ℓ) (ec56481_1645_1_642 g ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_187 g ℓ) (ec56481_1645_1_169 g ℓ) (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_273 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec56481_1645_1_240 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_44 ℓ) (ec56481_1645_1_144 g) (ec56481_1645_1_110 g ℓ) (ec56481_1645_1_172 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec56481_1645_1_110 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec56481_1645_1_172 g))) (ec56481_1645_1_164 g ℓ)))) (ec56481_1645_1_1138 g ℓ)

theorem ec56481_1645_1_1159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), Not (ec56481_1645_1_11 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_233 g)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1645_1_1146 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (h : Not (ec56481_1645_1_11 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_233 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1645_1_233 g) (ec56481_1645_1_1146 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1645_1_233 g) (ec56481_1645_1_400 g)) (ec56481_1645_1_1158 g ℓ h)

theorem ec56481_1645_1_1160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → Not (ec56481_1645_1_11 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_233 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (hi : @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (h : Not (ec56481_1645_1_11 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_233 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) (Nat.add ec56481_1645_1_633 ec56481_1645_1_680) (ec56481_1645_1_1120 g ℓ (ec56481_1645_1_1103 g ℓ (ec56481_1645_1_1019 g ℓ (ec56481_1645_1_626 g ℓ ec56481_1645_1_432 ec56481_1645_1_504 Bool.false Bool.false (ec56481_1645_1_1152 g ℓ ec56481_1645_1_427 Bool.false (nat_lit 1638399) (ec56481_1645_1_801 g ℓ (ec56481_1645_1_36 (nat_lit 0) (ec56481_1645_1_44 ℓ) (ec56481_1645_1_231 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec56481_1645_1_55 (ec56481_1645_1_398 g ℓ) (Nat.add ec56481_1645_1_206 ec56481_1645_1_203) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1645_1_44 ℓ) (nat_lit 0) (ec56481_1645_1_66 ec56481_1645_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec56481_1645_1_1149 g ℓ)) (ec56481_1645_1_1141 g ℓ ec56481_1645_1_30 (ec56481_1645_1_44 ℓ) (ec56481_1645_1_1147 g ℓ) (ec56481_1645_1_1156 g ℓ)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec56481_1645_1_1153 g ℓ ec56481_1645_1_206 ec56481_1645_1_203 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_1645_1_1149 g ℓ) (ec56481_1645_1_1154 g ℓ) (ec56481_1645_1_169 g ℓ) ec56481_1645_1_84 ec56481_1645_1_147 (ec56481_1645_1_1141 g ℓ ec56481_1645_1_7 (ec56481_1645_1_1154 g ℓ) (ec56481_1645_1_165 g) (ec56481_1645_1_1148 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1645_1_1149 g ℓ) (ec56481_1645_1_44 ℓ) (ec56481_1645_1_144 g) ec56481_1645_1_107 ec56481_1645_1_70 (ec56481_1645_1_1157 g ℓ ec56481_1645_1_30 (ec56481_1645_1_44 ℓ) (ec56481_1645_1_1147 g ℓ) (ec56481_1645_1_1156 g ℓ)) (ec56481_1645_1_1144 g ℓ)) (ec56481_1645_1_164 g ℓ)) (ec56481_1645_1_1153 g ℓ ec56481_1645_1_83 ec56481_1645_1_151 Bool.true Bool.true (ec56481_1645_1_1142 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1645_1_144 g) (nat_lit 0) ec56481_1645_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_1645_1_1149 g ℓ)) (ec56481_1645_1_1144 g ℓ) (ec56481_1645_1_498 g)) (ec56481_1645_1_1142 g ℓ (ec56481_1645_1_153 g) (ec56481_1645_1_1154 g ℓ) ec56481_1645_1_95 ec56481_1645_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1645_1_1149 g ℓ) (ec56481_1645_1_144 g) ec56481_1645_1_67 (nat_lit 2) (ec56481_1645_1_1141 g ℓ (nat_lit 1) (ec56481_1645_1_144 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec56481_1645_1_594 g ℓ))) (ec56481_1645_1_1157 g ℓ ec56481_1645_1_7 (ec56481_1645_1_1154 g ℓ) (ec56481_1645_1_165 g) (ec56481_1645_1_1148 g ℓ)) (ec56481_1645_1_1140 g ℓ (ec56481_1645_1_153 g) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec56481_1645_1_1143 g ℓ (ec56481_1645_1_153 g)) (ec56481_1645_1_199 g ℓ) (ec56481_1645_1_290 g) (ec56481_1645_1_46 (ec56481_1645_1_1154 g ℓ) (ec56481_1645_1_144 g) (ec56481_1645_1_1140 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec56481_1645_1_1143 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec56481_1645_1_1146 g ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec56481_1645_1_1155 g ℓ).1 (ec56481_1645_1_687 g)) (ec56481_1645_1_1159 g ℓ h)))) (ec56481_1645_1_1077 g ℓ (ec56481_1645_1_1133 g ℓ (ec56481_1645_1_1127 g ℓ (ec56481_1645_1_671 g ℓ ec56481_1645_1_588 ec56481_1645_1_617 Bool.true Bool.false (ec56481_1645_1_1067 g ℓ (ec56481_1645_1_1150 g ℓ ec56481_1645_1_502 Bool.true (nat_lit 1638399) (ec56481_1645_1_890 g ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec56481_1645_1_233 g) (ec56481_1645_1_1146 g ℓ) (ec56481_1645_1_1158 g ℓ h) (ec56481_1645_1_400 g))))) (ec56481_1645_1_1023 g ℓ (ec56481_1645_1_1091 g ℓ (ec56481_1645_1_1150 g ℓ ec56481_1645_1_565 Bool.false (nat_lit 1638399) (ec56481_1645_1_929 g ℓ ((ec56481_1645_1_1155 g ℓ).2.2.2.2.2.1 (ec56481_1645_1_1159 g ℓ h)))))))))))))))) hi))) (ec56481_1645_1_1152 g ℓ ec56481_1645_1_499 Bool.false (nat_lit 1638399) (ec56481_1645_1_948 g ℓ (ec56481_1645_1_277 g (ec56481_1645_1_1151 g ℓ) (ec56481_1645_1_400 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec56481_1645_1_68 (ec56481_1645_1_514 g ℓ) (Nat.add ec56481_1645_1_211 ec56481_1645_1_395) (ec56481_1645_1_233 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec56481_1645_1_1151 g ℓ)) ec56481_1645_1_114 (Nat.mul (nat_lit 2) ec56481_1645_1_89) (ec56481_1645_1_641 g ℓ) (ec56481_1645_1_532 g ℓ (ec56481_1645_1_1151 g ℓ) ec56481_1645_1_89 (nat_lit 2) (ec56481_1645_1_1145 g ℓ (nat_lit 1) (ec56481_1645_1_1151 g ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec56481_1645_1_665 g ℓ))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec56481_1645_1_528 g ℓ ec56481_1645_1_211 ec56481_1645_1_395 Bool.true Bool.true (ec56481_1645_1_529 g ℓ ec56481_1645_1_190 Bool.true (nat_lit 1) (ec56481_1645_1_531 g ℓ (ec56481_1645_1_233 g) (ec56481_1645_1_1146 g ℓ) ec56481_1645_1_112 ec56481_1645_1_121 (ec56481_1645_1_1145 g ℓ ec56481_1645_1_34 (ec56481_1645_1_233 g) (ec56481_1645_1_325 g ℓ) (ec56481_1645_1_606 g ℓ)) (ec56481_1645_1_523 g ℓ ec56481_1645_1_54 (ec56481_1645_1_1146 g ℓ) (ec56481_1645_1_439 g ℓ) (ec56481_1645_1_524 g ℓ)) (ec56481_1645_1_1158 g ℓ h))) (ec56481_1645_1_1139 g ℓ)))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec56481_1645_1_1161 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → ec56481_1645_1_11 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_233 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (hi : @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) ↦ @Classical.byContradiction (ec56481_1645_1_11 (ec56481_1645_1_240 g ℓ) (ec56481_1645_1_233 g)) (ec56481_1645_1_1160 g ℓ hi)

theorem ec56481_1645_1_1162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → ec56481_1645_1_11 (ec56481_1645_1_301 g ℓ) (ec56481_1645_1_233 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (hi : @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) ↦ @id.{0} (ec56481_1645_1_11 (ec56481_1645_1_301 g ℓ) (ec56481_1645_1_233 g)) (ec56481_1645_1_1161 g ℓ hi)

theorem ec56481_1645_1_1163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → ec56481_1645_1_11 (ec56481_1645_1_305 g ℓ) (ec56481_1645_1_239 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (hi : @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) ↦ @Iff.mpr (ec56481_1645_1_11 (ec56481_1645_1_305 g ℓ) (ec56481_1645_1_239 g)) (ec56481_1645_1_11 (ec56481_1645_1_301 g ℓ) (ec56481_1645_1_233 g)) (@Real.exp_le_exp (ec56481_1645_1_301 g ℓ) (ec56481_1645_1_233 g)) (ec56481_1645_1_1162 g ℓ hi)

theorem ec56481_1645_1_1170 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → ∀ (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_138 g ℓ (ec56481_1645_1_47 (z i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_305 g ℓ))) → ec56481_1645_1_25 g (ec56481_1645_1_1164 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (hi : @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (z : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (h : And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_138 g ℓ (ec56481_1645_1_47 (z i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_305 g ℓ)))) ↦ @And.casesOn.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (ec56481_1645_1_1166 g ℓ z (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_1165 g ℓ))) (fun (x : And (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (ec56481_1645_1_1166 g ℓ z (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_1165 g ℓ)))) ↦ ec56481_1645_1_25 g (ec56481_1645_1_1164 g ℓ)) h fun (hz : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (right : ec56481_1645_1_1166 g ℓ z (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_1165 g ℓ))) ↦ @And.casesOn.{0} (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_138 g ℓ (ec56481_1645_1_47 (z i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_1168 g ℓ)) (fun (x : ec56481_1645_1_1169 g ℓ z (∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_1168 g ℓ))) ↦ ec56481_1645_1_25 g (ec56481_1645_1_1167 g ℓ)) right fun (dvd : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_138 g ℓ (ec56481_1645_1_47 (z i) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g i))) (le : ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z i))) (ec56481_1645_1_1168 g ℓ)) ↦ @Exists.intro.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (ec56481_1645_1_1167 g ℓ) z (@And.intro (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g z) (ec56481_1645_1_1169 g ℓ z (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z t))) (ec56481_1645_1_239 g))) hz (@And.intro (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_138 g ℓ (ec56481_1645_1_47 (z t) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))) (∀ (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), ec56481_1645_1_11 (ec56481_1645_1_24 (ec56481_1645_1_18 (z t))) (ec56481_1645_1_239 g)) dvd fun (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @LE.le.trans.{0} Real Real.instPreorder (ec56481_1645_1_24 (ec56481_1645_1_18 (z t))) (ec56481_1645_1_1168 g ℓ) (ec56481_1645_1_239 g) (le t) (ec56481_1645_1_1163 g ℓ hi)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma helper {ℓ : ℕ} (pr : ℓ.Prime) (good : ¬ (ℓ : ℤ) ∣ g.e)
    (hi : log ℓ ≤ exp (-399 * g.size) * g.height) :
    ∃ z, g.label z ∧
      (∀ t, (ℓ : ℤ) ^ g.s ∣ z t - g.z₀ t) ∧
      (∀ t, |(z t : ℝ)| ≤ exp (exp (-390 * g.size) * g.height)) := by
  exact (@Exists.casesOn (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (ec56481_1645_1_449 g ℓ) (fun (x : ec56481_1645_1_25 g (ec56481_1645_1_449 g ℓ)) ↦ ec56481_1645_1_25 g (ec56481_1645_1_430 g ℓ)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.lift g ℓ pr good) (ec56481_1645_1_1170 g ℓ hi))

namespace Labels

variable {g} (v : g.Labels)

section

theorem ec56481_4104_1_3 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

theorem ec56481_4104_1_20 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec56481_4104_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_24

@[reducible] noncomputable def ec56481_4104_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_26

theorem ec56481_4104_1_32 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (y a b c : Real), @Eq.{1} Real (ec56481_4104_1_22 g) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) y) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec56481_4104_1_22 g)

@[reducible] noncomputable def ec56481_4104_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_28

@[reducible] noncomputable def ec56481_4104_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_26

@[reducible] noncomputable def ec56481_4104_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_24

theorem ec56481_4104_1_39 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_4104_1_22 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec56481_4104_1_22 g)

@[reducible] noncomputable def ec56481_4104_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_28

@[reducible] noncomputable def ec56481_4104_1_41 :
    Nat :=
  ec56481_4104_1_34 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_44 :
    Nat :=
  ec56481_4104_1_33 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_47 :
    Nat :=
  ec56481_4104_1_31 (nat_lit 1)

theorem ec56481_4104_1_49 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) x) y → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (nat_lit 2)) x)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (nat_lit 2)) y) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec56481_4104_1_22 g) (nat_lit 2)

@[reducible] noncomputable def ec56481_4104_1_50 :
    Nat :=
  ec56481_4104_1_37 (nat_lit 1)

theorem ec56481_4104_1_52 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_4104_1_20 g).2.1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_pos g)

@[reducible] noncomputable def ec56481_4104_1_53 :
    Nat :=
  ec56481_4104_1_29 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_48

@[reducible] noncomputable def ec56481_4104_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_42

@[reducible] noncomputable def ec56481_4104_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_48

@[reducible] noncomputable def ec56481_4104_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_42

@[reducible] noncomputable def ec56481_4104_1_62 :
    Nat :=
  ec56481_4104_1_40 ec56481_4104_1_9

@[reducible] noncomputable def ec56481_4104_1_63 :
    Nat :=
  ec56481_4104_1_57 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_64 :
    Nat :=
  ec56481_4104_1_37 ec56481_4104_1_4

@[reducible] noncomputable def ec56481_4104_1_65 :
    Nat :=
  Nat.mul (nat_lit 69) ec56481_4104_1_53

@[reducible] noncomputable def ec56481_4104_1_66 :
    Nat :=
  Nat.mul (nat_lit 70) ec56481_4104_1_47

@[reducible] noncomputable def ec56481_4104_1_67 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_4104_1_50

theorem ec56481_4104_1_69 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_4104_1_22 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_4104_1_22 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_4104_1_22 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_4104_1_22 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_4104_1_22 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_4104_1_22 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_4104_1_22 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_4104_1_22 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_4104_1_22 g) → @LE.le.{0} Real Real.instLE (ec56481_4104_1_22 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_4104_1_22 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_4104_1_22 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_4104_1_70 :
    Nat :=
  Nat.mul (nat_lit 7) ec56481_4104_1_44

@[reducible] noncomputable def ec56481_4104_1_71 :
    Nat :=
  ec56481_4104_1_56 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_73 :
    Nat :=
  ec56481_4104_1_34 ec56481_4104_1_11

@[reducible] noncomputable def ec56481_4104_1_74 :
    Nat :=
  ec56481_4104_1_59 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_75 :
    Nat :=
  ec56481_4104_1_55 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_76 :
    Nat :=
  ec56481_4104_1_31 ec56481_4104_1_11

@[reducible] noncomputable def ec56481_4104_1_77 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_4104_1_44

theorem ec56481_4104_1_79 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_pos g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_H g)

@[reducible] noncomputable def ec56481_4104_1_81 :
    Nat :=
  ec56481_4104_1_56 ec56481_4104_1_6

@[reducible] noncomputable def ec56481_4104_1_83 :
    Nat :=
  Nat.mul (nat_lit 7) ec56481_4104_1_74

@[reducible] noncomputable def ec56481_4104_1_85 :
    Nat :=
  ec56481_4104_1_59 ec56481_4104_1_6

@[reducible] noncomputable def ec56481_4104_1_86 :
    Nat :=
  ec56481_4104_1_57 ec56481_4104_1_1

@[reducible] noncomputable def ec56481_4104_1_88 :
    Nat :=
  Nat.mul (nat_lit 100) ec56481_4104_1_73

@[reducible] noncomputable def ec56481_4104_1_90 :
    Nat :=
  Nat.mul (nat_lit 10) ec56481_4104_1_62

@[reducible] noncomputable def ec56481_4104_1_92 :
    Nat :=
  ec56481_4104_1_55 ec56481_4104_1_1

@[reducible] noncomputable def ec56481_4104_1_93 :
    Nat :=
  Nat.mul (nat_lit 100) ec56481_4104_1_64

@[reducible] noncomputable def ec56481_4104_1_96 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec56481_4104_1_77

@[reducible] noncomputable def ec56481_4104_1_97 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec56481_4104_1_67

@[reducible] noncomputable def ec56481_4104_1_98 :
    Nat :=
  Nat.mul (nat_lit 10) ec56481_4104_1_81

@[reducible] noncomputable def ec56481_4104_1_99 :
    Nat :=
  ec56481_4104_1_59 ec56481_4104_1_21

@[reducible] noncomputable def ec56481_4104_1_100 :
    Nat :=
  ec56481_4104_1_57 ec56481_4104_1_23

@[reducible] noncomputable def ec56481_4104_1_102 :
    Nat :=
  ec56481_4104_1_56 ec56481_4104_1_21

@[reducible] noncomputable def ec56481_4104_1_103 :
    Nat :=
  Nat.mul (nat_lit 2) ec56481_4104_1_92

theorem ec56481_4104_1_108 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_4104_1_105 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_4104_1_105 g))) (ec56481_4104_1_105 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_4104_1_105 g)

@[reducible] noncomputable def ec56481_4104_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_112

@[reducible] noncomputable def ec56481_4104_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_112

@[reducible] noncomputable def ec56481_4104_1_123 :
    Nat :=
  ec56481_4104_1_119 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_124 :
    Nat :=
  ec56481_4104_1_118 (nat_lit 1)

@[reducible] noncomputable def ec56481_4104_1_127 :
    Nat :=
  ec56481_4104_1_119 ec56481_4104_1_10

@[reducible] noncomputable def ec56481_4104_1_130 :
    Nat :=
  ec56481_4104_1_118 ec56481_4104_1_10

theorem ec56481_4104_1_131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_126 g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec56481_4104_1_126 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec56481_4104_1_126 g)

theorem ec56481_4104_1_133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec56481_4104_1_126 g)) (ec56481_4104_1_126 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec56481_4104_1_126 g)

@[reducible] noncomputable def ec56481_4104_1_136 :
    Nat :=
  Nat.add ec56481_4104_1_90 ec56481_4104_1_70

@[reducible] noncomputable def ec56481_4104_1_139 :
    Nat :=
  ec56481_4104_1_118 ec56481_4104_1_25

@[reducible] noncomputable def ec56481_4104_1_140 :
    Nat :=
  Nat.add ec56481_4104_1_65 ec56481_4104_1_93

@[reducible] noncomputable def ec56481_4104_1_141 :
    Nat :=
  Nat.add ec56481_4104_1_130 (nat_lit 0)

@[reducible] noncomputable def ec56481_4104_1_142 :
    Nat :=
  Nat.add ec56481_4104_1_75 ec56481_4104_1_86

@[reducible] noncomputable def ec56481_4104_1_146 :
    Nat :=
  ec56481_4104_1_119 ec56481_4104_1_25

@[reducible] noncomputable def ec56481_4104_1_150 :
    Nat :=
  ec56481_4104_1_118 ec56481_4104_1_45

@[reducible] noncomputable def ec56481_4104_1_151 :
    Nat :=
  ec56481_4104_1_119 ec56481_4104_1_45

@[reducible] noncomputable def ec56481_4104_1_153 :
    Nat :=
  ec56481_4104_1_8 ec56481_4104_1_142

@[reducible] noncomputable def ec56481_4104_1_154 :
    Nat :=
  Nat.add ec56481_4104_1_102 ec56481_4104_1_85

@[reducible] noncomputable def ec56481_4104_1_159 :
    Nat :=
  Nat.add ec56481_4104_1_98 ec56481_4104_1_83

@[reducible] noncomputable def ec56481_4104_1_160 :
    Nat :=
  ec56481_4104_1_119 ec56481_4104_1_72

@[reducible] noncomputable def ec56481_4104_1_161 :
    Nat :=
  ec56481_4104_1_118 ec56481_4104_1_72

@[reducible] noncomputable def ec56481_4104_1_163 :
    Nat :=
  ec56481_4104_1_119 ec56481_4104_1_87

@[reducible] noncomputable def ec56481_4104_1_164 :
    Nat :=
  Nat.add ec56481_4104_1_103 ec56481_4104_1_100

theorem ec56481_4104_1_165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135 ec56481_4104_1_28 ec56481_4104_1_135 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135

theorem ec56481_4104_1_168 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135

theorem ec56481_4104_1_171 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135

@[reducible] noncomputable def ec56481_4104_1_172 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec56481_4104_1_154

theorem ec56481_4104_1_173 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_169 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec56481_4104_1_169 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec56481_4104_1_169

theorem ec56481_4104_1_175 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_4104_1_174 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_174 g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec56481_4104_1_174 g)

@[reducible] noncomputable def ec56481_4104_1_176 :
    Nat :=
  ec56481_4104_1_118 ec56481_4104_1_104

theorem ec56481_4104_1_179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_4104_1_22 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_4104_1_69 g).1 (ec56481_4104_1_52 g) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_4104_1_79 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_le g))

@[reducible] noncomputable def ec56481_4104_1_186 :
    Nat :=
  Nat.add ec56481_4104_1_146 ec56481_4104_1_123

@[reducible] noncomputable def ec56481_4104_1_195 :
    Nat :=
  Nat.add ec56481_4104_1_124 ec56481_4104_1_150

theorem ec56481_4104_1_199 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182 ec56481_4104_1_26 ec56481_4104_1_182 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182

theorem ec56481_4104_1_200 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185

theorem ec56481_4104_1_201 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182

theorem ec56481_4104_1_203 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182

theorem ec56481_4104_1_204 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185

theorem ec56481_4104_1_206 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185 ec56481_4104_1_24 ec56481_4104_1_185 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185

theorem ec56481_4104_1_208 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_202 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec56481_4104_1_202

theorem ec56481_4104_1_209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec56481_4104_1_202

@[reducible] noncomputable def ec56481_4104_1_210 :
    Nat :=
  Nat.add ec56481_4104_1_139 ec56481_4104_1_160

@[reducible] noncomputable def ec56481_4104_1_213 :
    Nat :=
  Nat.add ec56481_4104_1_176 ec56481_4104_1_127

@[reducible] noncomputable def ec56481_4104_1_215 :
    Nat :=
  Nat.add ec56481_4104_1_161 ec56481_4104_1_151

theorem ec56481_4104_1_225 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212 ec56481_4104_1_42 ec56481_4104_1_212 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212

theorem ec56481_4104_1_226 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212

theorem ec56481_4104_1_227 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212

theorem ec56481_4104_1_228 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212

theorem ec56481_4104_1_231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g) ec56481_4104_1_48 (ec56481_4104_1_214 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g)

theorem ec56481_4104_1_232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g)

theorem ec56481_4104_1_233 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_48 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g)

theorem ec56481_4104_1_234 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_224 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec56481_4104_1_224

theorem ec56481_4104_1_235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_48 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g)

theorem ec56481_4104_1_236 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec56481_4104_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec56481_4104_1_224

@[reducible] noncomputable def ec56481_4104_1_237 :
    Nat :=
  Nat.add ec56481_4104_1_141 ec56481_4104_1_186

@[reducible] noncomputable def ec56481_4104_1_241 :
    Nat :=
  Nat.add ec56481_4104_1_195 ec56481_4104_1_163

theorem ec56481_4104_1_243 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135 ec56481_4104_1_9 ec56481_4104_1_89 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135 ec56481_4104_1_9 ec56481_4104_1_19 ec56481_4104_1_89 ec56481_4104_1_165

theorem ec56481_4104_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135) ec56481_4104_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_28 (nat_lit 1)) :=
  ec56481_4104_1_168 (nat_lit 1) ec56481_4104_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) ec56481_4104_1_243

@[reducible] noncomputable def ec56481_4104_1_248 :
    Nat :=
  Nat.add ec56481_4104_1_215 ec56481_4104_1_237

@[reducible] noncomputable def ec56481_4104_1_252 :
    Nat :=
  Nat.add ec56481_4104_1_241 ec56481_4104_1_213

theorem ec56481_4104_1_253 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185 ec56481_4104_1_4 ec56481_4104_1_80 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185 ec56481_4104_1_4 ec56481_4104_1_143 ec56481_4104_1_80 ec56481_4104_1_206

theorem ec56481_4104_1_254 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182 ec56481_4104_1_11 ec56481_4104_1_84 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182 ec56481_4104_1_11 ec56481_4104_1_143 ec56481_4104_1_84 ec56481_4104_1_199

theorem ec56481_4104_1_256 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g)

theorem ec56481_4104_1_257 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) ec56481_4104_1_112 (ec56481_4104_1_250 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g)

theorem ec56481_4104_1_258 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_112 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g)

theorem ec56481_4104_1_259 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_112 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g)

theorem ec56481_4104_1_261 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_260 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_260 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_260 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_4104_1_260 g)

theorem ec56481_4104_1_262 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_260 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_260 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_260 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_4104_1_260 g)

theorem ec56481_4104_1_263 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_260 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_260 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_260 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_4104_1_260 g)

theorem ec56481_4104_1_265 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212 ec56481_4104_1_21 ec56481_4104_1_183 :=
  ec56481_4104_1_227 ec56481_4104_1_21 ec56481_4104_1_19 ec56481_4104_1_183 ec56481_4104_1_225

theorem ec56481_4104_1_266 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g) ec56481_4104_1_23 (ec56481_4104_1_106 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_232 g ec56481_4104_1_23 (ec56481_4104_1_174 g) (ec56481_4104_1_106 g) (ec56481_4104_1_231 g)

@[reducible] noncomputable def ec56481_4104_1_267 :
    Nat :=
  Nat.add ec56481_4104_1_210 ec56481_4104_1_252

theorem ec56481_4104_1_270 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g) ec56481_4104_1_1 (ec56481_4104_1_54 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_232 g ec56481_4104_1_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_4104_1_54 g) (ec56481_4104_1_266 g)

theorem ec56481_4104_1_272 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212 ec56481_4104_1_6 ec56481_4104_1_91 :=
  ec56481_4104_1_227 ec56481_4104_1_6 ec56481_4104_1_143 ec56481_4104_1_91 ec56481_4104_1_265

theorem ec56481_4104_1_273 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_4104_1_113 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g)

theorem ec56481_4104_1_274 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g)

theorem ec56481_4104_1_276 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_113 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g)

theorem ec56481_4104_1_277 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) ec56481_4104_1_113 (ec56481_4104_1_271 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g)

theorem ec56481_4104_1_279 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_4104_1_275 g)

theorem ec56481_4104_1_280 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_275 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_275 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_4104_1_275 g)

theorem ec56481_4104_1_281 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_275 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_275 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_4104_1_275 g)

theorem ec56481_4104_1_282 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_4104_1_275 g)

theorem ec56481_4104_1_283 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_275 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_4104_1_275 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_4104_1_275 g)

theorem ec56481_4104_1_284 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) ec56481_4104_1_104 (ec56481_4104_1_245 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_256 g ec56481_4104_1_104 ec56481_4104_1_36 (ec56481_4104_1_245 g) (ec56481_4104_1_257 g)

theorem ec56481_4104_1_285 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) ec56481_4104_1_87 (ec56481_4104_1_239 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_256 g ec56481_4104_1_87 (ec56481_4104_1_115 g) (ec56481_4104_1_239 g) (ec56481_4104_1_284 g)

theorem ec56481_4104_1_286 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_4104_1_94 g (ec56481_4104_1_174 g)) (ec56481_4104_1_189 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec56481_4104_1_94 g (ec56481_4104_1_174 g)) (ec56481_4104_1_189 g) (ec56481_4104_1_220 g) (ec56481_4104_1_32 g (ec56481_4104_1_174 g) (ec56481_4104_1_126 g) (ec56481_4104_1_196 g) (ec56481_4104_1_220 g) (ec56481_4104_1_39 g) (ec56481_4104_1_175 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec56481_4104_1_174 g) (ec56481_4104_1_126 g) ec56481_4104_1_35 (ec56481_4104_1_126 g) (ec56481_4104_1_131 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec56481_4104_1_174 g) (ec56481_4104_1_22 g) (ec56481_4104_1_196 g) (ec56481_4104_1_126 g) (ec56481_4104_1_220 g) (ec56481_4104_1_175 g) (ec56481_4104_1_39 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec56481_4104_1_174 g) ec56481_4104_1_35 (ec56481_4104_1_126 g) (ec56481_4104_1_126 g) (ec56481_4104_1_133 g)))

theorem ec56481_4104_1_287 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g)) (ec56481_4104_1_189 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_4104_1_113 ec56481_4104_1_101) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_276 g ec56481_4104_1_101 (ec56481_4104_1_189 g) (ec56481_4104_1_268 g) (ec56481_4104_1_277 g)

theorem ec56481_4104_1_288 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) ec56481_4104_1_101 (ec56481_4104_1_268 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_274 g ec56481_4104_1_101 (ec56481_4104_1_189 g) (ec56481_4104_1_268 g) (ec56481_4104_1_277 g)

theorem ec56481_4104_1_289 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) ec56481_4104_1_72 (ec56481_4104_1_216 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_256 g ec56481_4104_1_72 (ec56481_4104_1_15 g) (ec56481_4104_1_216 g) (ec56481_4104_1_285 g)

theorem ec56481_4104_1_290 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) ec56481_4104_1_45 (ec56481_4104_1_181 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_256 g ec56481_4104_1_45 (ec56481_4104_1_16 g) (ec56481_4104_1_181 g) (ec56481_4104_1_289 g)

theorem ec56481_4104_1_291 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) ec56481_4104_1_25 (ec56481_4104_1_156 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_256 g ec56481_4104_1_25 (ec56481_4104_1_13 g) (ec56481_4104_1_156 g) (ec56481_4104_1_290 g)

theorem ec56481_4104_1_292 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) ec56481_4104_1_82 (ec56481_4104_1_255 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_274 g ec56481_4104_1_82 (ec56481_4104_1_198 g) (ec56481_4104_1_255 g) (ec56481_4104_1_288 g)

theorem ec56481_4104_1_293 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) ec56481_4104_1_10 (ec56481_4104_1_95 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_256 g ec56481_4104_1_10 ec56481_4104_1_58 (ec56481_4104_1_95 g) (ec56481_4104_1_291 g)

theorem ec56481_4104_1_294 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) ec56481_4104_1_68 (ec56481_4104_1_244 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_274 g ec56481_4104_1_68 (ec56481_4104_1_197 g) (ec56481_4104_1_244 g) (ec56481_4104_1_292 g)

theorem ec56481_4104_1_295 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) ec56481_4104_1_43 (ec56481_4104_1_218 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_274 g ec56481_4104_1_43 (ec56481_4104_1_109 g) (ec56481_4104_1_218 g) (ec56481_4104_1_294 g)

theorem ec56481_4104_1_296 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) ec56481_4104_1_27 (ec56481_4104_1_192 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_274 g ec56481_4104_1_27 ec56481_4104_1_19 (ec56481_4104_1_192 g) (ec56481_4104_1_295 g)

theorem ec56481_4104_1_297 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) ec56481_4104_1_7 (ec56481_4104_1_144 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_274 g ec56481_4104_1_7 (ec56481_4104_1_107 g) (ec56481_4104_1_144 g) (ec56481_4104_1_296 g)

theorem ec56481_4104_1_298 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_260 g) (Nat.add ec56481_4104_1_241 ec56481_4104_1_213) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_262 g ec56481_4104_1_241 ec56481_4104_1_213 Bool.false Bool.true (ec56481_4104_1_261 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_4104_1_51 g) (ec56481_4104_1_16 g)) (ec56481_4104_1_115 g) ec56481_4104_1_195 ec56481_4104_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec56481_4104_1_260 g) (ec56481_4104_1_51 g) (ec56481_4104_1_16 g) ec56481_4104_1_124 ec56481_4104_1_150 (ec56481_4104_1_259 g (nat_lit 1) (ec56481_4104_1_51 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec56481_4104_1_293 g)) (ec56481_4104_1_259 g ec56481_4104_1_45 (ec56481_4104_1_16 g) (ec56481_4104_1_181 g) (ec56481_4104_1_289 g))) (ec56481_4104_1_258 g ec56481_4104_1_87 (ec56481_4104_1_115 g) (ec56481_4104_1_239 g) (ec56481_4104_1_284 g)) ((ec56481_4104_1_69 g).2.2.2.2.2.2.2.2.2.2.1 (ec56481_4104_1_179 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_4104_1_260 g) ec56481_4104_1_36 ec56481_4104_1_58 ec56481_4104_1_176 ec56481_4104_1_127 (ec56481_4104_1_259 g ec56481_4104_1_104 ec56481_4104_1_36 (ec56481_4104_1_245 g) (ec56481_4104_1_257 g)) (ec56481_4104_1_258 g ec56481_4104_1_10 ec56481_4104_1_58 (ec56481_4104_1_95 g) (ec56481_4104_1_291 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) ec56481_4104_1_19 ec56481_4104_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_4104_1_143 ec56481_4104_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec56481_4104_1_24 ec56481_4104_1_185 (Nat.add ec56481_4104_1_97 ec56481_4104_1_140) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_4104_1_143 (nat_lit 0) (ec56481_4104_1_29 ec56481_4104_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec56481_4104_1_205) (ec56481_4104_1_200 ec56481_4104_1_4 ec56481_4104_1_143 ec56481_4104_1_80 ec56481_4104_1_206) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec56481_4104_1_205 ec56481_4104_1_97 ec56481_4104_1_140 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec56481_4104_1_205 ec56481_4104_1_67 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec56481_4104_1_205 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_4104_1_35 (nat_lit 0) ec56481_4104_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec56481_4104_1_205) (ec56481_4104_1_204 (nat_lit 1) ec56481_4104_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec56481_4104_1_253) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_4104_1_35 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec56481_4104_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec56481_4104_1_35) ec56481_4104_1_147 ec56481_4104_1_65 ec56481_4104_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec56481_4104_1_205 ec56481_4104_1_35 ec56481_4104_1_53 (nat_lit 69) (ec56481_4104_1_200 (nat_lit 1) ec56481_4104_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec56481_4104_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec56481_4104_1_205 ec56481_4104_1_143 ec56481_4104_1_64 (nat_lit 100) (ec56481_4104_1_204 ec56481_4104_1_4 ec56481_4104_1_143 ec56481_4104_1_80 ec56481_4104_1_206)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec56481_4104_1_19 ec56481_4104_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 80) ec56481_4104_1_28 ec56481_4104_1_135 (Nat.add ec56481_4104_1_136 ec56481_4104_1_96) ec56481_4104_1_19 ec56481_4104_1_35 (ec56481_4104_1_33 ec56481_4104_1_9) (ec56481_4104_1_40 (nat_lit 1)) (ec56481_4104_1_168 ec56481_4104_1_9 ec56481_4104_1_19 ec56481_4104_1_89 ec56481_4104_1_165) (ec56481_4104_1_171 (nat_lit 1) ec56481_4104_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) ec56481_4104_1_243) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec56481_4104_1_169 ec56481_4104_1_136 ec56481_4104_1_96 Bool.true Bool.true (ec56481_4104_1_173 ec56481_4104_1_38 ec56481_4104_1_60 ec56481_4104_1_90 ec56481_4104_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec56481_4104_1_169 ec56481_4104_1_19 ec56481_4104_1_62 (nat_lit 10) (ec56481_4104_1_171 ec56481_4104_1_9 ec56481_4104_1_19 ec56481_4104_1_89 ec56481_4104_1_165)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec56481_4104_1_169 ec56481_4104_1_35 ec56481_4104_1_44 (nat_lit 7) ec56481_4104_1_247) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec56481_4104_1_42 ec56481_4104_1_212 (Nat.add ec56481_4104_1_159 ec56481_4104_1_172) ec56481_4104_1_38 ec56481_4104_1_60 (Nat.mul (nat_lit 10) ec56481_4104_1_99) (Nat.mul (nat_lit 7) ec56481_4104_1_71) (ec56481_4104_1_234 ec56481_4104_1_19 ec56481_4104_1_99 (nat_lit 10) (ec56481_4104_1_228 ec56481_4104_1_21 ec56481_4104_1_19 ec56481_4104_1_183 ec56481_4104_1_225)) (ec56481_4104_1_236 ec56481_4104_1_35 ec56481_4104_1_71 (nat_lit 7) (ec56481_4104_1_226 (nat_lit 1) ec56481_4104_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec56481_4104_1_272)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec56481_4104_1_224 ec56481_4104_1_159 ec56481_4104_1_172 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec56481_4104_1_224 ec56481_4104_1_148 ec56481_4104_1_60 ec56481_4104_1_98 ec56481_4104_1_83 (ec56481_4104_1_236 ec56481_4104_1_143 ec56481_4104_1_81 (nat_lit 10) (ec56481_4104_1_226 ec56481_4104_1_6 ec56481_4104_1_143 ec56481_4104_1_91 ec56481_4104_1_265)) (ec56481_4104_1_234 ec56481_4104_1_35 ec56481_4104_1_74 (nat_lit 7) (ec56481_4104_1_228 (nat_lit 1) ec56481_4104_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec56481_4104_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec56481_4104_1_26 ec56481_4104_1_182 (Nat.add ec56481_4104_1_88 ec56481_4104_1_66) ec56481_4104_1_148 ec56481_4104_1_60 (Nat.mul (nat_lit 10) ec56481_4104_1_76) (Nat.mul (nat_lit 7) ec56481_4104_1_41) (ec56481_4104_1_208 ec56481_4104_1_143 ec56481_4104_1_76 (nat_lit 10) (ec56481_4104_1_201 ec56481_4104_1_11 ec56481_4104_1_143 ec56481_4104_1_84 ec56481_4104_1_199)) (ec56481_4104_1_209 ec56481_4104_1_35 ec56481_4104_1_41 (nat_lit 7) (ec56481_4104_1_203 (nat_lit 1) ec56481_4104_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec56481_4104_1_254)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec56481_4104_1_202 ec56481_4104_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_4104_1_35) ec56481_4104_1_88 ec56481_4104_1_66 (ec56481_4104_1_209 ec56481_4104_1_143 ec56481_4104_1_73 (nat_lit 100) (ec56481_4104_1_203 ec56481_4104_1_11 ec56481_4104_1_143 ec56481_4104_1_84 ec56481_4104_1_199)) (ec56481_4104_1_208 ec56481_4104_1_35 ec56481_4104_1_47 (nat_lit 70) (ec56481_4104_1_201 (nat_lit 1) ec56481_4104_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec56481_4104_1_254)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec56481_4104_1_224 ec56481_4104_1_154 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec56481_4104_1_224 ec56481_4104_1_19 ec56481_4104_1_143 ec56481_4104_1_102 ec56481_4104_1_85 (ec56481_4104_1_226 ec56481_4104_1_21 ec56481_4104_1_19 ec56481_4104_1_183 ec56481_4104_1_225) (ec56481_4104_1_228 ec56481_4104_1_6 ec56481_4104_1_143 ec56481_4104_1_91 ec56481_4104_1_265) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec56481_4104_1_169 ec56481_4104_1_77 Bool.true (nat_lit 2) (ec56481_4104_1_173 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_4104_1_35 (nat_lit 0) ec56481_4104_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec56481_4104_1_169) ec56481_4104_1_247 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

theorem ec56481_4104_1_299 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_260 g) (Nat.add ec56481_4104_1_210 ec56481_4104_1_252) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_262 g ec56481_4104_1_210 ec56481_4104_1_252 Bool.false Bool.true (ec56481_4104_1_263 g (ec56481_4104_1_13 g) (ec56481_4104_1_15 g) ec56481_4104_1_139 ec56481_4104_1_160 (ec56481_4104_1_259 g ec56481_4104_1_25 (ec56481_4104_1_13 g) (ec56481_4104_1_156 g) (ec56481_4104_1_290 g)) (ec56481_4104_1_258 g ec56481_4104_1_72 (ec56481_4104_1_15 g) (ec56481_4104_1_216 g) (ec56481_4104_1_285 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_pos g))) (ec56481_4104_1_298 g)

theorem ec56481_4104_1_300 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.add ec56481_4104_1_217 ec56481_4104_1_246) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_282 g ec56481_4104_1_217 ec56481_4104_1_246 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_4104_1_275 g) (ec56481_4104_1_120 g) (ec56481_4104_1_189 g) ec56481_4104_1_138 ec56481_4104_1_177 (ec56481_4104_1_283 g (ec56481_4104_1_107 g) ec56481_4104_1_129 (nat_lit 2) (ec56481_4104_1_273 g ec56481_4104_1_7 (ec56481_4104_1_107 g) (ec56481_4104_1_144 g) (ec56481_4104_1_296 g))) (ec56481_4104_1_287 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec56481_4104_1_22 g) (ec56481_4104_1_17 g) (ec56481_4104_1_174 g) (ec56481_4104_1_120 g) (ec56481_4104_1_189 g) (ec56481_4104_1_49 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_4104_1_107 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec56481_4104_1_94 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec56481_4104_1_107 g) (ec56481_4104_1_166 g) (ec56481_4104_1_32 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_4104_1_126 g) (ec56481_4104_1_111 g) (ec56481_4104_1_166 g) (ec56481_4104_1_39 g) (ec56481_4104_1_3 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_4104_1_126 g) ec56481_4104_1_35 (ec56481_4104_1_126 g) (ec56481_4104_1_131 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_4104_1_22 g) (ec56481_4104_1_111 g) (ec56481_4104_1_126 g) (ec56481_4104_1_166 g) (ec56481_4104_1_3 g) (ec56481_4104_1_39 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec56481_4104_1_35 (ec56481_4104_1_126 g) (ec56481_4104_1_126 g) (ec56481_4104_1_133 g))))) (ec56481_4104_1_286 g) (ec56481_4104_1_52 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec56481_4104_1_48 (ec56481_4104_1_214 g) (Nat.add ec56481_4104_1_153 ec56481_4104_1_164) (ec56481_4104_1_17 g) (ec56481_4104_1_174 g) (Nat.mul (nat_lit 2) ec56481_4104_1_63) (ec56481_4104_1_55 ec56481_4104_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_4104_1_229 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec56481_4104_1_63 (nat_lit 2) (ec56481_4104_1_233 g (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec56481_4104_1_270 g))) (ec56481_4104_1_235 g ec56481_4104_1_23 (ec56481_4104_1_174 g) (ec56481_4104_1_106 g) (ec56481_4104_1_231 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_4104_1_229 g) ec56481_4104_1_153 ec56481_4104_1_164 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_4104_1_229 g) ec56481_4104_1_142 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_4104_1_229 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec56481_4104_1_75 ec56481_4104_1_86 (ec56481_4104_1_235 g (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec56481_4104_1_270 g)) (ec56481_4104_1_233 g ec56481_4104_1_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_4104_1_54 g) (ec56481_4104_1_266 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_le g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_4104_1_229 g) (ec56481_4104_1_18 g) (ec56481_4104_1_174 g) ec56481_4104_1_103 ec56481_4104_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_4104_1_229 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec56481_4104_1_92 (nat_lit 2) (ec56481_4104_1_235 g ec56481_4104_1_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_4104_1_54 g) (ec56481_4104_1_266 g))) (ec56481_4104_1_233 g ec56481_4104_1_23 (ec56481_4104_1_174 g) (ec56481_4104_1_106 g) (ec56481_4104_1_231 g)) (ec56481_4104_1_238 g)))))) (ec56481_4104_1_282 g ec56481_4104_1_230 ec56481_4104_1_191 Bool.false Bool.false (ec56481_4104_1_279 g ec56481_4104_1_222 Bool.false (nat_lit 1) (ec56481_4104_1_280 g (ec56481_4104_1_189 g) (ec56481_4104_1_197 g) ec56481_4104_1_178 ec56481_4104_1_155 (ec56481_4104_1_273 g ec56481_4104_1_101 (ec56481_4104_1_189 g) (ec56481_4104_1_268 g) (ec56481_4104_1_277 g)) (ec56481_4104_1_276 g ec56481_4104_1_68 (ec56481_4104_1_197 g) (ec56481_4104_1_244 g) (ec56481_4104_1_292 g)) (ec56481_4104_1_190 g).2)) (ec56481_4104_1_279 g ec56481_4104_1_184 Bool.false (nat_lit 1) (ec56481_4104_1_281 g (ec56481_4104_1_117 g) (ec56481_4104_1_107 g) ec56481_4104_1_122 ec56481_4104_1_128 (ec56481_4104_1_273 g (nat_lit 1) (ec56481_4104_1_117 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec56481_4104_1_297 g)) (ec56481_4104_1_276 g ec56481_4104_1_7 (ec56481_4104_1_107 g) (ec56481_4104_1_144 g) (ec56481_4104_1_296 g)) (ec56481_4104_1_108 g).2)))

theorem ec56481_4104_1_301 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) ec56481_4104_1_269 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.add ec56481_4104_1_264 ec56481_4104_1_269) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_282 g ec56481_4104_1_264 ec56481_4104_1_269 Bool.false Bool.true (ec56481_4104_1_300 g)

theorem ec56481_4104_1_302 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_260 g) (Nat.add ec56481_4104_1_248 ec56481_4104_1_267) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_262 g ec56481_4104_1_248 ec56481_4104_1_267 Bool.false Bool.true (ec56481_4104_1_262 g ec56481_4104_1_215 ec56481_4104_1_237 Bool.false Bool.false (ec56481_4104_1_263 g (ec56481_4104_1_15 g) (ec56481_4104_1_16 g) ec56481_4104_1_161 ec56481_4104_1_151 (ec56481_4104_1_259 g ec56481_4104_1_72 (ec56481_4104_1_15 g) (ec56481_4104_1_216 g) (ec56481_4104_1_285 g)) (ec56481_4104_1_258 g ec56481_4104_1_45 (ec56481_4104_1_16 g) (ec56481_4104_1_181 g) (ec56481_4104_1_289 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_le g) (ec56481_4104_1_79 g))) (ec56481_4104_1_262 g ec56481_4104_1_141 ec56481_4104_1_186 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_4104_1_260 g) ec56481_4104_1_58 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_4104_1_130 (nat_lit 0) (ec56481_4104_1_259 g ec56481_4104_1_10 ec56481_4104_1_58 (ec56481_4104_1_95 g) (ec56481_4104_1_291 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec56481_4104_1_260 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (ec56481_4104_1_261 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_4104_1_13 g)) (ec56481_4104_1_51 g) ec56481_4104_1_146 ec56481_4104_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec56481_4104_1_260 g) (ec56481_4104_1_13 g) ec56481_4104_1_146 (ec56481_4104_1_258 g ec56481_4104_1_25 (ec56481_4104_1_13 g) (ec56481_4104_1_156 g) (ec56481_4104_1_290 g))) (ec56481_4104_1_258 g (nat_lit 1) (ec56481_4104_1_51 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec56481_4104_1_293 g)) (ec56481_4104_1_20 g).1))) (ec56481_4104_1_299 g)

theorem ec56481_4104_1_303 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec56481_4104_1_36 (ec56481_4104_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 28) ec56481_4104_1_112 (ec56481_4104_1_250 g) (Nat.add ec56481_4104_1_248 ec56481_4104_1_267) ec56481_4104_1_36 (ec56481_4104_1_115 g) (ec56481_4104_1_119 ec56481_4104_1_104) (ec56481_4104_1_118 ec56481_4104_1_87) (ec56481_4104_1_258 g ec56481_4104_1_104 ec56481_4104_1_36 (ec56481_4104_1_245 g) (ec56481_4104_1_257 g)) (ec56481_4104_1_259 g ec56481_4104_1_87 (ec56481_4104_1_115 g) (ec56481_4104_1_239 g) (ec56481_4104_1_284 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec56481_4104_1_302 g)

theorem ec56481_4104_1_304 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec56481_4104_1_109 g) ec56481_4104_1_19 → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec56481_4104_1_109 g) ec56481_4104_1_19) (ec56481_4104_1_115 g) ec56481_4104_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec56481_4104_1_109 g) ec56481_4104_1_19 (ec56481_4104_1_179 g)) (ec56481_4104_1_303 g)

theorem ec56481_4104_1_305 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec56481_4104_1_19 (ec56481_4104_1_109 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec56481_4104_1_109 g) ec56481_4104_1_19 (ec56481_4104_1_304 g)

theorem ec56481_4104_1_306 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.add ec56481_4104_1_137 ec56481_4104_1_149) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_278 g ec56481_4104_1_19 (ec56481_4104_1_109 g) ec56481_4104_1_137 ec56481_4104_1_149 (ec56481_4104_1_273 g ec56481_4104_1_27 ec56481_4104_1_19 (ec56481_4104_1_192 g) (ec56481_4104_1_295 g)) (ec56481_4104_1_276 g ec56481_4104_1_43 (ec56481_4104_1_109 g) (ec56481_4104_1_218 g) (ec56481_4104_1_294 g)) (ec56481_4104_1_305 g)

theorem ec56481_4104_1_307 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.mul (Nat.succ (nat_lit 1)) ec56481_4104_1_207) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_279 g ec56481_4104_1_207 Bool.true (nat_lit 1) (ec56481_4104_1_306 g)

theorem ec56481_4104_1_308 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_4104_1_275 g) (Nat.add ec56481_4104_1_242 ec56481_4104_1_211) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_4104_1_282 g ec56481_4104_1_242 ec56481_4104_1_211 Bool.false Bool.true (ec56481_4104_1_279 g ec56481_4104_1_240 Bool.false (nat_lit 1) (ec56481_4104_1_281 g (ec56481_4104_1_198 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_4104_1_117 g) ec56481_4104_1_19) ec56481_4104_1_167 ec56481_4104_1_188 (ec56481_4104_1_273 g ec56481_4104_1_82 (ec56481_4104_1_198 g) (ec56481_4104_1_255 g) (ec56481_4104_1_288 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_4104_1_275 g) (ec56481_4104_1_117 g) ec56481_4104_1_19 ec56481_4104_1_125 ec56481_4104_1_145 (ec56481_4104_1_276 g (nat_lit 1) (ec56481_4104_1_117 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec56481_4104_1_297 g)) (ec56481_4104_1_276 g ec56481_4104_1_27 ec56481_4104_1_19 (ec56481_4104_1_192 g) (ec56481_4104_1_295 g))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec56481_4104_1_194 g) (ec56481_4104_1_110 g) Bool.false (nat_lit 2) (nat_lit 1) (ec56481_4104_1_134 (ec56481_4104_1_110 g) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec56481_4104_1_108 g).1))) (ec56481_4104_1_307 g)

theorem ec56481_4104_1_309 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec56481_4104_1_194 g) (ec56481_4104_1_193 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec56481_4104_1_194 g) (ec56481_4104_1_193 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 56) ec56481_4104_1_113 (ec56481_4104_1_271 g) (Nat.add ec56481_4104_1_264 ec56481_4104_1_269) (ec56481_4104_1_301 g (ec56481_4104_1_282 g ec56481_4104_1_249 ec56481_4104_1_251 Bool.true Bool.true (ec56481_4104_1_282 g ec56481_4104_1_221 ec56481_4104_1_223 Bool.false Bool.true (ec56481_4104_1_280 g (ec56481_4104_1_116 g) (ec56481_4104_1_189 g) ec56481_4104_1_158 ec56481_4104_1_177 (ec56481_4104_1_283 g (ec56481_4104_1_109 g) ec56481_4104_1_152 (nat_lit 2) (ec56481_4104_1_273 g ec56481_4104_1_43 (ec56481_4104_1_109 g) (ec56481_4104_1_218 g) (ec56481_4104_1_294 g))) (ec56481_4104_1_287 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec56481_4104_1_22 g) (ec56481_4104_1_174 g) (ec56481_4104_1_18 g) (ec56481_4104_1_189 g) (ec56481_4104_1_116 g) (ec56481_4104_1_286 g) (ec56481_4104_1_49 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec56481_4104_1_109 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec56481_4104_1_109 g))) (ec56481_4104_1_238 g))) (ec56481_4104_1_279 g ec56481_4104_1_219 Bool.true (nat_lit 1) (ec56481_4104_1_278 g (ec56481_4104_1_197 g) (ec56481_4104_1_198 g) ec56481_4104_1_157 ec56481_4104_1_170 (ec56481_4104_1_273 g ec56481_4104_1_68 (ec56481_4104_1_197 g) (ec56481_4104_1_244 g) (ec56481_4104_1_292 g)) (ec56481_4104_1_276 g ec56481_4104_1_82 (ec56481_4104_1_198 g) (ec56481_4104_1_255 g) (ec56481_4104_1_288 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec56481_4104_1_193 g) (ec56481_4104_1_194 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec56481_4104_1_194 g) (ec56481_4104_1_193 g) h) (ec56481_4104_1_190 g).1)))) (ec56481_4104_1_308 g))) (@Eq.refl.{1} Bool Bool.true)

theorem ec56481_4104_1_310 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec56481_4104_1_194 g) (ec56481_4104_1_193 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec56481_4104_1_194 g) (ec56481_4104_1_193 g)) (ec56481_4104_1_309 g)

@[reducible] noncomputable def ec56481_4104_1_311 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) ↦ ec56481_4104_1_30 g v

@[reducible] noncomputable def ec56481_4104_1_312 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g → OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) ↦ ec56481_4104_1_2 g v

@[reducible] noncomputable def ec56481_4104_1_313 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec56481_4104_1_14 (ec56481_4104_1_12 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g t))

end

end Labels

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

@[reducible] noncomputable def ec96553_4398_1_160 :
    Nat :=
  Nat.add (nat_lit 0) ec96553_4398_1_103

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec73979_3284_1_1063 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_924 g ι z star p hp (ec73979_3284_1_1058 g T p hp U)

@[reducible] noncomputable def ec73979_3284_1_1064 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1054 g ι z star p hp (ec73979_3284_1_1058 g T p hp U)

@[reducible] noncomputable def ec73979_3284_1_1065 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1026 g p hp (ec73979_3284_1_1018 g p hp (ec73979_3284_1_990 g p hp) T) (ec73979_3284_1_1018 g p hp U T)

@[reducible] noncomputable def ec73979_3284_1_1066 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ @HPow.hPow.{0, 0, 0} (ZMod p) Nat (ZMod p) (@instHPow.{0, 0} (ZMod p) Nat (@NPow.toPow.{0} (ZMod p) (@Monoid.toNPow.{0} (ZMod p) (ec73979_3284_1_965 p hp)))) (ec73979_3284_1_1061 g ι z star p hp U) T

@[reducible] noncomputable def ec73979_3284_1_1067 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@ec73979_3284_1_935 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_931 g p) (ec73979_3284_1_574 p)) (@ec73979_3284_1_935 g p (ec73979_3284_1_508 p)) (fun (x : @ec73979_3284_1_935 g p (ec73979_3284_1_508 p)) ↦ ZMod p) (@RingHom.instFunLike.{0, 0} (@ec73979_3284_1_935 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_931 g p) (ec73979_3284_1_574 p)) (@MvPolynomial.constantCoeff.{0, 0} (ZMod p) (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ec73979_3284_1_508 p)) (ec73979_3284_1_1063 g ι z star T p hp U)

@[reducible] noncomputable def ec73979_3284_1_1071 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_944 g p

@[reducible] noncomputable def ec73979_3284_1_1072 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_962 g p

@[reducible] noncomputable def ec73979_3284_1_1078 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_973 g p

@[reducible] noncomputable def ec73979_3284_1_1081 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_950 g p

@[reducible] noncomputable def ec73979_3284_1_1085 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_963 g p

@[reducible] noncomputable def ec73979_3284_1_1087 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_975 g p

@[reducible] noncomputable def ec73979_3284_1_1088 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_961 g p

@[reducible] noncomputable def ec73979_3284_1_1089 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_949 g p

@[reducible] noncomputable def ec73979_3284_1_1090 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_943 g p

@[reducible] noncomputable def ec73979_3284_1_1091 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_952 g p

@[reducible] noncomputable def ec73979_3284_1_1092 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_931 g p

@[reducible] noncomputable def ec73979_3284_1_1093 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_939 g p

@[reducible] noncomputable def ec73979_3284_1_1094 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_934 g p

@[reducible] noncomputable def ec73979_3284_1_1095 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_946 g p

@[reducible] noncomputable def ec73979_3284_1_1096 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_945 g T

@[reducible] noncomputable def ec73979_3284_1_1097 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_932 g p

@[reducible] noncomputable def ec73979_3284_1_1098 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_968 g p

@[reducible] noncomputable def ec73979_3284_1_1101 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_978 g p

@[reducible] noncomputable def ec73979_3284_1_1103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_977 g T

@[reducible] noncomputable def ec73979_3284_1_1104 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_960 g p

@[reducible] noncomputable def ec73979_3284_1_1105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_970 g p

@[reducible] noncomputable def ec73979_3284_1_1106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_947 g p

@[reducible] noncomputable def ec73979_3284_1_1108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_958 g p

@[reducible] noncomputable def ec73979_3284_1_1109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_951 g p

@[reducible] noncomputable def ec73979_3284_1_1110 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_953 g p

@[reducible] noncomputable def ec73979_3284_1_1111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_954 g p

@[reducible] noncomputable def ec73979_3284_1_1113 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_969 g T

@[reducible] noncomputable def ec73979_3284_1_1114 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_936 g p

@[reducible] noncomputable def ec73979_3284_1_1115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_959 g p

@[reducible] noncomputable def ec73979_3284_1_1116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_972 g p

@[reducible] noncomputable def ec73979_3284_1_1117 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_971 g p

@[reducible] noncomputable def ec73979_3284_1_1118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_942 g p

@[reducible] noncomputable def ec73979_3284_1_1119 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1002 g p hp

@[reducible] noncomputable def ec73979_3284_1_1120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1032 g T p

@[reducible] noncomputable def ec73979_3284_1_1121 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1020 g p hp

@[reducible] noncomputable def ec73979_3284_1_1122 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1036 g p hp

@[reducible] noncomputable def ec73979_3284_1_1123 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1042 g p hp

@[reducible] noncomputable def ec73979_3284_1_1124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_984 g T p

@[reducible] noncomputable def ec73979_3284_1_1125 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1021 g p hp

@[reducible] noncomputable def ec73979_3284_1_1126 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1004 g p hp

@[reducible] noncomputable def ec73979_3284_1_1128 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_987 g p hp

@[reducible] noncomputable def ec73979_3284_1_1129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_986 g T p

@[reducible] noncomputable def ec73979_3284_1_1130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1003 g T p

@[reducible] noncomputable def ec73979_3284_1_1131 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1008 g T p

@[reducible] noncomputable def ec73979_3284_1_1132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_995 g T p

@[reducible] noncomputable def ec73979_3284_1_1135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_994 g T p

@[reducible] noncomputable def ec73979_3284_1_1137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1014 g T p

@[reducible] noncomputable def ec73979_3284_1_1138 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_988 g p hp

@[reducible] noncomputable def ec73979_3284_1_1141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_996 g T p

@[reducible] noncomputable def ec73979_3284_1_1142 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1024 g p hp

@[reducible] noncomputable def ec73979_3284_1_1143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_998 g T p

@[reducible] noncomputable def ec73979_3284_1_1145 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1033 g T p

@[reducible] noncomputable def ec73979_3284_1_1146 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1000 g p hp

@[reducible] noncomputable def ec73979_3284_1_1147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1010 g T p

@[reducible] noncomputable def ec73979_3284_1_1148 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_992 g p hp

@[reducible] noncomputable def ec73979_3284_1_1149 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_993 g p hp

@[reducible] noncomputable def ec73979_3284_1_1150 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1030 g T p

@[reducible] noncomputable def ec73979_3284_1_1151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1006 g T p

@[reducible] noncomputable def ec73979_3284_1_1152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1027 g T p

@[reducible] noncomputable def ec73979_3284_1_1153 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1041 g p hp

@[reducible] noncomputable def ec73979_3284_1_1154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1034 g T p

@[reducible] noncomputable def ec73979_3284_1_1155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1015 g T p

@[reducible] noncomputable def ec73979_3284_1_1156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1025 g T p

@[reducible] noncomputable def ec73979_3284_1_1157 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1009 g p hp

@[reducible] noncomputable def ec73979_3284_1_1158 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1007 g T p

@[reducible] noncomputable def ec73979_3284_1_1160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1016 g T p

@[reducible] noncomputable def ec73979_3284_1_1162 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_997 g T p

@[reducible] noncomputable def ec73979_3284_1_1163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1038 g T p

@[reducible] noncomputable def ec73979_3284_1_1164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1035 g T p

@[reducible] noncomputable def ec73979_3284_1_1165 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_991 g p hp

@[reducible] noncomputable def ec73979_3284_1_1166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1001 g T p

@[reducible] noncomputable def ec73979_3284_1_1167 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1022 g p hp

@[reducible] noncomputable def ec73979_3284_1_1168 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1029 g p hp

@[reducible] noncomputable def ec73979_3284_1_1169 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1012 g p hp

@[reducible] noncomputable def ec73979_3284_1_1171 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1011 g T p

@[reducible] noncomputable def ec73979_3284_1_1173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1031 g T p

@[reducible] noncomputable def ec73979_3284_1_1174 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1005 g p hp

@[reducible] noncomputable def ec73979_3284_1_1175 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1046 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1176 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1049 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1177 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_1048 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_1178 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1043 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1179 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1044 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1180 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1047 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1181 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1050 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1182 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1062 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1183 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1052 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1184 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1053 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1185 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1051 g ι z p hp

@[reducible] noncomputable def ec73979_3284_1_1186 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1058 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1187 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1065 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1188 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1060 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1189 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1055 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_1190 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1059 g T p hp F U

@[reducible] noncomputable def ec73979_3284_1_1191 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_1056 g ι z star p hp F

@[reducible] noncomputable def ec73979_3284_1_1192 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) ↦ ec73979_3284_1_1057 g ι ec_h0 z star T p

@[reducible] noncomputable def ec73979_3284_1_1193 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1061 g ι z star p hp U

@[reducible] noncomputable def ec73979_3284_1_1194 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1066 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1195 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1067 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1196 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1063 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1197 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1064 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1198 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1113 g T

@[reducible] noncomputable def ec73979_3284_1_1199 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1085 g p

@[reducible] noncomputable def ec73979_3284_1_1200 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1098 g p

@[reducible] noncomputable def ec73979_3284_1_1202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1105 g p

@[reducible] noncomputable def ec73979_3284_1_1203 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1101 g p

@[reducible] noncomputable def ec73979_3284_1_1204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1115 g p

@[reducible] noncomputable def ec73979_3284_1_1205 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1092 g p

@[reducible] noncomputable def ec73979_3284_1_1207 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1089 g p

@[reducible] noncomputable def ec73979_3284_1_1208 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1110 g p

@[reducible] noncomputable def ec73979_3284_1_1209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1111 g p

@[reducible] noncomputable def ec73979_3284_1_1210 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1104 g p

@[reducible] noncomputable def ec73979_3284_1_1211 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1093 g p

@[reducible] noncomputable def ec73979_3284_1_1212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1117 g p

@[reducible] noncomputable def ec73979_3284_1_1214 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1071 g p

@[reducible] noncomputable def ec73979_3284_1_1217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1097 g p

@[reducible] noncomputable def ec73979_3284_1_1218 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1078 g p

@[reducible] noncomputable def ec73979_3284_1_1219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1103 g T

@[reducible] noncomputable def ec73979_3284_1_1220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1094 g p

@[reducible] noncomputable def ec73979_3284_1_1221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_1091 g p

@[reducible] noncomputable def ec73979_3284_1_1222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1081 g p

@[reducible] noncomputable def ec73979_3284_1_1227 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1108 g p

@[reducible] noncomputable def ec73979_3284_1_1231 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1114 g p

@[reducible] noncomputable def ec73979_3284_1_1233 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1088 g p

@[reducible] noncomputable def ec73979_3284_1_1234 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1109 g p

@[reducible] noncomputable def ec73979_3284_1_1235 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1087 g p

@[reducible] noncomputable def ec73979_3284_1_1236 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1072 g p

@[reducible] noncomputable def ec73979_3284_1_1237 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1118 g p

@[reducible] noncomputable def ec73979_3284_1_1240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1095 g p

@[reducible] noncomputable def ec73979_3284_1_1242 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1116 g p

@[reducible] noncomputable def ec73979_3284_1_1244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1090 g p

@[reducible] noncomputable def ec73979_3284_1_1245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1096 g T

@[reducible] noncomputable def ec73979_3284_1_1246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1106 g p

@[reducible] noncomputable def ec73979_3284_1_1249 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1122 g p hp

@[reducible] noncomputable def ec73979_3284_1_1251 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1168 g p hp

@[reducible] noncomputable def ec73979_3284_1_1252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1160 g T p

@[reducible] noncomputable def ec73979_3284_1_1253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1151 g T p

@[reducible] noncomputable def ec73979_3284_1_1254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1129 g T p

@[reducible] noncomputable def ec73979_3284_1_1255 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1123 g p hp

@[reducible] noncomputable def ec73979_3284_1_1256 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1153 g p hp

@[reducible] noncomputable def ec73979_3284_1_1258 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1137 g T p

@[reducible] noncomputable def ec73979_3284_1_1259 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1128 g p hp

@[reducible] noncomputable def ec73979_3284_1_1261 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1149 g p hp

@[reducible] noncomputable def ec73979_3284_1_1262 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1124 g T p

@[reducible] noncomputable def ec73979_3284_1_1264 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1126 g p hp

@[reducible] noncomputable def ec73979_3284_1_1265 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1156 g T p

@[reducible] noncomputable def ec73979_3284_1_1266 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1138 g p hp

@[reducible] noncomputable def ec73979_3284_1_1267 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1120 g T p

@[reducible] noncomputable def ec73979_3284_1_1268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1130 g T p

@[reducible] noncomputable def ec73979_3284_1_1269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1143 g T p

@[reducible] noncomputable def ec73979_3284_1_1270 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1152 g T p

@[reducible] noncomputable def ec73979_3284_1_1271 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1173 g T p

@[reducible] noncomputable def ec73979_3284_1_1272 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1132 g T p

@[reducible] noncomputable def ec73979_3284_1_1273 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1163 g T p

@[reducible] noncomputable def ec73979_3284_1_1274 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1169 g p hp

@[reducible] noncomputable def ec73979_3284_1_1275 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1148 g p hp

@[reducible] noncomputable def ec73979_3284_1_1276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1131 g T p

@[reducible] noncomputable def ec73979_3284_1_1277 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1158 g T p

@[reducible] noncomputable def ec73979_3284_1_1278 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1141 g T p

@[reducible] noncomputable def ec73979_3284_1_1279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1147 g T p

@[reducible] noncomputable def ec73979_3284_1_1282 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1150 g T p

@[reducible] noncomputable def ec73979_3284_1_1283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1145 g T p

@[reducible] noncomputable def ec73979_3284_1_1284 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1166 g T p

@[reducible] noncomputable def ec73979_3284_1_1286 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1157 g p hp

@[reducible] noncomputable def ec73979_3284_1_1287 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1121 g p hp

@[reducible] noncomputable def ec73979_3284_1_1288 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1119 g p hp

@[reducible] noncomputable def ec73979_3284_1_1289 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1142 g p hp

@[reducible] noncomputable def ec73979_3284_1_1290 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1146 g p hp

@[reducible] noncomputable def ec73979_3284_1_1291 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1164 g T p

@[reducible] noncomputable def ec73979_3284_1_1292 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1174 g p hp

@[reducible] noncomputable def ec73979_3284_1_1293 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1165 g p hp

@[reducible] noncomputable def ec73979_3284_1_1294 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1125 g p hp

@[reducible] noncomputable def ec73979_3284_1_1296 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1154 g T p

@[reducible] noncomputable def ec73979_3284_1_1297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1155 g T p

@[reducible] noncomputable def ec73979_3284_1_1298 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1171 g T p

@[reducible] noncomputable def ec73979_3284_1_1299 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1162 g T p

@[reducible] noncomputable def ec73979_3284_1_1301 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1135 g T p

@[reducible] noncomputable def ec73979_3284_1_1304 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1181 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1305 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1180 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1306 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1175 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1307 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1179 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1308 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1176 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1309 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1178 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1310 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_1177 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_1311 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1182 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1312 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1183 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1313 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1187 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1314 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1186 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1315 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1188 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1316 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1184 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1317 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1185 g ι z p hp

@[reducible] noncomputable def ec73979_3284_1_1318 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1189 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_1319 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1190 g T p hp F U

@[reducible] noncomputable def ec73979_3284_1_1320 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) ↦ ec73979_3284_1_1192 g ι ec_h0 z star T p

@[reducible] noncomputable def ec73979_3284_1_1321 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1193 g ι z star p hp U

@[reducible] noncomputable def ec73979_3284_1_1322 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_1191 g ι z star p hp F

@[reducible] noncomputable def ec73979_3284_1_1323 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1197 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1324 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1196 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1325 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1194 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1326 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1195 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1327 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1203 g p

@[reducible] noncomputable def ec73979_3284_1_1328 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1245 g T

@[reducible] noncomputable def ec73979_3284_1_1330 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1205 g p

@[reducible] noncomputable def ec73979_3284_1_1331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_1221 g p

@[reducible] noncomputable def ec73979_3284_1_1335 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1231 g p

@[reducible] noncomputable def ec73979_3284_1_1336 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1235 g p

@[reducible] noncomputable def ec73979_3284_1_1338 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1207 g p

@[reducible] noncomputable def ec73979_3284_1_1339 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1218 g p

@[reducible] noncomputable def ec73979_3284_1_1340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1212 g p

@[reducible] noncomputable def ec73979_3284_1_1342 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1244 g p

@[reducible] noncomputable def ec73979_3284_1_1343 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1210 g p

@[reducible] noncomputable def ec73979_3284_1_1344 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1222 g p

@[reducible] noncomputable def ec73979_3284_1_1345 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1219 g T

@[reducible] noncomputable def ec73979_3284_1_1347 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1217 g p

@[reducible] noncomputable def ec73979_3284_1_1348 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1246 g p

@[reducible] noncomputable def ec73979_3284_1_1349 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1237 g p

@[reducible] noncomputable def ec73979_3284_1_1351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1227 g p

@[reducible] noncomputable def ec73979_3284_1_1353 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1233 g p

@[reducible] noncomputable def ec73979_3284_1_1354 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1199 g p

@[reducible] noncomputable def ec73979_3284_1_1355 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1214 g p

@[reducible] noncomputable def ec73979_3284_1_1356 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1208 g p

@[reducible] noncomputable def ec73979_3284_1_1358 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1242 g p

@[reducible] noncomputable def ec73979_3284_1_1359 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1204 g p

@[reducible] noncomputable def ec73979_3284_1_1360 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1200 g p

@[reducible] noncomputable def ec73979_3284_1_1363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1240 g p

@[reducible] noncomputable def ec73979_3284_1_1364 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1220 g p

@[reducible] noncomputable def ec73979_3284_1_1367 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1236 g p

@[reducible] noncomputable def ec73979_3284_1_1368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1209 g p

@[reducible] noncomputable def ec73979_3284_1_1369 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1198 g T

@[reducible] noncomputable def ec73979_3284_1_1371 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1234 g p

@[reducible] noncomputable def ec73979_3284_1_1372 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1211 g p

@[reducible] noncomputable def ec73979_3284_1_1373 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1202 g p

@[reducible] noncomputable def ec73979_3284_1_1378 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1275 g p hp

@[reducible] noncomputable def ec73979_3284_1_1379 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1254 g T p

@[reducible] noncomputable def ec73979_3284_1_1380 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1264 g p hp

@[reducible] noncomputable def ec73979_3284_1_1381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1262 g T p

@[reducible] noncomputable def ec73979_3284_1_1382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1267 g T p

@[reducible] noncomputable def ec73979_3284_1_1385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1268 g T p

@[reducible] noncomputable def ec73979_3284_1_1386 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1255 g p hp

@[reducible] noncomputable def ec73979_3284_1_1388 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1270 g T p

@[reducible] noncomputable def ec73979_3284_1_1390 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1290 g p hp

@[reducible] noncomputable def ec73979_3284_1_1391 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1292 g p hp

@[reducible] noncomputable def ec73979_3284_1_1393 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1277 g T p

@[reducible] noncomputable def ec73979_3284_1_1394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1282 g T p

@[reducible] noncomputable def ec73979_3284_1_1395 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1297 g T p

@[reducible] noncomputable def ec73979_3284_1_1396 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1289 g p hp

@[reducible] noncomputable def ec73979_3284_1_1397 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1286 g p hp

@[reducible] noncomputable def ec73979_3284_1_1399 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1259 g p hp

@[reducible] noncomputable def ec73979_3284_1_1400 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1266 g p hp

@[reducible] noncomputable def ec73979_3284_1_1401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1252 g T p

@[reducible] noncomputable def ec73979_3284_1_1402 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1271 g T p

@[reducible] noncomputable def ec73979_3284_1_1403 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1273 g T p

@[reducible] noncomputable def ec73979_3284_1_1405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1253 g T p

@[reducible] noncomputable def ec73979_3284_1_1407 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1301 g T p

@[reducible] noncomputable def ec73979_3284_1_1408 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1279 g T p

@[reducible] noncomputable def ec73979_3284_1_1409 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1261 g p hp

@[reducible] noncomputable def ec73979_3284_1_1410 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1291 g T p

@[reducible] noncomputable def ec73979_3284_1_1411 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1258 g T p

@[reducible] noncomputable def ec73979_3284_1_1412 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1256 g p hp

@[reducible] noncomputable def ec73979_3284_1_1413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1298 g T p

@[reducible] noncomputable def ec73979_3284_1_1414 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1294 g p hp

@[reducible] noncomputable def ec73979_3284_1_1415 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1284 g T p

@[reducible] noncomputable def ec73979_3284_1_1416 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1249 g p hp

@[reducible] noncomputable def ec73979_3284_1_1417 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1287 g p hp

@[reducible] noncomputable def ec73979_3284_1_1418 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1272 g T p

@[reducible] noncomputable def ec73979_3284_1_1419 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1251 g p hp

@[reducible] noncomputable def ec73979_3284_1_1420 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1288 g p hp

@[reducible] noncomputable def ec73979_3284_1_1421 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1269 g T p

@[reducible] noncomputable def ec73979_3284_1_1424 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1276 g T p

@[reducible] noncomputable def ec73979_3284_1_1425 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1278 g T p

@[reducible] noncomputable def ec73979_3284_1_1427 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1293 g p hp

@[reducible] noncomputable def ec73979_3284_1_1428 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1299 g T p

@[reducible] noncomputable def ec73979_3284_1_1429 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1296 g T p

@[reducible] noncomputable def ec73979_3284_1_1430 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1265 g T p

@[reducible] noncomputable def ec73979_3284_1_1431 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1283 g T p

@[reducible] noncomputable def ec73979_3284_1_1432 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1274 g p hp

@[reducible] noncomputable def ec73979_3284_1_1433 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1307 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1434 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1306 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1435 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_1310 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_1436 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1304 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1437 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1305 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1438 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1309 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1439 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1308 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1440 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1314 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1441 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1316 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1442 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1311 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1443 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1313 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1444 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1317 g ι z p hp

@[reducible] noncomputable def ec73979_3284_1_1445 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1312 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1446 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1315 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1447 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1318 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_1448 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1319 g T p hp F U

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

@[reducible] noncomputable def ec24948_3334_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1292_1_221 :
    Nat :=
  Nat.add ec74239_1292_1_195 ec74239_1292_1_197

theorem ec74239_1292_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec74239_1292_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_1292_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 39614078674587999085190971392) ec74239_1292_1_85 (ec74239_1292_1_204 P) (Nat.add ec74239_1292_1_221 ec74239_1292_1_223) (ec74239_1292_1_217 P ec74239_1292_1_221 ec74239_1292_1_223 Bool.true Bool.true (ec74239_1292_1_217 P ec74239_1292_1_195 ec74239_1292_1_197 Bool.true Bool.false (ec74239_1292_1_217 P ec74239_1292_1_168 ec74239_1292_1_126 Bool.false Bool.true (ec74239_1292_1_216 P ec74239_1292_1_165 Bool.false (nat_lit 536870911) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_1292_1_211 P) (ec74239_1292_1_36 P) (ec74239_1292_1_119 P) ec74239_1292_1_128 ec74239_1292_1_132 (ec74239_1292_1_212 P ec74239_1292_1_54 (ec74239_1292_1_36 P) (ec74239_1292_1_155 P) (ec74239_1292_1_231 P)) (ec74239_1292_1_209 P ec74239_1292_1_76 (ec74239_1292_1_119 P) (ec74239_1292_1_194 P) (ec74239_1292_1_208 P)) (ec74239_1292_1_24 (nat_lit 0) (ec74239_1292_1_15 P) (ec74239_1292_1_106 P) (ec74239_1292_1_23 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec74239_1292_1_65 (ec74239_1292_1_196 P) (Nat.add ec74239_1292_1_180 ec74239_1292_1_173) (ec74239_1292_1_15 P) (ec74239_1292_1_106 P) (ec74239_1292_1_73 ec74239_1292_1_20) (ec74239_1292_1_71 ec74239_1292_1_56) (ec74239_1292_1_202 P ec74239_1292_1_20 (ec74239_1292_1_15 P) (ec74239_1292_1_117 P) (ec74239_1292_1_228 P)) (ec74239_1292_1_199 P ec74239_1292_1_56 (ec74239_1292_1_106 P) (ec74239_1292_1_176 P) (ec74239_1292_1_201 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec74239_1292_1_203 P ec74239_1292_1_180 ec74239_1292_1_173 Bool.false Bool.true (ec74239_1292_1_203 P ec74239_1292_1_139 ec74239_1292_1_146 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_1292_1_200 P) (ec74239_1292_1_15 P) (ec74239_1292_1_45 P) ec74239_1292_1_94 ec74239_1292_1_82 (ec74239_1292_1_199 P ec74239_1292_1_20 (ec74239_1292_1_15 P) (ec74239_1292_1_117 P) (ec74239_1292_1_228 P)) (ec74239_1292_1_202 P ec74239_1292_1_8 (ec74239_1292_1_45 P) (ec74239_1292_1_55 P) (ec74239_1292_1_232 P)) (ec74239_1292_1_29 P).2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_1292_1_200 P) (ec74239_1292_1_125 P) (ec74239_1292_1_106 P) ec74239_1292_1_99 ec74239_1292_1_115 (ec74239_1292_1_199 P ec74239_1292_1_38 (ec74239_1292_1_125 P) (ec74239_1292_1_141 P) (ec74239_1292_1_224 P)) (ec74239_1292_1_202 P ec74239_1292_1_56 (ec74239_1292_1_106 P) (ec74239_1292_1_176 P) (ec74239_1292_1_201 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_1292_1_106 P)).2)) (ec74239_1292_1_203 P ec74239_1292_1_133 ec74239_1292_1_138 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_1292_1_200 P) (ec74239_1292_1_45 P) (ec74239_1292_1_10 P) ec74239_1292_1_86 ec74239_1292_1_80 (ec74239_1292_1_199 P ec74239_1292_1_8 (ec74239_1292_1_45 P) (ec74239_1292_1_55 P) (ec74239_1292_1_232 P)) (ec74239_1292_1_202 P (nat_lit 1) (ec74239_1292_1_10 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec74239_1292_1_233 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_1292_1_32 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K_lo P) (ec74239_1292_1_34 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_1292_1_200 P) (ec74239_1292_1_10 P) (ec74239_1292_1_125 P) ec74239_1292_1_78 ec74239_1292_1_102 (ec74239_1292_1_199 P (nat_lit 1) (ec74239_1292_1_10 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec74239_1292_1_233 P)) (ec74239_1292_1_202 P ec74239_1292_1_38 (ec74239_1292_1_125 P) (ec74239_1292_1_141 P) (ec74239_1292_1_224 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1292_1_108 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec74239_1292_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_1292_1_32 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1292_1_34 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K_lo P)))))))))) (ec74239_1292_1_216 P ec74239_1292_1_112 Bool.true (nat_lit 9903519668646997214140301311) (ec74239_1292_1_215 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_1292_1_31 (nat_lit 0) ec74239_1292_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_1292_1_211 P)) (ec74239_1292_1_237 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec74239_1292_1_217 P ec74239_1292_1_166 ec74239_1292_1_163 Bool.false Bool.false (ec74239_1292_1_216 P ec74239_1292_1_164 Bool.false (nat_lit 536870911) (ec74239_1292_1_219 P (ec74239_1292_1_11 P) (ec74239_1292_1_36 P) ec74239_1292_1_129 ec74239_1292_1_127 (ec74239_1292_1_212 P ec74239_1292_1_63 (ec74239_1292_1_11 P) (ec74239_1292_1_174 P) (ec74239_1292_1_226 P)) (ec74239_1292_1_209 P ec74239_1292_1_54 (ec74239_1292_1_36 P) (ec74239_1292_1_155 P) (ec74239_1292_1_231 P)) (ec74239_1292_1_23 P).2)) (ec74239_1292_1_216 P ec74239_1292_1_158 Bool.false (nat_lit 536870911) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_1292_1_211 P) (ec74239_1292_1_119 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec74239_1292_1_19 P)) ec74239_1292_1_134 ec74239_1292_1_105 (ec74239_1292_1_212 P ec74239_1292_1_76 (ec74239_1292_1_119 P) (ec74239_1292_1_194 P) (ec74239_1292_1_208 P)) (ec74239_1292_1_213 P (ec74239_1292_1_19 P) ec74239_1292_1_92 (nat_lit 280) (ec74239_1292_1_209 P (nat_lit 1) (ec74239_1292_1_19 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39614078674587999085190971392)) (ec74239_1292_1_238 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec74239_1292_1_2 P) ec74239_1292_1_16 (@Eq.refl.{1} Bool Bool.true)).2.2.1)))) (ec74239_1292_1_241 P)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma digit_lower_bound : exp (P.σ.S ^ 280) ≤ P.K := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec74239_1292_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (ec74239_1292_1_242 P))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


