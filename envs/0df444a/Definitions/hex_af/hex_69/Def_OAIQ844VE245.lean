-- Prove2me | Definitions.hex_af.hex_69.Def_OAIQ844VE245
-- name    : OAIQ844VE245
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:55:24.962975+00:00
-- url     : https://prove2.me/theorems/af69db6f-0b25-5261-94c9-26a205846926
-- title:
--   Definitions bundle OAIQ844VE245 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 349 declarations of OpenAI's Lean: 128 definitions, 4 instances and 217 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_233`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_234`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_250`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_251`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_254`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_255`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_273`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_275`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_280`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_285`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_292`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_293`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_294`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_295`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_297`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_299` and 88 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`Transcendence_Geo_Topos_AbSingle`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Topos/AbSingle.lean), [`Transcendence_Geo_Topos_AbStep`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Topos/AbStep.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE214` and `OAIQ844VE226` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE258`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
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
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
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
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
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
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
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
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_05.hex_3e.Def_OAIQ844VE214
import Definitions.hex_0c.hex_f0.Def_OAIQ844VE226

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

section
variable (p : ℕ)

lemma energy_base : Deg (energy p) 0 (g.base p) := by
  have h : Deg 0 0 g.m₀ := fun _ _ ↦ le_of_eq (OAI.NumberTheory.ABC.Witt.weight_zero _)
  refine h.aeval (fun i ↦ Deg.X ?_)
  simp [energy]

end

@[reducible] noncomputable def ec73979_1394_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_63

@[reducible] noncomputable def ec73979_1394_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_58

@[reducible] noncomputable def ec73979_1394_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_58

@[reducible] noncomputable def ec73979_1394_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_63

@[reducible] noncomputable def ec73979_1394_1_77 :
    Nat :=
  ec73979_1394_1_72 (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_79 :
    Nat :=
  ec73979_1394_1_69 (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_81 :
    Nat :=
  ec73979_1394_1_70 (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_82 :
    Nat :=
  ec73979_1394_1_68 (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_90 :
    Nat :=
  ec73979_1394_1_70 ec73979_1394_1_29

@[reducible] noncomputable def ec73979_1394_1_91 :
    Nat :=
  Nat.add (nat_lit 0) ec73979_1394_1_81

@[reducible] noncomputable def ec73979_1394_1_94 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec73979_1394_1_82

@[reducible] noncomputable def ec73979_1394_1_95 :
    Nat :=
  Nat.add (nat_lit 0) ec73979_1394_1_77

@[reducible] noncomputable def ec73979_1394_1_96 :
    Nat :=
  ec73979_1394_1_72 ec73979_1394_1_5

@[reducible] noncomputable def ec73979_1394_1_97 :
    Nat :=
  Nat.mul (nat_lit 4) ec73979_1394_1_79

@[reducible] noncomputable def ec73979_1394_1_113 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec73979_1394_1_95

@[reducible] noncomputable def ec73979_1394_1_117 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec73979_1394_1_91

theorem ec73979_1394_1_120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_66)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73979_1394_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_66) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_66 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec73979_1394_1_139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec73979_1394_1_89 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73979_1394_1_89 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

@[reducible] noncomputable def ec73979_1394_1_152 :
    Nat :=
  Nat.add ec73979_1394_1_94 ec73979_1394_1_96

theorem ec73979_1394_1_154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_141 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_141 g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73979_1394_1_141 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_141 g))) (And (@LT.lt.{0} Real Real.instLT (ec73979_1394_1_141 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_141 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73979_1394_1_141 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_141 g))) (@LE.le.{0} Real Real.instLE (ec73979_1394_1_141 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_141 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec73979_1394_1_141 g)

@[reducible] noncomputable def ec73979_1394_1_157 :
    Nat :=
  Nat.add ec73979_1394_1_97 ec73979_1394_1_90

theorem ec73979_1394_1_185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73979_1394_1_156 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec73979_1394_1_156 g) ec73979_1394_1_57)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec73979_1394_1_156 g) ec73979_1394_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73979_1394_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_156 g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73979_1394_1_156 g) → @LE.le.{0} Real Real.instLE (ec73979_1394_1_156 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec73979_1394_1_156 g) ec73979_1394_1_57) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec73979_1394_1_156 g) ec73979_1394_1_57 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec73979_1394_1_197 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g) ec73979_1394_1_58 (ec73979_1394_1_181 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g)

theorem ec73979_1394_1_199 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_58 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g)

theorem ec73979_1394_1_202 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_58 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g)

theorem ec73979_1394_1_207 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_201 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_201 g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73979_1394_1_201 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_201 g))) (And (@LT.lt.{0} Real Real.instLT (ec73979_1394_1_201 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_201 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73979_1394_1_201 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_201 g))) (@LE.le.{0} Real Real.instLE (ec73979_1394_1_201 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec73979_1394_1_201 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec73979_1394_1_201 g)

@[reducible] noncomputable def ec73979_1394_1_217 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211

@[reducible] noncomputable def ec73979_1394_1_219 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211

@[reducible] noncomputable def ec73979_1394_1_220 :
    Nat :=
  ec73979_1394_1_217 (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_223 :
    Nat :=
  ec73979_1394_1_219 (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_228 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_2

@[reducible] noncomputable def ec73979_1394_1_229 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_2

@[reducible] noncomputable def ec73979_1394_1_233 :
    Nat :=
  Nat.add (nat_lit 0) ec73979_1394_1_228

@[reducible] noncomputable def ec73979_1394_1_234 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_61

@[reducible] noncomputable def ec73979_1394_1_236 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_61

@[reducible] noncomputable def ec73979_1394_1_237 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_76

@[reducible] noncomputable def ec73979_1394_1_238 :
    Nat :=
  Nat.mul (nat_lit 594) ec73979_1394_1_236

@[reducible] noncomputable def ec73979_1394_1_239 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_76

@[reducible] noncomputable def ec73979_1394_1_240 :
    Nat :=
  ec73979_1394_1_24 ec73979_1394_1_233

@[reducible] noncomputable def ec73979_1394_1_242 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_92

@[reducible] noncomputable def ec73979_1394_1_243 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_92

@[reducible] noncomputable def ec73979_1394_1_245 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_105

@[reducible] noncomputable def ec73979_1394_1_247 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_105

@[reducible] noncomputable def ec73979_1394_1_250 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_126

@[reducible] noncomputable def ec73979_1394_1_251 :
    Nat :=
  Nat.mul (nat_lit 10) ec73979_1394_1_247

@[reducible] noncomputable def ec73979_1394_1_254 :
    Nat :=
  Nat.mul (nat_lit 256) ec73979_1394_1_245

@[reducible] noncomputable def ec73979_1394_1_255 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_126

@[reducible] noncomputable def ec73979_1394_1_262 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_136

@[reducible] noncomputable def ec73979_1394_1_263 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_136

@[reducible] noncomputable def ec73979_1394_1_273 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_143

@[reducible] noncomputable def ec73979_1394_1_275 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_143

theorem ec73979_1394_1_278 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_257 g) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_257 g) a₂) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_26 (ec73979_1394_1_257 g)

theorem ec73979_1394_1_279 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_266 g) b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_266 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_4 (ec73979_1394_1_266 g)

@[reducible] noncomputable def ec73979_1394_1_280 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_146

@[reducible] noncomputable def ec73979_1394_1_281 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_146

@[reducible] noncomputable def ec73979_1394_1_285 :
    Nat :=
  Nat.mul (nat_lit 4) ec73979_1394_1_275

theorem ec73979_1394_1_286 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248

theorem ec73979_1394_1_287 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248

theorem ec73979_1394_1_288 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248 ec73979_1394_1_63 ec73979_1394_1_248 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248

@[reducible] noncomputable def ec73979_1394_1_292 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_162

@[reducible] noncomputable def ec73979_1394_1_293 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_162

@[reducible] noncomputable def ec73979_1394_1_294 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_168

@[reducible] noncomputable def ec73979_1394_1_295 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_168

@[reducible] noncomputable def ec73979_1394_1_296 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_170

@[reducible] noncomputable def ec73979_1394_1_297 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_170

@[reducible] noncomputable def ec73979_1394_1_298 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_176

@[reducible] noncomputable def ec73979_1394_1_299 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_176

@[reducible] noncomputable def ec73979_1394_1_301 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_184

@[reducible] noncomputable def ec73979_1394_1_302 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_184

@[reducible] noncomputable def ec73979_1394_1_303 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_188

@[reducible] noncomputable def ec73979_1394_1_304 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_188

@[reducible] noncomputable def ec73979_1394_1_307 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_191

@[reducible] noncomputable def ec73979_1394_1_308 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_191

@[reducible] noncomputable def ec73979_1394_1_309 :
    Nat :=
  Nat.mul (nat_lit 2) ec73979_1394_1_304

@[reducible] noncomputable def ec73979_1394_1_310 :
    Nat :=
  Nat.mul (nat_lit 10) ec73979_1394_1_303

@[reducible] noncomputable def ec73979_1394_1_311 :
    Nat :=
  Nat.mul (nat_lit 3) ec73979_1394_1_304

@[reducible] noncomputable def ec73979_1394_1_312 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_195

@[reducible] noncomputable def ec73979_1394_1_313 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_195

@[reducible] noncomputable def ec73979_1394_1_315 :
    Nat :=
  ec73979_1394_1_219 ec73979_1394_1_204

@[reducible] noncomputable def ec73979_1394_1_316 :
    Nat :=
  Nat.mul (nat_lit 3) ec73979_1394_1_313

@[reducible] noncomputable def ec73979_1394_1_318 :
    Nat :=
  ec73979_1394_1_217 ec73979_1394_1_204

theorem ec73979_1394_1_332 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_321 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_321 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_17 (ec73979_1394_1_321 g)

theorem ec73979_1394_1_336 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_327 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_327 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_17 (ec73979_1394_1_327 g)

theorem ec73979_1394_1_340 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec73979_1394_1_193 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec73979_1394_1_158 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73979_1394_1_193 g) (ec73979_1394_1_158 g) Bool.false (nat_lit 1) (nat_lit 0) (ec73979_1394_1_80 (ec73979_1394_1_158 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

@[reducible] noncomputable def ec73979_1394_1_342 :
    Nat :=
  Nat.add ec73979_1394_1_229 ec73979_1394_1_234

@[reducible] noncomputable def ec73979_1394_1_344 :
    Nat :=
  ec73979_1394_1_24 ec73979_1394_1_342

@[reducible] noncomputable def ec73979_1394_1_347 :
    Nat :=
  Nat.add ec73979_1394_1_223 ec73979_1394_1_255

@[reducible] noncomputable def ec73979_1394_1_349 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_347

theorem ec73979_1394_1_356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g) ec73979_1394_1_29 (ec73979_1394_1_83 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g) ec73979_1394_1_29 (ec73979_1394_1_141 g) (ec73979_1394_1_83 g) (ec73979_1394_1_197 g)

@[reducible] noncomputable def ec73979_1394_1_361 :
    Nat :=
  Nat.add ec73979_1394_1_238 ec73979_1394_1_254

@[reducible] noncomputable def ec73979_1394_1_364 :
    Nat :=
  Nat.add ec73979_1394_1_281 ec73979_1394_1_220

@[reducible] noncomputable def ec73979_1394_1_368 :
    Nat :=
  Nat.add ec73979_1394_1_251 ec73979_1394_1_242

@[reducible] noncomputable def ec73979_1394_1_369 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec73979_1394_1_361

@[reducible] noncomputable def ec73979_1394_1_370 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_364

@[reducible] noncomputable def ec73979_1394_1_371 :
    Nat :=
  ec73979_1394_1_1 ec73979_1394_1_368

@[reducible] noncomputable def ec73979_1394_1_374 :
    Nat :=
  Nat.add ec73979_1394_1_262 ec73979_1394_1_273

@[reducible] noncomputable def ec73979_1394_1_375 :
    Nat :=
  Nat.add ec73979_1394_1_236 ec73979_1394_1_304

@[reducible] noncomputable def ec73979_1394_1_376 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6079)) ec73979_1394_1_375

@[reducible] noncomputable def ec73979_1394_1_377 :
    Nat :=
  Nat.add ec73979_1394_1_293 ec73979_1394_1_280

@[reducible] noncomputable def ec73979_1394_1_379 :
    Nat :=
  Nat.add ec73979_1394_1_310 ec73979_1394_1_243

@[reducible] noncomputable def ec73979_1394_1_382 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_377

theorem ec73979_1394_1_387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_265 g) ec73979_1394_1_108) (ec73979_1394_1_265 g) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_265 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_1394_1_108)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_1394_1_265 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_4 (ec73979_1394_1_265 g) ec73979_1394_1_108 (ec73979_1394_1_265 g)

@[reducible] noncomputable def ec73979_1394_1_388 :
    Nat :=
  Nat.add ec73979_1394_1_273 ec73979_1394_1_299

@[reducible] noncomputable def ec73979_1394_1_389 :
    Nat :=
  Nat.add ec73979_1394_1_239 ec73979_1394_1_318

theorem ec73979_1394_1_390 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_380 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_380 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_17 (ec73979_1394_1_380 g)

theorem ec73979_1394_1_391 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_381 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_381 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_17 (ec73979_1394_1_381 g)

theorem ec73979_1394_1_393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_378 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_378 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_17 (ec73979_1394_1_378 g)

@[reducible] noncomputable def ec73979_1394_1_397 :
    Nat :=
  ec73979_1394_1_1 ec73979_1394_1_389

@[reducible] noncomputable def ec73979_1394_1_399 :
    Nat :=
  Nat.add ec73979_1394_1_295 ec73979_1394_1_296

theorem ec73979_1394_1_400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_392 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_392 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_392 g T)

@[reducible] noncomputable def ec73979_1394_1_403 :
    Nat :=
  Nat.add ec73979_1394_1_294 ec73979_1394_1_301

@[reducible] noncomputable def ec73979_1394_1_404 :
    Nat :=
  Nat.add ec73979_1394_1_285 ec73979_1394_1_312

@[reducible] noncomputable def ec73979_1394_1_406 :
    Nat :=
  Nat.add ec73979_1394_1_315 ec73979_1394_1_273

@[reducible] noncomputable def ec73979_1394_1_407 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_403

@[reducible] noncomputable def ec73979_1394_1_409 :
    Nat :=
  ec73979_1394_1_1 ec73979_1394_1_406

@[reducible] noncomputable def ec73979_1394_1_412 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 191)) ec73979_1394_1_404

@[reducible] noncomputable def ec73979_1394_1_415 :
    Nat :=
  Nat.add ec73979_1394_1_297 ec73979_1394_1_311

@[reducible] noncomputable def ec73979_1394_1_418 :
    Nat :=
  Nat.add ec73979_1394_1_298 ec73979_1394_1_309

@[reducible] noncomputable def ec73979_1394_1_420 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_415

@[reducible] noncomputable def ec73979_1394_1_421 :
    Nat :=
  Nat.add ec73979_1394_1_302 ec73979_1394_1_307

@[reducible] noncomputable def ec73979_1394_1_425 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_418

theorem ec73979_1394_1_427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec73979_1394_1_249 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec73979_1394_1_213 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73979_1394_1_249 g) (ec73979_1394_1_213 g) Bool.false (nat_lit 1) (nat_lit 0) (ec73979_1394_1_80 (ec73979_1394_1_213 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

@[reducible] noncomputable def ec73979_1394_1_430 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_421

@[reducible] noncomputable def ec73979_1394_1_431 :
    Nat :=
  Nat.add ec73979_1394_1_349 ec73979_1394_1_240

@[reducible] noncomputable def ec73979_1394_1_435 :
    Nat :=
  Nat.add ec73979_1394_1_316 ec73979_1394_1_308

@[reducible] noncomputable def ec73979_1394_1_436 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_435

@[reducible] noncomputable def ec73979_1394_1_439 :
    Nat :=
  Nat.add ec73979_1394_1_250 ec73979_1394_1_374

theorem ec73979_1394_1_440 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248 ec73979_1394_1_5 ec73979_1394_1_103 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248 ec73979_1394_1_5 ec73979_1394_1_198 ec73979_1394_1_103 ec73979_1394_1_288

@[reducible] noncomputable def ec73979_1394_1_444 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_439

@[reducible] noncomputable def ec73979_1394_1_445 :
    Nat :=
  Nat.add ec73979_1394_1_379 ec73979_1394_1_237

theorem ec73979_1394_1_446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_441 g P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_441 g P) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_441 g P)

theorem ec73979_1394_1_447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_442 g P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_442 g P) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_442 g P)

@[reducible] noncomputable def ec73979_1394_1_449 :
    Nat :=
  ec73979_1394_1_1 ec73979_1394_1_445

@[reducible] noncomputable def ec73979_1394_1_451 :
    Nat :=
  Nat.add ec73979_1394_1_263 ec73979_1394_1_399

@[reducible] noncomputable def ec73979_1394_1_454 :
    Nat :=
  Nat.add ec73979_1394_1_292 ec73979_1394_1_388

@[reducible] noncomputable def ec73979_1394_1_457 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_451

@[reducible] noncomputable def ec73979_1394_1_460 :
    Nat :=
  ec73979_1394_1_39 ec73979_1394_1_454

theorem ec73979_1394_1_461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116) ec73979_1394_1_110) ec73979_1394_1_108) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116) ec73979_1394_1_110) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_33 ec73979_1394_1_110 ec73979_1394_1_108 ec73979_1394_1_110 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116 ec73979_1394_1_411

@[reducible] noncomputable def ec73979_1394_1_473 :
    Nat :=
  Nat.add ec73979_1394_1_370 ec73979_1394_1_382

@[reducible] noncomputable def ec73979_1394_1_477 :
    Nat :=
  Nat.add ec73979_1394_1_369 ec73979_1394_1_409

@[reducible] noncomputable def ec73979_1394_1_481 :
    Nat :=
  Nat.add ec73979_1394_1_430 ec73979_1394_1_376

@[reducible] noncomputable def ec73979_1394_1_482 :
    Nat :=
  Nat.add ec73979_1394_1_407 ec73979_1394_1_420

@[reducible] noncomputable def ec73979_1394_1_483 :
    Nat :=
  Nat.add ec73979_1394_1_449 ec73979_1394_1_371

@[reducible] noncomputable def ec73979_1394_1_484 :
    Nat :=
  Nat.add ec73979_1394_1_436 ec73979_1394_1_412

@[reducible] noncomputable def ec73979_1394_1_485 :
    Nat :=
  Nat.add ec73979_1394_1_344 ec73979_1394_1_473

@[reducible] noncomputable def ec73979_1394_1_489 :
    Nat :=
  Nat.add ec73979_1394_1_444 ec73979_1394_1_457

@[reducible] noncomputable def ec73979_1394_1_491 :
    Nat :=
  Nat.add ec73979_1394_1_397 ec73979_1394_1_483

@[reducible] noncomputable def ec73979_1394_1_492 :
    Nat :=
  Nat.add ec73979_1394_1_425 ec73979_1394_1_481

theorem ec73979_1394_1_495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_115 (ec73979_1394_1_467 g P T)) (ec73979_1394_1_467 g P T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec73979_1394_1_115) (ec73979_1394_1_467 g P T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec73979_1394_1_467 g P T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_133 (ec73979_1394_1_467 g P T) (ec73979_1394_1_467 g P T)

@[reducible] noncomputable def ec73979_1394_1_499 :
    Nat :=
  Nat.add ec73979_1394_1_431 ec73979_1394_1_485

@[reducible] noncomputable def ec73979_1394_1_502 :
    Nat :=
  Nat.add ec73979_1394_1_460 ec73979_1394_1_489

@[reducible] noncomputable def ec73979_1394_1_508 :
    Nat :=
  Nat.add ec73979_1394_1_482 ec73979_1394_1_492

@[reducible] noncomputable def ec73979_1394_1_509 :
    Nat :=
  Nat.add ec73979_1394_1_484 ec73979_1394_1_491

theorem ec73979_1394_1_511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_257 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_34 (ec73979_1394_1_257 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116 ec73979_1394_1_127 (@Eq.mpr.{0} (ec73979_1394_1_272 g (ec73979_1394_1_257 g)) (ec73979_1394_1_272 g (ec73979_1394_1_257 g)) (@id.{0} (@Eq.{1} Prop (ec73979_1394_1_272 g (ec73979_1394_1_257 g)) (ec73979_1394_1_272 g (ec73979_1394_1_257 g))) (ec73979_1394_1_175 (fun (_a : Real) ↦ ec73979_1394_1_272 g (ec73979_1394_1_225 g _a)) ec73979_1394_1_215)) (@Eq.refl.{1} Real (ec73979_1394_1_257 g)))

theorem ec73979_1394_1_513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_258 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_34 (ec73979_1394_1_258 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec73979_1394_1_116 ec73979_1394_1_127 (@Eq.mpr.{0} (ec73979_1394_1_270 g (ec73979_1394_1_258 g)) (ec73979_1394_1_270 g (ec73979_1394_1_258 g)) (@id.{0} (@Eq.{1} Prop (ec73979_1394_1_270 g (ec73979_1394_1_258 g)) (ec73979_1394_1_270 g (ec73979_1394_1_258 g))) (ec73979_1394_1_175 (fun (_a : Real) ↦ ec73979_1394_1_270 g (ec73979_1394_1_226 g _a)) ec73979_1394_1_215)) (@Eq.refl.{1} Real (ec73979_1394_1_258 g)))

@[reducible] noncomputable def ec73979_1394_1_518 :
    Nat :=
  Nat.add ec73979_1394_1_477 ec73979_1394_1_502

theorem ec73979_1394_1_520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_257 g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_261 g) ec73979_1394_1_115)) (ec73979_1394_1_381 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec73979_1394_1_20 (ec73979_1394_1_257 g) (ec73979_1394_1_261 g) ec73979_1394_1_115 (ec73979_1394_1_354 g) ec73979_1394_1_115 (ec73979_1394_1_381 g) (@ec73979_1394_1_129 (ec73979_1394_1_261 g) (ec73979_1394_1_261 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116 (ec73979_1394_1_210 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116 ec73979_1394_1_408)) (ec73979_1394_1_9 (ec73979_1394_1_257 g)) (ec73979_1394_1_391 g)

theorem ec73979_1394_1_522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)

theorem ec73979_1394_1_523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)

theorem ec73979_1394_1_525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_211 (ec73979_1394_1_521 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)

theorem ec73979_1394_1_526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)

theorem ec73979_1394_1_527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec73979_1394_1_524 g)

theorem ec73979_1394_1_528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73979_1394_1_524 g)

theorem ec73979_1394_1_529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec73979_1394_1_524 g)

theorem ec73979_1394_1_530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec73979_1394_1_524 g)

theorem ec73979_1394_1_531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73979_1394_1_524 g)

theorem ec73979_1394_1_532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec73979_1394_1_524 g)

theorem ec73979_1394_1_533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73979_1394_1_524 g)

theorem ec73979_1394_1_534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73979_1394_1_524 g)

theorem ec73979_1394_1_535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73979_1394_1_524 g)

theorem ec73979_1394_1_536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) ec73979_1394_1_48 ec73979_1394_1_304 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec73979_1394_1_48) (Nat.mul n ec73979_1394_1_304) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_529 g ec73979_1394_1_48 ec73979_1394_1_304

@[reducible] noncomputable def ec73979_1394_1_537 :
    Nat :=
  Nat.add ec73979_1394_1_499 ec73979_1394_1_508

@[reducible] noncomputable def ec73979_1394_1_538 :
    Nat :=
  Nat.add ec73979_1394_1_509 ec73979_1394_1_518

theorem ec73979_1394_1_539 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_1394_1_198 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248 (Nat.add ec73979_1394_1_113 ec73979_1394_1_152) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_1394_1_198 (nat_lit 0) (ec73979_1394_1_68 ec73979_1394_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec73979_1394_1_284) (ec73979_1394_1_286 ec73979_1394_1_5 ec73979_1394_1_198 ec73979_1394_1_103 ec73979_1394_1_288) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec73979_1394_1_284 ec73979_1394_1_113 ec73979_1394_1_152 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec73979_1394_1_284 ec73979_1394_1_95 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec73979_1394_1_284 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_1394_1_71 (nat_lit 0) ec73979_1394_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73979_1394_1_284) (ec73979_1394_1_287 (nat_lit 1) ec73979_1394_1_71 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73979_1394_1_440) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec73979_1394_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec73979_1394_1_71) ec73979_1394_1_198 ec73979_1394_1_94 ec73979_1394_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec73979_1394_1_284 ec73979_1394_1_71 ec73979_1394_1_82 (nat_lit 10000000000) (ec73979_1394_1_286 (nat_lit 1) ec73979_1394_1_71 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec73979_1394_1_440)) (ec73979_1394_1_287 ec73979_1394_1_5 ec73979_1394_1_198 ec73979_1394_1_103 ec73979_1394_1_288) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73979_1394_1_198 ec73979_1394_1_71 Bool.false (nat_lit 10000000000) (nat_lit 0) ec73979_1394_1_180)))

theorem ec73979_1394_1_540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_1394_1_198 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_539 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec73979_1394_1_541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_204 (ec73979_1394_1_519 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_204 ec73979_1394_1_205 (ec73979_1394_1_519 g) (ec73979_1394_1_525 g)

theorem ec73979_1394_1_542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73979_1394_1_193 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73979_1394_1_158 g) (ec73979_1394_1_193 g) ((ec73979_1394_1_154 g).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g) (Nat.add ec73979_1394_1_117 ec73979_1394_1_157) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73979_1394_1_141 g) (nat_lit 0) (ec73979_1394_1_69 ec73979_1394_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec73979_1394_1_200 g)) (ec73979_1394_1_202 g ec73979_1394_1_29 (ec73979_1394_1_141 g) (ec73979_1394_1_83 g) (ec73979_1394_1_197 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec73979_1394_1_200 g) ec73979_1394_1_117 ec73979_1394_1_157 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec73979_1394_1_200 g) ec73979_1394_1_91 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec73979_1394_1_200 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (nat_lit 0) ec73979_1394_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73979_1394_1_200 g)) (ec73979_1394_1_199 g (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec73979_1394_1_356 g)) (ec73979_1394_1_540 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec73979_1394_1_200 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (ec73979_1394_1_141 g) ec73979_1394_1_97 ec73979_1394_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec73979_1394_1_200 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_79 (nat_lit 4) (ec73979_1394_1_202 g (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec73979_1394_1_356 g))) (ec73979_1394_1_199 g ec73979_1394_1_29 (ec73979_1394_1_141 g) (ec73979_1394_1_83 g) (ec73979_1394_1_197 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec73979_1394_1_141 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 0) (ec73979_1394_1_139 g)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec73979_1394_1_193 g) (ec73979_1394_1_158 g) (ec73979_1394_1_340 g))

theorem ec73979_1394_1_543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_195 (ec73979_1394_1_510 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_195 (ec73979_1394_1_164 g) (ec73979_1394_1_510 g) (ec73979_1394_1_541 g)

theorem ec73979_1394_1_544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_191 (ec73979_1394_1_507 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_191 (ec73979_1394_1_208 g) (ec73979_1394_1_507 g) (ec73979_1394_1_543 g)

theorem ec73979_1394_1_546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_188 (ec73979_1394_1_505 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_188 ec73979_1394_1_48 (ec73979_1394_1_505 g) (ec73979_1394_1_544 g)

theorem ec73979_1394_1_547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) ec73979_1394_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_188) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_188 ec73979_1394_1_48 (ec73979_1394_1_505 g) (ec73979_1394_1_544 g)

theorem ec73979_1394_1_548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_184 (ec73979_1394_1_504 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_184 (ec73979_1394_1_222 g) (ec73979_1394_1_504 g) (ec73979_1394_1_546 g)

theorem ec73979_1394_1_549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_208 g)) ec73979_1394_1_307 → @Eq.{1} Real (ec73979_1394_1_222 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_208 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_302 ec73979_1394_1_307) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_532 g (ec73979_1394_1_222 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_208 g)) ec73979_1394_1_302 ec73979_1394_1_307 (ec73979_1394_1_526 g ec73979_1394_1_184 (ec73979_1394_1_222 g) (ec73979_1394_1_504 g) (ec73979_1394_1_546 g))

theorem ec73979_1394_1_552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73979_1394_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_176) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_176 ec73979_1394_1_45 (ec73979_1394_1_501 g) (ec73979_1394_1_548 g)

theorem ec73979_1394_1_553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_176 (ec73979_1394_1_501 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_176 ec73979_1394_1_45 (ec73979_1394_1_501 g) (ec73979_1394_1_548 g)

theorem ec73979_1394_1_554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) ec73979_1394_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_176) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_176 ec73979_1394_1_45 (ec73979_1394_1_501 g) (ec73979_1394_1_548 g)

theorem ec73979_1394_1_558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73979_1394_1_48) ec73979_1394_1_309 → @Eq.{1} Real ec73979_1394_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73979_1394_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_298 ec73979_1394_1_309) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_532 g ec73979_1394_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73979_1394_1_48) ec73979_1394_1_298 ec73979_1394_1_309 (ec73979_1394_1_552 g)

theorem ec73979_1394_1_559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73979_1394_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_170 ec73979_1394_1_52 (ec73979_1394_1_500 g) (ec73979_1394_1_553 g)

theorem ec73979_1394_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_170 (ec73979_1394_1_500 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_170 ec73979_1394_1_52 (ec73979_1394_1_500 g) (ec73979_1394_1_553 g)

theorem ec73979_1394_1_561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) ec73979_1394_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_170 ec73979_1394_1_52 (ec73979_1394_1_500 g) (ec73979_1394_1_553 g)

theorem ec73979_1394_1_562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_208 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73979_1394_1_164 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_316 ec73979_1394_1_308) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73979_1394_1_164 g)) (ec73979_1394_1_208 g) ec73979_1394_1_316 ec73979_1394_1_308 (ec73979_1394_1_535 g (ec73979_1394_1_164 g) ec73979_1394_1_313 (nat_lit 3) (ec73979_1394_1_526 g ec73979_1394_1_195 (ec73979_1394_1_164 g) (ec73979_1394_1_510 g) (ec73979_1394_1_541 g))) (ec73979_1394_1_522 g ec73979_1394_1_191 (ec73979_1394_1_208 g) (ec73979_1394_1_507 g) (ec73979_1394_1_543 g))

theorem ec73979_1394_1_563 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_316 ec73979_1394_1_308) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_562 g (ec73979_1394_1_185 g).2.1

theorem ec73979_1394_1_566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73979_1394_1_48) ec73979_1394_1_311 → @Eq.{1} Real ec73979_1394_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73979_1394_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_297 ec73979_1394_1_311) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_532 g ec73979_1394_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73979_1394_1_48) ec73979_1394_1_297 ec73979_1394_1_311 (ec73979_1394_1_559 g)

theorem ec73979_1394_1_567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (ec73979_1394_1_256 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_168) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_168 (ec73979_1394_1_256 g) (ec73979_1394_1_494 g) (ec73979_1394_1_560 g)

theorem ec73979_1394_1_568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_256 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_168) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_168 (ec73979_1394_1_256 g) (ec73979_1394_1_494 g) (ec73979_1394_1_560 g)

theorem ec73979_1394_1_569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_168 (ec73979_1394_1_494 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_168 (ec73979_1394_1_256 g) (ec73979_1394_1_494 g) (ec73979_1394_1_560 g)

theorem ec73979_1394_1_570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_435) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_435 Bool.false (nat_lit 63) (ec73979_1394_1_563 g)

theorem ec73979_1394_1_571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) ec73979_1394_1_52 ec73979_1394_1_296 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_256 g) ec73979_1394_1_52) (Nat.add ec73979_1394_1_295 ec73979_1394_1_296) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_530 g (ec73979_1394_1_256 g) ec73979_1394_1_52 ec73979_1394_1_295 ec73979_1394_1_296 (ec73979_1394_1_567 g)

theorem ec73979_1394_1_572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (ec73979_1394_1_222 g) ec73979_1394_1_301 → @Eq.{1} Real (ec73979_1394_1_256 g) (ec73979_1394_1_222 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_294 ec73979_1394_1_301) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_532 g (ec73979_1394_1_256 g) (ec73979_1394_1_222 g) ec73979_1394_1_294 ec73979_1394_1_301 (ec73979_1394_1_568 g)

theorem ec73979_1394_1_573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_147 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_162) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_162 (ec73979_1394_1_147 g) (ec73979_1394_1_490 g) (ec73979_1394_1_569 g)

theorem ec73979_1394_1_574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_162 (ec73979_1394_1_490 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_162 (ec73979_1394_1_147 g) (ec73979_1394_1_490 g) (ec73979_1394_1_569 g)

theorem ec73979_1394_1_575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (ec73979_1394_1_147 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_162) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_162 (ec73979_1394_1_147 g) (ec73979_1394_1_490 g) (ec73979_1394_1_569 g)

theorem ec73979_1394_1_576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_412 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_436 ec73979_1394_1_412) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_436 ec73979_1394_1_412 Bool.false Bool.false (ec73979_1394_1_570 g)

theorem ec73979_1394_1_578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_147 g))) ec73979_1394_1_293 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec73979_1394_1_524 g) (ec73979_1394_1_147 g) ec73979_1394_1_293 (ec73979_1394_1_575 g)

theorem ec73979_1394_1_579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_54 g) ec73979_1394_1_45) ec73979_1394_1_388 → @Eq.{1} Real (ec73979_1394_1_147 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_54 g) ec73979_1394_1_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_292 ec73979_1394_1_388) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_532 g (ec73979_1394_1_147 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_54 g) ec73979_1394_1_45) ec73979_1394_1_292 ec73979_1394_1_388 (ec73979_1394_1_573 g)

theorem ec73979_1394_1_580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_165 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_146) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_146 (ec73979_1394_1_165 g) (ec73979_1394_1_488 g) (ec73979_1394_1_574 g)

theorem ec73979_1394_1_581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_146 (ec73979_1394_1_488 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_146 (ec73979_1394_1_165 g) (ec73979_1394_1_488 g) (ec73979_1394_1_574 g)

theorem ec73979_1394_1_582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (ec73979_1394_1_165 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_146) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_146 (ec73979_1394_1_165 g) (ec73979_1394_1_488 g) (ec73979_1394_1_574 g)

theorem ec73979_1394_1_583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_222 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_208 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_302 ec73979_1394_1_307) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_549 g (ec73979_1394_1_526 g ec73979_1394_1_191 (ec73979_1394_1_208 g) (ec73979_1394_1_507 g) (ec73979_1394_1_543 g))

theorem ec73979_1394_1_584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_302 ec73979_1394_1_307) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_583 g (ec73979_1394_1_207 g).1

theorem ec73979_1394_1_586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (ec73979_1394_1_165 g) ec73979_1394_1_280 → @Eq.{1} Real (ec73979_1394_1_165 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_147 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_293 ec73979_1394_1_280) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_147 g)) (ec73979_1394_1_165 g) ec73979_1394_1_293 ec73979_1394_1_280 (ec73979_1394_1_578 g)

theorem ec73979_1394_1_587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (ec73979_1394_1_196 g) ec73979_1394_1_220 → @Eq.{1} Real (ec73979_1394_1_196 g) (ec73979_1394_1_165 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_281 ec73979_1394_1_220) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g (ec73979_1394_1_165 g) (ec73979_1394_1_196 g) ec73979_1394_1_281 ec73979_1394_1_220 (ec73979_1394_1_580 g)

theorem ec73979_1394_1_588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (ec73979_1394_1_54 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_143) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_143 (ec73979_1394_1_54 g) (ec73979_1394_1_486 g) (ec73979_1394_1_581 g)

theorem ec73979_1394_1_589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_54 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_143) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_143 (ec73979_1394_1_54 g) (ec73979_1394_1_486 g) (ec73979_1394_1_581 g)

theorem ec73979_1394_1_590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_143 (ec73979_1394_1_486 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_143 (ec73979_1394_1_54 g) (ec73979_1394_1_486 g) (ec73979_1394_1_581 g)

theorem ec73979_1394_1_591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_421) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_421 Bool.false (nat_lit 63) (ec73979_1394_1_584 g)

theorem ec73979_1394_1_593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73979_1394_1_54 g))) (Nat.mul (nat_lit 4) ec73979_1394_1_275) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_535 g (ec73979_1394_1_54 g) ec73979_1394_1_275 (nat_lit 4) (ec73979_1394_1_589 g)

theorem ec73979_1394_1_594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) ec73979_1394_1_45 ec73979_1394_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_54 g) ec73979_1394_1_45) (Nat.add ec73979_1394_1_273 ec73979_1394_1_299) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_530 g (ec73979_1394_1_54 g) ec73979_1394_1_45 ec73979_1394_1_273 ec73979_1394_1_299 (ec73979_1394_1_588 g)

theorem ec73979_1394_1_595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_320 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_136) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_136 (ec73979_1394_1_320 g) (ec73979_1394_1_472 g) (ec73979_1394_1_590 g)

theorem ec73979_1394_1_596 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (ec73979_1394_1_320 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_136) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_136 (ec73979_1394_1_320 g) (ec73979_1394_1_472 g) (ec73979_1394_1_590 g)

theorem ec73979_1394_1_597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_136 (ec73979_1394_1_472 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_136 (ec73979_1394_1_320 g) (ec73979_1394_1_472 g) (ec73979_1394_1_590 g)

theorem ec73979_1394_1_598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_376 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_430 ec73979_1394_1_376) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_430 ec73979_1394_1_376 Bool.false Bool.false (ec73979_1394_1_591 g)

theorem ec73979_1394_1_600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (ec73979_1394_1_164 g) ec73979_1394_1_312 → @Eq.{1} Real (ec73979_1394_1_164 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73979_1394_1_54 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_285 ec73979_1394_1_312) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73979_1394_1_54 g)) (ec73979_1394_1_164 g) ec73979_1394_1_285 ec73979_1394_1_312 (ec73979_1394_1_593 g)

theorem ec73979_1394_1_601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (ec73979_1394_1_54 g) ec73979_1394_1_273 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_320 g) (ec73979_1394_1_54 g)) (Nat.add ec73979_1394_1_262 ec73979_1394_1_273) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_530 g (ec73979_1394_1_320 g) (ec73979_1394_1_54 g) ec73979_1394_1_262 ec73979_1394_1_273 (ec73979_1394_1_596 g)

theorem ec73979_1394_1_602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_126 (ec73979_1394_1_384 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_126 (ec73979_1394_1_341 g) (ec73979_1394_1_384 g) (ec73979_1394_1_597 g)

theorem ec73979_1394_1_603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (ec73979_1394_1_341 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_126 (ec73979_1394_1_341 g) (ec73979_1394_1_384 g) (ec73979_1394_1_597 g)

theorem ec73979_1394_1_604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_341 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_126 (ec73979_1394_1_341 g) (ec73979_1394_1_384 g) (ec73979_1394_1_597 g)

theorem ec73979_1394_1_605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_256 g) ec73979_1394_1_52) ec73979_1394_1_399 → @Eq.{1} Real (ec73979_1394_1_320 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_256 g) ec73979_1394_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_263 ec73979_1394_1_399) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_532 g (ec73979_1394_1_320 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_256 g) ec73979_1394_1_52) ec73979_1394_1_263 ec73979_1394_1_399 (ec73979_1394_1_595 g)

theorem ec73979_1394_1_606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec73979_1394_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73979_1394_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_298 ec73979_1394_1_309) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_558 g (ec73979_1394_1_536 g (nat_lit 2) (ec73979_1394_1_547 g))

theorem ec73979_1394_1_607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_298 ec73979_1394_1_309) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_606 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

theorem ec73979_1394_1_608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_105 (ec73979_1394_1_372 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_105 ec73979_1394_1_55 (ec73979_1394_1_372 g) (ec73979_1394_1_602 g)

theorem ec73979_1394_1_609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) ec73979_1394_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_105 ec73979_1394_1_55 (ec73979_1394_1_372 g) (ec73979_1394_1_602 g)

theorem ec73979_1394_1_610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73979_1394_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_105 ec73979_1394_1_55 (ec73979_1394_1_372 g) (ec73979_1394_1_602 g)

theorem ec73979_1394_1_611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_320 g) (ec73979_1394_1_54 g)) ec73979_1394_1_374 → @Eq.{1} Real (ec73979_1394_1_341 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_320 g) (ec73979_1394_1_54 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_250 ec73979_1394_1_374) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_532 g (ec73979_1394_1_341 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_320 g) (ec73979_1394_1_54 g)) ec73979_1394_1_250 ec73979_1394_1_374 (ec73979_1394_1_604 g)

theorem ec73979_1394_1_612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec73979_1394_1_205 (ec73979_1394_1_54 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_315 ec73979_1394_1_273) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_527 g ec73979_1394_1_205 (ec73979_1394_1_54 g) ec73979_1394_1_315 ec73979_1394_1_273 (ec73979_1394_1_526 g ec73979_1394_1_204 ec73979_1394_1_205 (ec73979_1394_1_519 g) (ec73979_1394_1_525 g)) (ec73979_1394_1_588 g)

theorem ec73979_1394_1_613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_418) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_418 Bool.false (nat_lit 63) (ec73979_1394_1_607 g)

theorem ec73979_1394_1_614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73979_1394_1_55) (Nat.mul (nat_lit 256) ec73979_1394_1_245) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_529 g ec73979_1394_1_55 ec73979_1394_1_245 (nat_lit 256) (ec73979_1394_1_609 g)

theorem ec73979_1394_1_615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73979_1394_1_55)) (Nat.mul (nat_lit 10) ec73979_1394_1_247) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_535 g ec73979_1394_1_55 ec73979_1394_1_247 (nat_lit 10) (ec73979_1394_1_610 g)

theorem ec73979_1394_1_616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec73979_1394_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73979_1394_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_297 ec73979_1394_1_311) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_566 g (ec73979_1394_1_536 g (nat_lit 3) (ec73979_1394_1_547 g))

theorem ec73979_1394_1_617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_297 ec73979_1394_1_311) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_616 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 8) (nat_lit 3) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

theorem ec73979_1394_1_618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73979_1394_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_92) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_92 ec73979_1394_1_56 (ec73979_1394_1_345 g) (ec73979_1394_1_608 g)

theorem ec73979_1394_1_619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) ec73979_1394_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_92) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_92 ec73979_1394_1_56 (ec73979_1394_1_345 g) (ec73979_1394_1_608 g)

theorem ec73979_1394_1_620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_92 (ec73979_1394_1_345 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_92 ec73979_1394_1_56 (ec73979_1394_1_345 g) (ec73979_1394_1_608 g)

theorem ec73979_1394_1_621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_425 ec73979_1394_1_481) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_425 ec73979_1394_1_481 Bool.false Bool.false (ec73979_1394_1_613 g)

theorem ec73979_1394_1_622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_315 ec73979_1394_1_273) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_612 g (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec73979_1394_1_198 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec73979_1394_1_539)

theorem ec73979_1394_1_623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) ec73979_1394_1_56 ec73979_1394_1_242 → @Eq.{1} Real ec73979_1394_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73979_1394_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_251 ec73979_1394_1_242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73979_1394_1_55) ec73979_1394_1_56 ec73979_1394_1_251 ec73979_1394_1_242 (ec73979_1394_1_615 g)

theorem ec73979_1394_1_624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) ec73979_1394_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_76) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_76 ec73979_1394_1_50 (ec73979_1394_1_319 g) (ec73979_1394_1_620 g)

theorem ec73979_1394_1_625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_76 (ec73979_1394_1_319 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_76 ec73979_1394_1_50 (ec73979_1394_1_319 g) (ec73979_1394_1_620 g)

theorem ec73979_1394_1_626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73979_1394_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_76) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_76 ec73979_1394_1_50 (ec73979_1394_1_319 g) (ec73979_1394_1_620 g)

theorem ec73979_1394_1_627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_415) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_415 Bool.false (nat_lit 63) (ec73979_1394_1_617 g)

theorem ec73979_1394_1_628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) ec73979_1394_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_61) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_61 ec73979_1394_1_163 (ec73979_1394_1_246 g) (ec73979_1394_1_625 g)

theorem ec73979_1394_1_629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73979_1394_1_163) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_61) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_61 ec73979_1394_1_163 (ec73979_1394_1_246 g) (ec73979_1394_1_625 g)

theorem ec73979_1394_1_630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_61 (ec73979_1394_1_246 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_61 ec73979_1394_1_163 (ec73979_1394_1_246 g) (ec73979_1394_1_625 g)

theorem ec73979_1394_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 639)) ec73979_1394_1_406) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_406 Bool.false (nat_lit 639) (ec73979_1394_1_622 g)

theorem ec73979_1394_1_632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_256 g) (ec73979_1394_1_222 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_294 ec73979_1394_1_301) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_572 g (ec73979_1394_1_522 g ec73979_1394_1_184 (ec73979_1394_1_222 g) (ec73979_1394_1_504 g) (ec73979_1394_1_546 g))

theorem ec73979_1394_1_633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_164 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73979_1394_1_54 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_285 ec73979_1394_1_312) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_600 g (ec73979_1394_1_522 g ec73979_1394_1_195 (ec73979_1394_1_164 g) (ec73979_1394_1_510 g) (ec73979_1394_1_541 g))

theorem ec73979_1394_1_634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_285 ec73979_1394_1_312) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_633 g (ec73979_1394_1_120 g).2.1

theorem ec73979_1394_1_635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) ec73979_1394_1_205 ec73979_1394_1_318 → @Eq.{1} Real ec73979_1394_1_205 ec73979_1394_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_239 ec73979_1394_1_318) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g ec73979_1394_1_50 ec73979_1394_1_205 ec73979_1394_1_239 ec73979_1394_1_318 (ec73979_1394_1_626 g)

theorem ec73979_1394_1_636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_294 ec73979_1394_1_301) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_632 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec73979_1394_1_249 g) (ec73979_1394_1_213 g) (ec73979_1394_1_427 g))

theorem ec73979_1394_1_637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) ec73979_1394_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 ec73979_1394_1_2) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g ec73979_1394_1_2 ec73979_1394_1_71 (ec73979_1394_1_218 g) (ec73979_1394_1_630 g)

theorem ec73979_1394_1_638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) ec73979_1394_1_2 (ec73979_1394_1_218 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_523 g ec73979_1394_1_2 ec73979_1394_1_71 (ec73979_1394_1_218 g) (ec73979_1394_1_630 g)

theorem ec73979_1394_1_639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73979_1394_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 ec73979_1394_1_2) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g ec73979_1394_1_2 ec73979_1394_1_71 (ec73979_1394_1_218 g) (ec73979_1394_1_630 g)

theorem ec73979_1394_1_640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73979_1394_1_163)) (Nat.mul (nat_lit 594) ec73979_1394_1_236) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_535 g ec73979_1394_1_163 ec73979_1394_1_236 (nat_lit 594) (ec73979_1394_1_629 g)

theorem ec73979_1394_1_641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) ec73979_1394_1_48 ec73979_1394_1_304 → @Eq.{1} Real ec73979_1394_1_48 ec73979_1394_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_236 ec73979_1394_1_304) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g ec73979_1394_1_163 ec73979_1394_1_48 ec73979_1394_1_236 ec73979_1394_1_304 (ec73979_1394_1_629 g)

theorem ec73979_1394_1_642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 191)) ec73979_1394_1_404) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_404 Bool.false (nat_lit 191) (ec73979_1394_1_634 g)

theorem ec73979_1394_1_643 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_403) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_403 Bool.false (nat_lit 63) (ec73979_1394_1_636 g)

theorem ec73979_1394_1_644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (ec73979_1394_1_196 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73979_1394_1_211 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_522 g (nat_lit 1) (ec73979_1394_1_196 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 232720)) (ec73979_1394_1_638 g)

theorem ec73979_1394_1_645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_196 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73979_1394_1_211 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_526 g (nat_lit 1) (ec73979_1394_1_196 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 232720)) (ec73979_1394_1_638 g)

theorem ec73979_1394_1_646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) ec73979_1394_1_163 ec73979_1394_1_234 → @Eq.{1} Real ec73979_1394_1_163 ec73979_1394_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_229 ec73979_1394_1_234) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g ec73979_1394_1_71 ec73979_1394_1_163 ec73979_1394_1_229 ec73979_1394_1_234 (ec73979_1394_1_639 g)

theorem ec73979_1394_1_647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73979_1394_1_55) ec73979_1394_1_254 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73979_1394_1_163) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73979_1394_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_238 ec73979_1394_1_254) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_527 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73979_1394_1_163) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73979_1394_1_55) ec73979_1394_1_238 ec73979_1394_1_254 (ec73979_1394_1_640 g)

theorem ec73979_1394_1_648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_420 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_407 ec73979_1394_1_420) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_407 ec73979_1394_1_420 Bool.false Bool.false (ec73979_1394_1_643 g)

theorem ec73979_1394_1_649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec73979_1394_1_205 ec73979_1394_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_239 ec73979_1394_1_318) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_635 g (ec73979_1394_1_522 g ec73979_1394_1_204 ec73979_1394_1_205 (ec73979_1394_1_519 g) (ec73979_1394_1_525 g))

theorem ec73979_1394_1_650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_1394_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add (nat_lit 0) ec73979_1394_1_228) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_533 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73979_1394_1_71 (nat_lit 0) ec73979_1394_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec73979_1394_1_524 g)) (ec73979_1394_1_637 g)

theorem ec73979_1394_1_651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add (nat_lit 0) ec73979_1394_1_228) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_650 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec73979_1394_1_652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_239 ec73979_1394_1_318) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_649 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec73979_1394_1_198 Bool.false (nat_lit 10000000000) (nat_lit 1) ec73979_1394_1_180)

theorem ec73979_1394_1_653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_256 g) ec73979_1394_1_52) (Nat.add ec73979_1394_1_295 ec73979_1394_1_296) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_571 g (ec73979_1394_1_561 g)

theorem ec73979_1394_1_654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (ec73979_1394_1_341 g) ec73979_1394_1_255 → @LT.lt.{0} Real Real.instLT (ec73979_1394_1_196 g) (ec73979_1394_1_341 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_223 ec73979_1394_1_255) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_533 g (ec73979_1394_1_196 g) (ec73979_1394_1_341 g) ec73979_1394_1_223 ec73979_1394_1_255 (ec73979_1394_1_645 g)

theorem ec73979_1394_1_655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 20929)) ec73979_1394_1_233) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_233 Bool.true (nat_lit 20929) (ec73979_1394_1_651 g)

theorem ec73979_1394_1_656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 639)) ec73979_1394_1_389) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_389 Bool.false (nat_lit 639) (ec73979_1394_1_652 g)

theorem ec73979_1394_1_658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_397 ec73979_1394_1_483) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_397 ec73979_1394_1_483 Bool.false Bool.false (ec73979_1394_1_656 g)

theorem ec73979_1394_1_660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_54 g) ec73979_1394_1_45) (Nat.add ec73979_1394_1_273 ec73979_1394_1_299) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_594 g (ec73979_1394_1_554 g)

theorem ec73979_1394_1_662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73979_1394_1_67 ec73979_1394_1_56)) (Nat.add ec73979_1394_1_310 ec73979_1394_1_243) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec73979_1394_1_524 g) ec73979_1394_1_67 ec73979_1394_1_56 ec73979_1394_1_310 ec73979_1394_1_243 (ec73979_1394_1_535 g ec73979_1394_1_48 ec73979_1394_1_303 (nat_lit 10) (ec73979_1394_1_526 g ec73979_1394_1_188 ec73979_1394_1_48 (ec73979_1394_1_505 g) (ec73979_1394_1_544 g))) (ec73979_1394_1_618 g)

theorem ec73979_1394_1_663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec73979_1394_1_48 ec73979_1394_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_236 ec73979_1394_1_304) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_641 g (ec73979_1394_1_547 g)

theorem ec73979_1394_1_664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_236 ec73979_1394_1_304) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_663 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec73979_1394_1_665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) ec73979_1394_1_50 ec73979_1394_1_237 → @Eq.{1} Real ec73979_1394_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73979_1394_1_67 ec73979_1394_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_379 ec73979_1394_1_237) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_534 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73979_1394_1_67 ec73979_1394_1_56) ec73979_1394_1_50 ec73979_1394_1_379 ec73979_1394_1_237 (ec73979_1394_1_662 g)

theorem ec73979_1394_1_666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_165 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73979_1394_1_147 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_293 ec73979_1394_1_280) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_586 g (ec73979_1394_1_582 g)

theorem ec73979_1394_1_667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_293 ec73979_1394_1_280) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_666 g (ec73979_1394_1_154 g).1

theorem ec73979_1394_1_668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 6079)) ec73979_1394_1_375) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_375 Bool.false (nat_lit 6079) (ec73979_1394_1_664 g)

theorem ec73979_1394_1_669 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_377) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_377 Bool.false (nat_lit 63) (ec73979_1394_1_667 g)

theorem ec73979_1394_1_672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec73979_1394_1_524 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_320 g) (ec73979_1394_1_54 g)) (Nat.add ec73979_1394_1_262 ec73979_1394_1_273) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_601 g (ec73979_1394_1_588 g)

theorem ec73979_1394_1_673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_436 ec73979_1394_1_412) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_576 g (ec73979_1394_1_642 g)

theorem ec73979_1394_1_675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_491 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_484 ec73979_1394_1_491) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_484 ec73979_1394_1_491 Bool.false Bool.false (ec73979_1394_1_673 g)

theorem ec73979_1394_1_676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_196 g) (ec73979_1394_1_165 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_281 ec73979_1394_1_220) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_587 g (ec73979_1394_1_644 g)

theorem ec73979_1394_1_677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_281 ec73979_1394_1_220) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_676 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec73979_1394_1_193 g) (ec73979_1394_1_158 g) (ec73979_1394_1_340 g))

theorem ec73979_1394_1_679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_364) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_364 Bool.false (nat_lit 63) (ec73979_1394_1_677 g)

theorem ec73979_1394_1_680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec73979_1394_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73979_1394_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_251 ec73979_1394_1_242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_623 g (ec73979_1394_1_619 g)

theorem ec73979_1394_1_681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_251 ec73979_1394_1_242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_680 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec73979_1394_1_683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_147 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_54 g) ec73979_1394_1_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_292 ec73979_1394_1_388) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_579 g (ec73979_1394_1_660 g)

theorem ec73979_1394_1_684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_370 ec73979_1394_1_382) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_370 ec73979_1394_1_382 Bool.false Bool.false (ec73979_1394_1_679 g)

theorem ec73979_1394_1_685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 639)) ec73979_1394_1_368) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_368 Bool.false (nat_lit 639) (ec73979_1394_1_681 g)

theorem ec73979_1394_1_686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_320 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_256 g) ec73979_1394_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_263 ec73979_1394_1_399) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_605 g (ec73979_1394_1_653 g)

theorem ec73979_1394_1_687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec73979_1394_1_196 g) (ec73979_1394_1_341 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_223 ec73979_1394_1_255) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_654 g (ec73979_1394_1_603 g)

theorem ec73979_1394_1_688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_292 ec73979_1394_1_388) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_683 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec73979_1394_1_141 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (ec73979_1394_1_139 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec73979_1394_1_540 g))

theorem ec73979_1394_1_689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73979_1394_1_163) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73979_1394_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_238 ec73979_1394_1_254) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_647 g (ec73979_1394_1_614 g)

theorem ec73979_1394_1_690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_238 ec73979_1394_1_254) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_689 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec73979_1394_1_691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_454) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_454 Bool.false (nat_lit 63) (ec73979_1394_1_688 g)

theorem ec73979_1394_1_692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 24)) ec73979_1394_1_361) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_361 Bool.false (nat_lit 24) (ec73979_1394_1_690 g)

theorem ec73979_1394_1_693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_263 ec73979_1394_1_399) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_686 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec73979_1394_1_314 g) (ec73979_1394_1_244 g) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73979_1394_1_151 (ec73979_1394_1_244 g) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8))) (@Eq.refl.{1} Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73979_1394_1_213 g) (ec73979_1394_1_249 g) ((ec73979_1394_1_207 g).2.1 ((ec73979_1394_1_185 g).1 ((ec73979_1394_1_120 g).1 (ec73979_1394_1_540 g)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec73979_1394_1_249 g) (ec73979_1394_1_213 g) (ec73979_1394_1_427 g))))

theorem ec73979_1394_1_694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_407 ec73979_1394_1_420) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_648 g (ec73979_1394_1_627 g)

theorem ec73979_1394_1_695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_460 ec73979_1394_1_489) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_460 ec73979_1394_1_489 Bool.false Bool.false (ec73979_1394_1_691 g)

theorem ec73979_1394_1_696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec73979_1394_1_163 ec73979_1394_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_229 ec73979_1394_1_234) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_646 g (ec73979_1394_1_628 g)

theorem ec73979_1394_1_697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_229 ec73979_1394_1_234) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_696 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73979_1394_1_163 ec73979_1394_1_71 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec73979_1394_1_698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_369 ec73979_1394_1_409) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_369 ec73979_1394_1_409 Bool.false Bool.false (ec73979_1394_1_692 g)

theorem ec73979_1394_1_699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 63)) ec73979_1394_1_451) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_451 Bool.false (nat_lit 63) (ec73979_1394_1_693 g)

theorem ec73979_1394_1_700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 20929)) ec73979_1394_1_342) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_342 Bool.false (nat_lit 20929) (ec73979_1394_1_697 g)

theorem ec73979_1394_1_701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_492 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_482 ec73979_1394_1_492) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_482 ec73979_1394_1_492 Bool.false Bool.false (ec73979_1394_1_694 g)

theorem ec73979_1394_1_702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_473 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_344 ec73979_1394_1_473) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_344 ec73979_1394_1_473 Bool.false Bool.false (ec73979_1394_1_700 g)

theorem ec73979_1394_1_703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_430 ec73979_1394_1_376) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_598 g (ec73979_1394_1_668 g)

theorem ec73979_1394_1_704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec73979_1394_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73979_1394_1_67 ec73979_1394_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_379 ec73979_1394_1_237) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_665 g (ec73979_1394_1_624 g)

theorem ec73979_1394_1_705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_379 ec73979_1394_1_237) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_704 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec73979_1394_1_706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.mul (Nat.succ (nat_lit 639)) ec73979_1394_1_445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_531 g ec73979_1394_1_445 Bool.false (nat_lit 639) (ec73979_1394_1_705 g)

theorem ec73979_1394_1_707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_371 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_449 ec73979_1394_1_371) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_449 ec73979_1394_1_371 Bool.false Bool.false (ec73979_1394_1_706 g)

theorem ec73979_1394_1_708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec73979_1394_1_341 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73979_1394_1_320 g) (ec73979_1394_1_54 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_250 ec73979_1394_1_374) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_611 g (ec73979_1394_1_672 g)

theorem ec73979_1394_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_369 ec73979_1394_1_409) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_698 g (ec73979_1394_1_631 g)

theorem ec73979_1394_1_710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_425 ec73979_1394_1_481) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_621 g (ec73979_1394_1_703 g)

theorem ec73979_1394_1_711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_502 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_477 ec73979_1394_1_502) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_477 ec73979_1394_1_502 Bool.false Bool.false (ec73979_1394_1_709 g)

theorem ec73979_1394_1_712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_370 ec73979_1394_1_382) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_684 g (ec73979_1394_1_669 g)

theorem ec73979_1394_1_719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_449 ec73979_1394_1_371) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_707 g (ec73979_1394_1_685 g)

theorem ec73979_1394_1_720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_482 ec73979_1394_1_492) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_701 g (ec73979_1394_1_710 g)

theorem ec73979_1394_1_721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_344 ec73979_1394_1_473) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_702 g (ec73979_1394_1_712 g)

theorem ec73979_1394_1_722 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_397 ec73979_1394_1_483) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_658 g (ec73979_1394_1_719 g)

theorem ec73979_1394_1_723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_484 ec73979_1394_1_491) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_675 g (ec73979_1394_1_722 g)

theorem ec73979_1394_1_724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) ec73979_1394_1_518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec73979_1394_1_524 g) (Nat.add ec73979_1394_1_509 ec73979_1394_1_518) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_528 g ec73979_1394_1_509 ec73979_1394_1_518 Bool.false Bool.false (ec73979_1394_1_723 g)

theorem ec73979_1394_1_725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (ec73979_1394_1_31 (ec73979_1394_1_339 g) (ec73979_1394_1_189 g)) → @LT.lt.{0} Real Real.instLT (ec73979_1394_1_189 g) (ec73979_1394_1_339 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (ec73979_1394_1_31 (ec73979_1394_1_339 g) (ec73979_1394_1_189 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec73979_1394_1_339 g) (ec73979_1394_1_189 g) h

theorem ec73979_1394_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (ec73979_1394_1_31 (ec73979_1394_1_339 g) (ec73979_1394_1_189 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (ec73979_1394_1_31 (ec73979_1394_1_339 g) (ec73979_1394_1_189 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g) (Nat.add ec73979_1394_1_537 ec73979_1394_1_538) (ec73979_1394_1_528 g ec73979_1394_1_537 ec73979_1394_1_538 Bool.true Bool.false (ec73979_1394_1_528 g ec73979_1394_1_499 ec73979_1394_1_508 Bool.true Bool.false (ec73979_1394_1_528 g ec73979_1394_1_431 ec73979_1394_1_485 Bool.true Bool.false (ec73979_1394_1_528 g ec73979_1394_1_349 ec73979_1394_1_240 Bool.true Bool.true (ec73979_1394_1_531 g ec73979_1394_1_347 Bool.true (nat_lit 63) (ec73979_1394_1_687 g (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec73979_1394_1_193 g) (ec73979_1394_1_339 g) (ec73979_1394_1_725 g h) (ec73979_1394_1_542 g)))) (ec73979_1394_1_655 g)) (ec73979_1394_1_721 g)) (ec73979_1394_1_720 g)) (ec73979_1394_1_724 g (ec73979_1394_1_711 g (ec73979_1394_1_695 g (ec73979_1394_1_528 g ec73979_1394_1_444 ec73979_1394_1_457 Bool.false Bool.false (ec73979_1394_1_531 g ec73979_1394_1_439 Bool.false (nat_lit 63) (ec73979_1394_1_708 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec73979_1394_1_314 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73979_1394_1_193 g) (ec73979_1394_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec73979_1394_1_193 g) (ec73979_1394_1_542 g)) (ec73979_1394_1_725 g h))))) (ec73979_1394_1_699 g)))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec73979_1394_1_727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec73979_1394_1_31 (ec73979_1394_1_339 g) (ec73979_1394_1_189 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (ec73979_1394_1_31 (ec73979_1394_1_339 g) (ec73979_1394_1_189 g)) (ec73979_1394_1_726 g)

theorem ec73979_1394_1_728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec73979_1394_1_306 g (ec73979_1394_1_189 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (ec73979_1394_1_306 g (ec73979_1394_1_189 g)) (ec73979_1394_1_31 (ec73979_1394_1_339 g) (ec73979_1394_1_189 g)) (@id.{0} (@Eq.{1} Prop (ec73979_1394_1_306 g (ec73979_1394_1_189 g)) (ec73979_1394_1_31 (ec73979_1394_1_339 g) (ec73979_1394_1_189 g))) (@ec73979_1394_1_16 (ec73979_1394_1_7 g) (ec73979_1394_1_156 g) (fun (_a : Real) ↦ ec73979_1394_1_31 (ec73979_1394_1_75 (ec73979_1394_1_174 (ec73979_1394_1_130 (ec73979_1394_1_118 _a ec73979_1394_1_57))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (ec73979_1394_1_189 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g))) (ec73979_1394_1_727 g)

theorem ec73979_1394_1_729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec73979_1394_1_306 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @id.{0} (ec73979_1394_1_306 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec73979_1394_1_728 g)

theorem ec73979_1394_1_730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec73979_1394_1_31 (ec73979_1394_1_206 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @id.{0} (ec73979_1394_1_31 (ec73979_1394_1_206 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec73979_1394_1_729 g)

theorem ec73979_1394_1_731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {a : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) a → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a (ec73979_1394_1_206 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Mathlib.Tactic.LinearCombination.mul_const_le.{0} Real (ec73979_1394_1_206 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) Real.semiring Real.partialOrder Real.instIsOrderedRing (ec73979_1394_1_730 g)

theorem ec73979_1394_1_732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (ec73979_1394_1_179 g P T) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec73979_1394_1_179 g P T) (ec73979_1394_1_206 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec73979_1394_1_179 g P T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_731 g (ec73979_1394_1_179 g P T)

theorem ec73979_1394_1_733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec73979_1394_1_179 g P T) (ec73979_1394_1_206 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec73979_1394_1_179 g P T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_732 g P T (@ec73979_1394_1_65 (ec73979_1394_1_124 g P) (ec73979_1394_1_53 T) ec73979_1394_1_36 ec73979_1394_1_64 (@ec73979_1394_1_65 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec73979_1394_1_44 P) ec73979_1394_1_36 ec73979_1394_1_64 (@le_of_lt.{0} Real ec73979_1394_1_36 (@ec73979_1394_1_11 (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_pos g)) (ec73979_1394_1_128 P)) (ec73979_1394_1_128 T))

theorem ec73979_1394_1_734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec73979_1394_1_405 g P T) (ec73979_1394_1_221 g P T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec73979_1394_1_224 g P T) (ec73979_1394_1_317 g P T)) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec73979_1394_1_405 g P T) (ec73979_1394_1_224 g P T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @Mathlib.Tactic.LinearCombination.le_of_le.{0} Real (ec73979_1394_1_317 g P T) (ec73979_1394_1_405 g P T) (ec73979_1394_1_221 g P T) (ec73979_1394_1_224 g P T) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedCancelAddMonoid (ec73979_1394_1_733 g P T)

lemma patch_energy {p : ℕ} (P T : ℕ) {F U : WP g.σ g.s (ZMod p)}
    (hF : Deg (energy p) (g.C * P) F) (hU : Deg (energy p) (g.C * P) U) :
    Deg (energy p) (g.C * (T * (P : ℝ)))
      (patchPower T (4 * g.scale.rho * T) F (g.base p ^ P * U)) := by
  refine (deg_patchPower T _ le_rfl hF ?_).mono (by apply le_of_eq; ring)
  exact (((g.energy_base p).pow P).mul hU).mono (by simp)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_AbSingle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An abelian sheaf in a single degree

`A.single n` has stalk complexes `Cx.single n _` (subgroups).
This file also records scalar-compatibility lemmas for
`AbSh.Hom` and `AbSh.Arrow`.

* For arrows (varying site) and homs (same site),
  `.single` on morphisms, `.descSingle` and `.liftSingle`.
* `AbSh.single.val` and `mk` component maps,
  `toConst`/`fromConst` and `toPull`/`fromPull`
  (identity on stalks).
* `.constSingle` and `.descConstSingle` variants when mapping
  from constant single coefficients (e.g. periods).
* `AbSh.ShortExact`, `ShortExact.single`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {K L M : Type*} [Ring K] [Ring L] [Ring M]
variable {σ : K →+* L} {τ : L →+* M} {n : ℤ}

namespace AbSh

instance instScalarSingleOfScalar (n : ℤ) (A : AbSh S) [A.Scalar K] : (A.single n).Scalar K where
  scalar p := inferInstanceAs ((Cx.single n (A.stalk p)).Scalar K)
  map _ r _ _ hs := A.sheets.map_scalar r hs

/-! ## Functoriality -/

/-! ## Maps from or into a single -/

/-! ## Constants and pullback -/

/-! ## Bounds and exactness -/

end AbSh

open Function

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_AbStep
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Abelian columns

`A.SectionsOn U` for `U : Sh S`; `A.step n` iterated sky; `A.Cell U n`
sections of step n; coboundary `A.δ`. We inherit step constructions
from complexes using the everywhere-`A`, d=0 complex `A.flatCx`.

Low discontinuous readout: `read0`, `read1`, `read2`, natural
isomorphisms under which the coboundaries become `δ0`, `δ1`.
(Deeper definitional equalities on iterated skies may be
extremely expensive; we derive the index-2 formula from
a recursive evaluation one outer sky layer at a time.)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}
variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}

/-! ## Term lemmas -/

variable (i : ℤ)

namespace AbSh

/-! ## Iterated skies and cofaces -/

instance instScalarFlatCxOfScalar [A.Scalar K] : A.flatCx.Scalar K where
  scalar p := {
    inst _ := inferInstanceAs (Module K (A.stalk p))
    d_smul _ r _ := (show r • (0 : A.stalk p) = 0 from smul_zero _).symm
  }
  map _ _ := A.sheets.map_scalar _

instance instScalarStep [A.Scalar K] (n : ℕ) : (A.step n).Scalar K :=
  inferInstanceAs (((A.flatCx.step n).term 0).Scalar K)

instance instScalarSky [A.Scalar K] : A.sky.Scalar K :=
  inferInstanceAs ((A.step 0).Scalar K)

end AbSh

/-! ## The abelian cochain terms and differentials -/

end OAI.NumberTheory.Transcendence
end
end
end


